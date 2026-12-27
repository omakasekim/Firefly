//! Rules in the language of YARA, where this was built in.

use crate::{Options, YaraResult};

/// Whether this build can use rules.
pub const HAS_YARA: bool = cfg!(feature = "yara");
/// How to get a build that can.
pub const YARA_HELP: &str =
    "this build is without YARA; build with `cargo build --release --features yara` (YARA-X, some 200 crates more)";

#[cfg(not(feature = "yara"))]
pub(crate) fn scan(_: &[u8], _: &Options) -> YaraResult {
    YaraResult { matches: vec![], errors: vec![YARA_HELP.into()] }
}

#[cfg(feature = "yara")]
pub(crate) fn scan(bytes: &[u8], o: &Options) -> YaraResult {
    use crate::YaraMatch;
    use yara_x::{Compiler, MetaValue, Scanner, SourceCode};

    let mut out = YaraResult::default();
    let mut c = Compiler::new();
    // Rules may come from strangers: they shall not read other files.
    c.enable_includes(false);
    for (name, text) in &o.rules {
        if let Err(e) = c.add_source(SourceCode::from(text.as_str()).with_origin(name.as_str())) {
            out.errors.push(format!("{name}: {e}"));
        }
    }
    let rules = c.build();
    let mut s = Scanner::new(&rules);
    s.set_timeout(std::time::Duration::from_secs(o.yara_seconds.max(1)));
    s.max_matches_per_pattern(100);
    let found = match s.scan(bytes) {
        Ok(r) => r,
        Err(e) => {
            out.errors.push(format!("the rules did not run to the end: {e}"));
            return out;
        }
    };
    for r in found.matching_rules() {
        let value = |v: MetaValue| match v {
            MetaValue::Integer(n) => n.to_string(),
            MetaValue::Float(n) => n.to_string(),
            MetaValue::Bool(b) => b.to_string(),
            MetaValue::String(s) => s.to_string(),
            MetaValue::Bytes(b) => String::from_utf8_lossy(b).into_owned(),
        };
        let places = r.patterns().flat_map(|p| {
            let name = p.identifier().to_string();
            p.matches().map(move |m| (name.clone(), m.range().start as u64))
        });
        out.matches.push(YaraMatch {
            rule: r.identifier().into(),
            namespace: r.namespace().into(),
            tags: r.tags().map(|t| t.identifier().to_string()).collect(),
            meta: r.metadata().map(|(k, v)| (k.to_string(), value(v))).collect(),
            places: places.take(1000).collect(),
        });
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(rule: &str) -> YaraResult {
        let o = Options { rules: vec![("test.yar".into(), rule.into())], ..Options::default() };
        crate::analyse(b"..hello..hello", None, &o).yara.unwrap()
    }

    #[test]
    #[cfg(feature = "yara")]
    fn rules() {
        let r = run("rule a : t { meta: by = \"us\" n = 3 strings: $h = \"hello\" condition: #h == 2 }");
        assert_eq!(r.errors, [""; 0]);
        let m = &r.matches[0];
        assert_eq!((m.rule.as_str(), &m.tags[..]), ("a", &["t".to_string()][..]));
        assert_eq!(m.meta, [("by".into(), "us".into()), ("n".into(), "3".into())]);
        assert_eq!(m.places, [("$h".into(), 2), ("$h".into(), 9)]);
        assert!(run("rule a { condition: false }").matches.is_empty());
    }

    #[test]
    #[cfg(feature = "yara")]
    fn broken_and_curious_rules() {
        assert!(run("rule a { condition: nonsense }").errors[0].starts_with("test.yar"));
        assert!(!run("include \"/etc/hosts\"").errors.is_empty());
    }

    #[test]
    #[cfg(not(feature = "yara"))]
    fn says_what_is_missing() {
        assert_eq!(run("rule a { condition: true }").errors, [YARA_HELP]);
    }
}
