//! Addresses, names and commands that tell what a program talks to or changes, out of all strings.

use std::collections::BTreeSet;
use std::net::{Ipv4Addr, Ipv6Addr};
use std::sync::LazyLock;

use regex::Regex;
use sha2::{Digest, Sha256};

use crate::{Encoding, Ioc, IocKind, Triage};

const MOST: usize = 5000;

fn re(s: &str) -> Regex {
    // They are constants, and a test uses every one.
    Regex::new(s).unwrap_or_else(|e| unreachable!("{e}"))
}

static URL: LazyLock<Regex> = LazyLock::new(|| {
    re(
        r#"(?i)\b(?:https?|ftps?|sftp|ssh|wss?|tcp|udp|ldaps?|smb|irc|socks[45]h?|stratum\+(?:tcp|ssl))://[^\s"'<>`{}|\\^]{3,}"#,
    )
});
static IP4: LazyLock<Regex> = LazyLock::new(|| re(r"(?:\d{1,3}\.){3}\d{1,3}(?::\d{1,5})?"));
static IP6: LazyLock<Regex> = LazyLock::new(|| re(r"(?i)[0-9a-f:]{2,39}(?:%\w+)?"));
static EMAIL: LazyLock<Regex> =
    LazyLock::new(|| re(r"(?i)\b[a-z0-9._%+-]{1,64}@[a-z0-9-]+(?:\.[a-z0-9-]+)*\.[a-z]{2,24}\b"));
static DOMAIN: LazyLock<Regex> =
    LazyLock::new(|| re(r"(?i)\b(?:[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?\.)+([a-z]{2,24})\b"));
static WINDOWS: LazyLock<Regex> = LazyLock::new(|| {
    re(r#"(?i)(?:\b[a-z]:\\|%[a-z_()0-9]+%\\|\\\\[a-z0-9._$-]+\\)[^"<>|*?:;,\r\n\t]*[^"<>|*?:;,\s.]"#)
});
static UNIX: LazyLock<Regex> = LazyLock::new(|| {
    re(
        r"(?:^|[\s=:'`])((?:/tmp|/var|/etc|/dev/shm|/proc|/root|/home|/Users|/Library|/opt|/usr/local|/private)/[\w.\-+/@%]+|~/[\w.\-+/@%]{4,})",
    )
});
static REGISTRY: LazyLock<Regex> = LazyLock::new(|| {
    re(
        r"(?i)\b(?:HKEY_[A-Z_]+|HKLM|HKCU|HKCR|HKU)(?:\\[^\\\x22\r\n]+)+|\b(?:Software|System)\\(?:Microsoft|Wow6432Node|Policies|CurrentControlSet|Classes)(?:\\[^\\\x22\r\n]+)+",
    )
});
static MUTEX: LazyLock<Regex> = LazyLock::new(|| re(r"(?:Global|Local)\\[^\\]{3,}$"));
static PIPE: LazyLock<Regex> = LazyLock::new(|| re(r"(?i)\\\\[.?]\\pipe\\[^\s\x22]+"));
static AGENT: LazyLock<Regex> = LazyLock::new(|| re(r"\bMozilla/\d\.\d \([^)]+\).*|^User-Agent: .+"));
static COMMAND: LazyLock<Regex> = LazyLock::new(|| {
    re(
        r"(?i)\b(?:cmd(?:\.exe)?\s+/[ckq]\b.*|powershell(?:\.exe)?\s+-.+|rundll32(?:\.exe)?\s+\S+.*|regsvr32(?:\.exe)?\s+.+|schtasks(?:\.exe)?\s+/.+|vssadmin(?:\.exe)?\s+.+|wmic\s+.+|bcdedit(?:\.exe)?\s+.+|netsh\s+.+|(?:/bin/)?(?:ba)?sh\s+-c\b.*|curl\s+-.+|wget\s+.*https?:.+|chmod\s+\+x.*|crontab\s+-.*|launchctl\s+load.*)",
    )
});
static WALLET: LazyLock<Regex> = LazyLock::new(|| {
    re(
        r"\b(?:[13][1-9A-HJ-NP-Za-km-z]{25,34}|(?:bc1|BC1)[0-9A-Za-z]{8,87}|0x[0-9a-fA-F]{40}|[48][0-9AB][1-9A-HJ-NP-Za-km-z]{93})\b",
    )
});

/// Domains of standards, certificate authorities and tool makers.
const COMMON: [&str; 36] = [
    "w3.org",
    "xmlsoap.org",
    "openxmlformats.org",
    "adobe.com",
    "microsoft.com",
    "windowsupdate.com",
    "verisign.com",
    "digicert.com",
    "symantec.com",
    "symcb.com",
    "symcd.com",
    "thawte.com",
    "globalsign.com",
    "globalsign.net",
    "comodoca.com",
    "sectigo.com",
    "usertrust.com",
    "entrust.net",
    "godaddy.com",
    "letsencrypt.org",
    "lencr.org",
    "apple.com",
    "ietf.org",
    "iana.org",
    "purl.org",
    "gnu.org",
    "llvm.org",
    "rust-lang.org",
    "golang.org",
    "python.org",
    "openssl.org",
    "mozilla.org",
    "gcc.gnu.org",
    "boost.org",
    // Names of extensions in SSH look like addresses.
    "openssh.com",
    "libssh.org",
];

/// Endings that a bare name is taken for a domain with. Many others are also endings of files.
const ENDINGS: [&str; 44] = [
    "com", "net", "org", "info", "biz", "ru", "cn", "su", "top", "xyz", "online", "site", "club", "io", "co", "me",
    "cc", "tk", "ml", "ga", "cf", "gq", "pw", "uk", "de", "fr", "nl", "eu", "us", "kr", "jp", "br", "in", "ir", "ua",
    "onion", "shop", "live", "store", "space", "website", "link", "dev", "app",
];

/// Whether a name is a domain rather than a field or a class: `obj.me`, `System.IO`, `node.info`, `Maps.iOS.app`.
fn plain_name(d: &str) -> bool {
    const WORDS: [&str; 16] = [
        "io", "me", "in", "co", "cc", "us", "link", "live", "info", "store", "app", "space", "site", "online", "top",
        "dev",
    ];
    let (name, end) = d.split_once('.').unwrap_or((d, ""));
    let mixed = d.chars().any(char::is_uppercase) && d.chars().any(char::is_lowercase);
    !mixed && (name.len() >= 8 || name.contains('.') || !WORDS.contains(&end.to_ascii_lowercase().as_str()))
}

fn common(host: &str) -> bool {
    let h = host.to_ascii_lowercase();
    COMMON.iter().any(|c| h.strip_suffix(c).is_some_and(|r| r.is_empty() || r.ends_with('.')))
}

/// The address of a well-known host as it stands in a certificate: `http://www.digicert.com0` and maybe more. The text
/// has no end of its own there, and `0` begins the next element. No ending of a domain has a digit, so this is not the
/// name of another host.
fn in_certificate(url: &str) -> Option<&str> {
    let start = url.find("://")? + 3;
    let host = url[start..].split(['/', '?', '#', ':']).next()?;
    let dot = host.rfind('.')?;
    let end = dot + host[dot..].find(|c: char| c.is_ascii_digit())?;
    common(&host[..end]).then(|| &url[..start + end])
}

fn dots(s: &str) -> String {
    s.replace('.', "[.]")
}

/// `http://a.b/c` to `hxxp://a[.]b/c`.
fn defang_url(u: &str) -> String {
    let Some((scheme, rest)) = u.split_once("://") else { return dots(u) };
    let end = rest.find(['/', '?', '#']).unwrap_or(rest.len());
    let scheme = scheme.replace("tt", "xx").replace("TT", "XX");
    let scheme = if scheme.contains("xx") || scheme.contains("XX") { scheme } else { format!("{scheme}[:]") };
    let slash = if scheme.ends_with(']') { "//" } else { "://" };
    format!("{scheme}{slash}{}{}", dots(&rest[..end]).replace('@', "[@]"), &rest[end..])
}

fn defang(kind: IocKind, raw: &str) -> String {
    match kind {
        IocKind::Url => defang_url(raw),
        IocKind::Domain | IocKind::Ipv4 => dots(raw),
        IocKind::Ipv6 => raw.replace(':', "[:]"),
        IocKind::Email => dots(raw).replace('@', "[@]"),
        // Commands and agents often have an address in them.
        _ => match URL.find(raw) {
            Some(_) => URL.replace_all(raw, |c: &regex::Captures| defang_url(&c[0])).into_owned(),
            None => raw.to_string(),
        },
    }
}

fn base58(s: &str) -> Option<Vec<u8>> {
    const LETTERS: &[u8] = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    let mut out = [0u8; 25];
    for c in s.bytes() {
        let mut carry = LETTERS.iter().position(|l| *l == c)?;
        for b in out.iter_mut().rev() {
            carry += usize::from(*b) * 58;
            *b = carry as u8;
            carry >>= 8;
        }
        if carry != 0 {
            return None;
        }
    }
    Some(out.to_vec())
}

/// Whether the check of an address holds: random text looks like one often enough.
fn wallet(s: &str) -> bool {
    if s.starts_with("bc1") || s.starts_with("BC1") {
        const LETTERS: &str = "qpzry9x8gf2tvdw0s3jn54khce6mua7l";
        let low = s.to_ascii_lowercase();
        if low != s && s.to_ascii_uppercase() != s {
            return false;
        }
        let Some(data) = low[3..].chars().map(|c| LETTERS.find(c)).collect::<Option<Vec<usize>>>() else {
            return false;
        };
        let mut sum = 1u32;
        for v in [3, 3, 0, 2, 3].into_iter().chain(data.iter().map(|v| *v as u32)) {
            let top = sum >> 25;
            sum = (sum & 0x1ff_ffff) << 5 ^ v;
            for (k, g) in [0x3b6a_57b2, 0x2650_8e6d, 0x1ea1_19fa, 0x3d42_33dd, 0x2a14_62b3u32].into_iter().enumerate() {
                if top >> k & 1 == 1 {
                    sum ^= g;
                }
            }
        }
        return sum == if data.first() == Some(&0) { 1 } else { 0x2bc8_30a3 };
    }
    if s.starts_with("0x") {
        // Not a round number in hexadecimal.
        let mut kinds: Vec<u8> = s.bytes().skip(2).collect();
        kinds.sort_unstable();
        kinds.dedup();
        return kinds.len() >= 8;
    }
    if s.len() > 90 {
        // The check of Monero needs Keccak; length and alphabet have to do.
        return true;
    }
    let Some(b) = base58(s) else { return false };
    let twice = Sha256::digest(Sha256::digest(&b[..21]));
    twice[..4] == b[21..]
}

fn trim_url(u: &str) -> &str {
    let u = u.trim_end_matches(['.', ',', ';', ':', '!', ')', ']', '*']);
    // Formats are kept: the rest is filled in when the program runs.
    u.trim_end_matches('\'')
}

pub(crate) fn collect(t: &mut Triage) {
    let mut seen: BTreeSet<(IocKind, String)> = BTreeSet::new();
    let mut out: Vec<Ioc> = Vec::new();
    for s in &t.strings {
        let text = &s.text;
        let mut push = |kind: IocKind, raw: &str, common: bool| {
            if out.len() < MOST && seen.insert((kind, raw.to_string())) {
                out.push(Ioc {
                    kind,
                    raw: raw.to_string(),
                    defanged: defang(kind, raw),
                    offset: s.offset,
                    addr: s.addr,
                    encoding: s.encoding,
                    common,
                });
            }
        };
        // Parts that belong to something larger are not named again.
        let mut taken: Vec<std::ops::Range<usize>> = Vec::new();
        if text.contains("://") {
            for m in URL.find_iter(text) {
                let u = trim_url(m.as_str());
                let u = in_certificate(u).unwrap_or(u);
                let host = u.split_once("://").map_or("", |h| h.1);
                let host = host.split(['/', '?', '#', ':']).next().unwrap_or("");
                taken.push(m.range());
                push(IocKind::Url, u, common(host));
            }
        }
        if text.contains('@') {
            for m in EMAIL.find_iter(text) {
                let host = m.as_str().split_once('@').map_or("", |h| h.1);
                if !taken.iter().any(|r| r.contains(&m.start())) {
                    push(IocKind::Email, m.as_str(), common(host));
                    taken.push(m.range());
                }
            }
        }
        if let Some(m) = AGENT.find(text) {
            push(IocKind::UserAgent, m.as_str(), false);
            taken.push(m.range());
        }
        let pdb = text.to_ascii_lowercase().ends_with(".pdb");
        if text.contains('\\') {
            for m in PIPE.find_iter(text) {
                push(IocKind::Pipe, m.as_str(), false);
                taken.push(m.range());
            }
            for m in REGISTRY.find_iter(text) {
                push(IocKind::Registry, m.as_str(), false);
                taken.push(m.range());
            }
            for m in WINDOWS.find_iter(text) {
                if !taken.iter().any(|r| r.contains(&m.start())) && m.len() > 4 {
                    push(if pdb { IocKind::Pdb } else { IocKind::Path }, m.as_str(), false);
                    taken.push(m.range());
                }
            }
            if let Some(m) = MUTEX.find(text) {
                push(IocKind::Mutex, m.as_str(), false);
            }
        } else if pdb {
            push(IocKind::Pdb, text, false);
        }
        if text.contains('/') {
            for m in UNIX.captures_iter(text).filter_map(|c| c.get(1)) {
                if !taken.iter().any(|r| r.contains(&m.start())) {
                    push(IocKind::Path, m.as_str(), false);
                }
            }
        }
        if let Some(m) = COMMAND.find(text) {
            push(IocKind::Command, m.as_str(), false);
        }
        for m in IP4.find_iter(text) {
            if taken.iter().any(|r| r.contains(&m.start())) {
                continue;
            }
            // Not a part of a longer number with dots, and not a version.
            let near = |b: Option<&u8>| b.is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'.');
            let bytes = text.as_bytes();
            if near(m.start().checked_sub(1).and_then(|i| bytes.get(i))) || near(bytes.get(m.end())) {
                continue;
            }
            let (ip, port) = m.as_str().split_once(':').unwrap_or((m.as_str(), "1"));
            let Ok(a) = ip.parse::<Ipv4Addr>() else { continue };
            let o = a.octets();
            let version = m.start() > 0 && !ip.starts_with("1.") && o[0] < 1;
            if port.parse::<u16>().is_err() || version || o[0] == 0 || o[0] >= 240 || (o[0] < 20 && o[1..] == [0, 0, 0])
            {
                continue;
            }
            taken.push(m.range());
            push(IocKind::Ipv4, m.as_str(), a.is_loopback() || a.is_private() || a.is_link_local() || a.is_multicast());
        }
        if text.contains("::") || text.matches(':').count() >= 7 {
            for m in IP6.find_iter(text) {
                let Ok(a) = m.as_str().parse::<Ipv6Addr>() else { continue };
                // `a::b` in the name of a type is one, too, for the parser.
                let groups = a.segments().iter().filter(|s| **s != 0).count();
                let whole = |c: Option<char>| c.is_none_or(|c| !c.is_alphanumeric() && c != '_' && c != ':');
                let alone = whole(text[..m.start()].chars().next_back()) && whole(text[m.end()..].chars().next());
                if alone && groups >= 2 && m.as_str().bytes().any(|b| b.is_ascii_digit()) {
                    push(IocKind::Ipv6, m.as_str(), a.is_loopback());
                }
            }
        }
        if s.text.contains('.') {
            for c in DOMAIN.captures_iter(text) {
                let (Some(m), Some(end)) = (c.get(0), c.get(1)) else { continue };
                let before = text[..m.start()].chars().next_back();
                let after = text[m.end()..].chars().next();
                let odd = |c: Option<char>| c.is_some_and(|c| c.is_alphanumeric() || "_@\\/-".contains(c));
                if taken.iter().any(|r| r.contains(&m.start()))
                    || before.is_some_and(|c| c == '.')
                    || odd(before)
                    || after.is_some_and(|c| "_(\\<=".contains(c))
                    // The name of a right that a Mac program asks for goes on: `com.apple.security.app-sandbox`.
                    || after == Some('-') && m.as_str().starts_with("com.")
                    || !ENDINGS.contains(&end.as_str().to_ascii_lowercase().as_str())
                    // `obj.io`, `System.Net`: names in programs. Domains are written in one case, and with something
                    // before the ending that is longer than two letters.
                    || end.as_str().chars().any(char::is_uppercase) && end.as_str().chars().any(char::is_lowercase)
                    || m.as_str().split('.').rev().nth(1).is_none_or(|l| l.len() < 3)
                    || !plain_name(m.as_str())
                {
                    continue;
                }
                push(IocKind::Domain, m.as_str(), common(m.as_str()));
            }
        }
        for m in WALLET.find_iter(text) {
            if wallet(m.as_str()) {
                push(IocKind::Wallet, m.as_str(), false);
            }
        }
    }
    if out.len() >= MOST {
        t.notes.push(format!("more than {MOST} indicators; the rest is not listed"));
    }
    // Those that were hidden are the most telling.
    out.sort_by_key(|i| (i.common, matches!(i.encoding, Encoding::Ascii | Encoding::Utf8 | Encoding::Utf16), i.kind));
    t.iocs = out;
}

#[cfg(test)]
mod tests {
    use super::*;

    fn all(text: &str) -> Vec<(IocKind, String, String)> {
        let t = crate::analyse(text.as_bytes(), None, &crate::Options::default());
        let mut v: Vec<_> = t.iocs.into_iter().map(|i| (i.kind, i.raw, i.defanged)).collect();
        v.sort();
        v
    }

    fn one(text: &str) -> (IocKind, String, String) {
        let v = all(text);
        assert_eq!(v.len(), 1, "{text}: {v:?}");
        v[0].clone()
    }

    #[test]
    fn every_kind() {
        use IocKind::*;
        for (text, kind, raw, safe) in [
            (
                "see http://a.example.com/x.y?q=1.",
                Url,
                "http://a.example.com/x.y?q=1",
                "hxxp://a[.]example[.]com/x.y?q=1",
            ),
            ("tcp://192.0.2.1:99", Url, "tcp://192.0.2.1:99", "tcp[:]//192[.]0[.]2[.]1:99"),
            ("to 203.0.113.9:8080 now", Ipv4, "203.0.113.9:8080", "203[.]0[.]113[.]9:8080"),
            ("[2001:db8::17]", Ipv6, "2001:db8::17", "2001[:]db8[:][:]17"),
            ("mail ops@example.org ok", Email, "ops@example.org", "ops[@]example[.]org"),
            ("evil-c2.example.xyz", Domain, "evil-c2.example.xyz", "evil-c2[.]example[.]xyz"),
            ("run C:\\Users\\Public\\a b.exe", Path, "C:\\Users\\Public\\a b.exe", "C:\\Users\\Public\\a b.exe"),
            ("%APPDATA%\\x.dll", Path, "%APPDATA%\\x.dll", "%APPDATA%\\x.dll"),
            ("/tmp/.x/agent", Path, "/tmp/.x/agent", "/tmp/.x/agent"),
            ("Global\\MyMutex", Mutex, "Global\\MyMutex", "Global\\MyMutex"),
            ("\\\\.\\pipe\\abc", Pipe, "\\\\.\\pipe\\abc", "\\\\.\\pipe\\abc"),
            ("cmd.exe /c del x", Command, "cmd.exe /c del x", "cmd.exe /c del x"),
            (
                "Mozilla/5.0 (Windows NT 10.0) A/1",
                UserAgent,
                "Mozilla/5.0 (Windows NT 10.0) A/1",
                "Mozilla/5.0 (Windows NT 10.0) A/1",
            ),
            (
                "D:\\src\\x64\\Release\\loader.pdb",
                Pdb,
                "D:\\src\\x64\\Release\\loader.pdb",
                "D:\\src\\x64\\Release\\loader.pdb",
            ),
        ] {
            assert_eq!(one(text), (kind, raw.into(), safe.into()));
        }
        let r = "HKEY_CURRENT_USER\\Software\\Microsoft\\Windows\\CurrentVersion\\Run";
        assert_eq!(one(r).0, Registry);
    }

    #[test]
    fn wallets_have_a_check() {
        // The address in the first block of Bitcoin, the examples of BIP 173 and 350, and each with one letter changed.
        for good in [
            "1A1zP1eP5QGefi2DMPTfTL5SLmv7DivfNa",
            "bc1qw508d6qejxtdg4y5r3zarvary0c5xw7kv8f3t4",
            "bc1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vqzk5jj0",
        ] {
            assert_eq!(one(good).0, IocKind::Wallet);
            let bad = good.replace('5', "6");
            assert!(all(&bad).is_empty(), "{bad}");
        }
    }

    #[test]
    fn not_indicators() {
        for text in [
            "version 1.2.3.4.5",
            "std::io::Error",
            "libfoo.so.6 main.rs System.IO obj.me",
            "fatal: a::b::c",
            "0.0.0.0 255.255.255.255",
            "0x0000000000000000000000000000000000000001",
            "either/or and/or",
            "com.apple.security.app-sandbox",
        ] {
            assert!(all(text).is_empty(), "{text}: {:?}", all(text));
        }
        assert!(crate::analyse(b"http://www.w3.org/2001/XMLSchema", None, &crate::Options::default()).iocs[0].common);
    }

    /// What follows on an address in a certificate is no part of it, and the name of another host stays one.
    #[test]
    fn addresses_in_certificates() {
        for (text, raw, common) in [
            ("http://www.microsoft.com0", "http://www.microsoft.com", true),
            ("http://ocsp.digicert.com0A", "http://ocsp.digicert.com", true),
            ("http://ocsp.digicert.com0#0!", "http://ocsp.digicert.com", true),
            ("http://crl.digicert.com/a.crl0", "http://crl.digicert.com/a.crl0", true),
            ("http://www.microsoft.com0.example.ru/x", "http://www.microsoft.com0.example.ru/x", false),
            ("http://www.example.com0", "http://www.example.com0", false),
            ("http://files.srv01/x", "http://files.srv01/x", false),
            ("http://203.0.113.10/x", "http://203.0.113.10/x", false),
        ] {
            let t = crate::analyse(text.as_bytes(), None, &crate::Options::default());
            assert_eq!((t.iocs[0].raw.as_str(), t.iocs[0].common), (raw, common), "{text}");
        }
    }
}
