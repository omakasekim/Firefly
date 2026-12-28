//! Names of functions for the C text. What a function is called is up to the file: its name can be none in C, mean something else
//! there, be code that pretends to be ours, or be the name of another function too.

use std::collections::{HashMap, HashSet};
use std::fmt;
use std::sync::LazyLock;

use firefly_ir::{Flag, Loc};

use crate::shape::lower;

/// Nobody reads a call with a longer name than this.
const LONGEST: usize = 80;

/// A name that a C compiler takes, and that means nothing else in the text. No other names of functions get into the text.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CName(String);

impl CName {
    /// The name for the function at an address, as far as it can be told without the names of the others.
    pub fn new(name: &str, addr: u64) -> CName {
        Names::default().name(name, addr)
    }

    /// One that was made for this address before.
    pub fn stored(name: &str, addr: u64) -> Option<CName> {
        let made = free(name, addr) || name.ends_with(&end(addr));
        (made && legal(name) && !ours(name)).then(|| CName(name.into()))
    }
}

impl fmt::Display for CName {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// Which function a name stands for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Whose {
    /// The one at this address.
    At(u64),
    /// One from outside, from this library if the file says so.
    Outside(Option<String>),
}

/// The names of all functions of a file.
#[derive(Default)]
pub struct Names {
    /// Whose each of them is. `None`: it is the name of several functions.
    all: HashMap<String, Option<Whose>>,
}

impl Names {
    pub fn add(&mut self, name: &str, whose: Whose) {
        match self.all.get_mut(name) {
            Some(old) if old.as_ref() == Some(&whose) => {}
            Some(old) => *old = None,
            None => {
                self.all.insert(name.into(), Some(whose));
            }
        }
    }

    /// What the function with this name that is at this address, or whose own address is kept there, is called in the C text: a name
    /// that had to be changed and one that several functions have get the address behind it.
    pub fn name(&self, name: &str, addr: u64) -> CName {
        if free(name, addr) && self.all.get(name) != Some(&None) {
            return CName(name.into());
        }
        let mut out = String::new();
        // An import by its number.
        let name = name.strip_prefix('#').map_or_else(|| name.into(), |n| format!("ordinal_{n}"));
        for c in name.chars() {
            let fits = c.is_ascii_alphanumeric() || c == '$';
            if out.is_empty() && c.is_ascii_digit() {
                out.push('_');
            }
            if fits || c == '_' || !out.ends_with('_') {
                out.push(if fits { c } else { '_' });
            }
            if out.len() >= LONGEST {
                break;
            }
        }
        out.truncate(out.trim_end_matches('_').len());
        // Once is enough, unless somebody has made a name for this.
        loop {
            out += &end(addr);
            if !ours(&out) && !self.all.contains_key(&out) {
                return CName(out);
            }
        }
    }
}

fn end(addr: u64) -> String {
    format!("_{addr:x}")
}

fn legal(n: &str) -> bool {
    !n.is_empty()
        && !n.starts_with(|c: char| c.is_ascii_digit())
        && n.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'$'))
}

/// Whether the function at this address can have this name as it is, if nobody else has it.
fn free(n: &str, addr: u64) -> bool {
    // The name of a function that has none.
    let other = n.strip_prefix("sub_").is_some_and(|a| digits(a, 16) && a != format!("{addr:x}"));
    legal(n) && n.len() <= LONGEST && !other && !ours(n) && !theirs(n)
}

fn digits(s: &str, radix: u32) -> bool {
    !s.is_empty() && s.chars().all(|c| c.is_digit(radix))
}

/// Whether the text itself uses a name: for a type, a register or a variable.
pub(crate) fn ours(n: &str) -> bool {
    static ALL: LazyLock<HashSet<String>> = LazyLock::new(|| {
        let registers = (0..16u8).flat_map(|r| [8, 16, 32, 64].map(|w| lower(r, w)));
        let vectors = (0..16).map(|n| Loc::Xmm(n).to_string());
        let flags = Flag::ALL.iter().map(|f| f.name().into());
        OURS.split_whitespace().map(String::from).chain(registers).chain(vectors).chain(flags).collect()
    });
    // v7, v7_32 and arg7.
    let variable = n.strip_prefix('v').is_some_and(|v| match v.split_once('_') {
        Some((v, w)) => digits(v, 10) && digits(w, 10) && w.len() <= 3,
        None => digits(v, 10),
    });
    variable || n.strip_prefix("arg").is_some_and(|k| digits(k, 10)) || ALL.contains(n)
}

const OURS: &str = "u8 u16 u32 u64 u128 i8 i16 i32 i64 i128 bool fn undefined frame fsbase gsbase ah bh ch dh \
                    rotl8 rotl16 rotl32 rotl64 rotr8 rotr16 rotr32 rotr64";

/// Whether C or a compiler has something else under a name: a keyword, a macro, a type or a function of its own.
fn theirs(n: &str) -> bool {
    static ALL: LazyLock<HashSet<&str>> = LazyLock::new(|| THEIRS.split_whitespace().collect());
    let last = |all: &[&str]| all.iter().any(|x| n.ends_with(x));
    // INT8_MAX and _LP64.
    let macros =
        !n.bytes().any(|b| b.is_ascii_lowercase()) && (n.starts_with('_') || last(&["_MAX", "_MIN", "_C", "_WIDTH"]));
    let first = n.starts_with("_mm_") || n.starts_with("TARGET_");
    macros || first || last(&["_t"]) || reserved(n) && !of_a_runtime(n) || ALL.contains(n)
}

/// C leaves these names to compilers, and each compiler has its own words and macros among them.
fn reserved(n: &str) -> bool {
    n.strip_prefix('_').is_some_and(|n| n.starts_with(|c: char| c == '_' || c.is_ascii_uppercase()))
}

/// Functions with such a name that many files have. A compiler that had a macro there could not be used with them.
fn of_a_runtime(n: &str) -> bool {
    let checked = n.ends_with("_chk") && !n.starts_with("__builtin_");
    !n.ends_with("__") && (checked || RUNTIMES.split_whitespace().any(|x| n.starts_with(x)))
}

/// How they begin: names of C++, Rust and blocks, and what the libraries of the systems call their own.
const RUNTIMES: &str = "
_Z __Z _RC _RI _RM _RN _RX _RY _Block_ __Block_
_CxxThrowException _IO_ _ITM_ _NSGet _RTC_ _Unwind_
__CxxFrameHandler __C_specific_handler __GSHandlerCheck __acrt_ __assert_fail __assert_rtn __chkstk __ctype_ __cxa_ __do_global_
__errno_location __error __gcc_personality_ __getmainargs __gxx_personality_ __isoc23_ __isoc99_ __libc_ __main __mingw_ __p__
__rdl_ __report_ __rust_ __scrt_ __security_ __set_app_type __setusermatherr __stack_chk_ __std_ __stdio_common_ __tls_get_addr
__tmainCRTStartup
";

const THEIRS: &str = "
auto break case char const continue default do double else enum extern float for goto if inline int long register restrict return
short signed sizeof static struct switch typedef union unsigned void volatile while
alignas alignof asm constexpr false nullptr static_assert thread_local true typeof typeof_unqual NULL
WIN32 WIN64 WINNT i386 linux mips sparc sun unix _m_prefetch _m_prefetchw
";

#[cfg(test)]
mod tests {
    use super::*;

    fn name(n: &str) -> String {
        CName::new(n, 0x6e9).to_string()
    }

    #[test]
    fn names_stay_as_they_are_if_they_can() {
        for n in [
            "main",
            "_start",
            "a$b",
            "_ZN3foo3barEv",
            "_RNvCs1234_7mycrate3foo",
            "_Unwind_Resume",
            "__libc_start_main",
            "__memcpy_chk",
            "__stack_chk_fail",
            "sub_6e9",
            "v",
            "v1x",
            "frames",
        ] {
            assert_eq!(name(n), n);
        }
    }

    #[test]
    fn others_get_the_address() {
        for (n, c) in [
            ("foo.cold", "foo_cold_6e9"),
            ("foo.part.0", "foo_part_0_6e9"),
            ("nothing(); return 0; }  /*", "nothing_return_0_6e9"),
            ("two\nlines", "two_lines_6e9"),
            ("-[Foo bar:baz:]", "_Foo_bar_baz_6e9"),
            ("?foo@@YAHXZ", "_foo_YAHXZ_6e9"),
            ("operator+", "operator_6e9"),
            ("\u{e9}", "_6e9"),
            ("", "_6e9"),
            ("3abc", "_3abc_6e9"),
            ("#7", "ordinal_7_6e9"),
            // Words of C, of compilers and of the definitions.
            ("return", "return_6e9"),
            ("__builtin_trap", "__builtin_trap_6e9"),
            ("__linux__", "__linux_6e9"),
            ("__builtin___memcpy_chk", "__builtin___memcpy_chk_6e9"),
            ("INT8_MAX", "INT8_MAX_6e9"),
            ("uint8_t", "uint8_t_6e9"),
            ("u32", "u32_6e9"),
            ("rotl32", "rotl32_6e9"),
            // Of compilers for ARM, older ones, and those of Windows, and a word that none has yet.
            ("__FP_FAST_FMAF32x", "__FP_FAST_FMAF32x_6e9"),
            ("__int16_c_suffix", "__int16_c_suffix_6e9"),
            ("__uint_c", "__uint_c_6e9"),
            ("__forceinline", "__forceinline_6e9"),
            ("_Newword", "_Newword_6e9"),
            // Registers, flags and variables.
            ("edi", "edi_6e9"),
            ("r8d", "r8d_6e9"),
            ("xmm15", "xmm15_6e9"),
            ("zf", "zf_6e9"),
            ("frame", "frame_6e9"),
            ("v12", "v12_6e9"),
            ("v1_32", "v1_32_6e9"),
            ("arg7", "arg7_6e9"),
            // What the function at another address is called.
            ("sub_401000", "sub_401000_6e9"),
        ] {
            assert_eq!(name(n), c, "{n:?}");
            assert_eq!(CName::stored(c, 0x6e9).unwrap().to_string(), c);
        }
        assert_eq!(name(&"x".repeat(300)), "x".repeat(LONGEST) + "_6e9");
        // The name of a variable again.
        assert_eq!(CName::new("v0", 0x32).to_string(), "v0_32_32");
        for bad in ["a b", "edi", "int", "sub_401000", "1a", "", "__builtin_trap", "a_6e8;"] {
            assert_eq!(CName::stored(bad, 0x6e9), None, "{bad:?}");
        }
    }

    #[test]
    fn no_name_for_two_functions() {
        let mut all = Names::default();
        let own = ["a b", "a-b", "a_b", "twice", "twice", "once", "foo.cold", "foo_cold_6", "puts"];
        for (a, n) in own.iter().enumerate() {
            all.add(n, Whose::At(a as u64));
        }
        // One function from outside whose address is kept in two places, and two of two libraries.
        for (n, library) in [("free", "a"), ("free", "a"), ("init", "a"), ("init", "b"), ("puts", "a")] {
            all.add(n, Whose::Outside(Some(library.into())));
        }
        let made: Vec<String> = own.iter().enumerate().map(|(a, n)| all.name(n, a as u64).to_string()).collect();
        let want = ["a_b_0", "a_b_1", "a_b", "twice_3", "twice_4", "once", "foo_cold_6_6", "foo_cold_6", "puts_8"];
        assert_eq!(made, want);
        let outside = [("free", 0x10), ("free", 0x18), ("init", 0x20), ("init", 0x28), ("puts", 0x30)];
        let made = outside.map(|(n, a)| all.name(n, a).to_string());
        assert_eq!(made, ["free", "free", "init_20", "init_28", "puts_30"]);
    }
}
