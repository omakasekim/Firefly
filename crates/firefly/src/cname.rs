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
    let first = |all: &[&str]| all.iter().any(|x| n.starts_with(x));
    let last = |all: &[&str]| all.iter().any(|x| n.ends_with(x));
    // INT8_MAX and _LP64, __linux__, uint8_t.
    let macros =
        !n.bytes().any(|b| b.is_ascii_lowercase()) && (n.starts_with('_') || last(&["_MAX", "_MIN", "_C", "_WIDTH"]));
    let marked = n.starts_with("__") && last(&["__", "_defined"]);
    macros || marked || last(&["_t"]) || first(&FAMILIES) || ALL.contains(n)
}

const FAMILIES: [&str; 12] = [
    "__arm_",
    "__atomic_",
    "__builtin_",
    "__c11_",
    "__has_",
    "__hip_atomic_",
    "__is_target_",
    "__opencl_atomic_",
    "__scoped_atomic_",
    "__sync_",
    "_mm_",
    "TARGET_",
];

const THEIRS: &str = "
auto break case char const continue default do double else enum extern float for goto if inline int long register restrict return
short signed sizeof static struct switch typedef union unsigned void volatile while
alignas alignof asm constexpr false nullptr static_assert thread_local true typeof typeof_unqual i386 linux unix NULL
_Accum _Alignas _Alignof _Atomic _BitInt _Bool _Complex _Countof _Decimal128 _Decimal32 _Decimal64 _Decimal64x _ExtInt _Float128
_Float128x _Float16 _Float32 _Float32x _Float64 _Float64x _Fract _Generic _Imaginary _Maxof _Minof _Nonnull _Noreturn
_Null_unspecified _Nullable _Nullable_result _Pragma _Sat _Static_assert _Thread_local
__CFConstantStringClassReference __NSConstantString __alignof __amd64 __arithmetic_fence __arm64 __asm __attribute __auto_type
__bf16 __block __building_module __cdecl __complex __const __core2 __declspec __fastcall __float128 __float80 __fp16 __funcref
__i386 __ibm128 __imag __inline __int128 __is_bitwise_cloneable __is_destructible __is_identifier __is_nothrow_destructible __k8
__linux __mfp8 __nonnull __null __null_unspecified __nullable __nullptr __objc_no __objc_yes __pascal __ptrauth
__ptrauth_restricted_intptr __rdtsc __real __regcall __restrict __seg_fs __seg_gs __signed __stdcall __stdint_join3 __strong
__thiscall __thread __transaction_atomic __transaction_cancel __transaction_relaxed __typeof __typeof_unqual __unix
__unsafe_unretained __vectorcall __volatile __warn_memset_zero_len __weak __x86_64 __xray_customevent __xray_typedevent
_m_prefetch _m_prefetchw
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
            "__libc_start_main",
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
            ("INT8_MAX", "INT8_MAX_6e9"),
            ("uint8_t", "uint8_t_6e9"),
            ("u32", "u32_6e9"),
            ("rotl32", "rotl32_6e9"),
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
