//! Constants of ciphers, hashes and checks: as tables in the file, and in the instructions of one function.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use crate::code::Code;
use crate::signature::Signature;
use crate::{Constant, Place, Triage};

const MOST: usize = 2000;

/// The substitution box of AES, from its definition.
fn aes_box() -> [u8; 256] {
    let mut out = [0; 256];
    // 3 generates the field; the inverse of 3^n is 3^(255-n).
    let mut powers = [0u8; 255];
    let mut p = 1u8;
    for x in &mut powers {
        *x = p;
        p ^= p << 1 ^ if p & 0x80 != 0 { 0x1b } else { 0 };
    }
    out[0] = 0x63;
    for n in 0..255 {
        let i = powers[(255 - n) % 255];
        out[usize::from(powers[n])] =
            i ^ i.rotate_left(1) ^ i.rotate_left(2) ^ i.rotate_left(3) ^ i.rotate_left(4) ^ 0x63;
    }
    out
}

fn crc_table(poly: u32) -> Vec<u32> {
    (0..8u32).map(|i| (0..8).fold(i, |c, _| c >> 1 ^ if c & 1 == 1 { poly } else { 0 })).collect()
}

/// The largest number whose `n`-th power is not above `v`.
fn root(v: u128, n: u32) -> u128 {
    let (mut lo, mut hi) = (0u128, 1u128 << 45);
    while lo < hi {
        let m = (lo + hi).div_ceil(2);
        if m.checked_pow(n).is_some_and(|p| p <= v) { lo = m } else { hi = m - 1 }
    }
    lo
}

const PRIMES: [u128; 8] = [2, 3, 5, 7, 11, 13, 17, 19];

/// The first constants of SHA-256: digits of cube roots of primes.
fn sha256_k() -> Vec<u32> {
    PRIMES.iter().map(|p| root(p << 96, 3) as u32).collect()
}

#[cfg(test)]
fn sha256_start() -> Vec<u32> {
    PRIMES.iter().map(|p| root(p << 64, 2) as u32).collect()
}

fn md5_t() -> Vec<u32> {
    (1..=8).map(|i| (f64::from(i).sin().abs() * 4_294_967_296.0) as u32).collect()
}

struct Table {
    algorithm: &'static str,
    what: &'static str,
    bytes: Vec<u8>,
}

fn tables() -> Vec<Table> {
    let sbox = aes_box();
    let mut inverse = [0u8; 256];
    sbox.iter().enumerate().for_each(|(i, v)| inverse[usize::from(*v)] = i as u8);
    let mut out = Vec::new();
    let mut bytes = |algorithm, what, b: &[u8]| out.push(Table { algorithm, what, bytes: b.to_vec() });
    bytes("AES", "S-box", &sbox);
    bytes("AES", "inverse S-box", &inverse);
    bytes("DES", "initial permutation", &[58, 50, 42, 34, 26, 18, 10, 2, 60, 52, 44, 36, 28, 20, 12, 4]);
    bytes("DES", "key permutation", &[57, 49, 41, 33, 25, 17, 9, 1, 58, 50, 42, 34, 26, 18]);
    bytes("DES", "S-box", &[14, 4, 13, 1, 2, 15, 11, 8, 3, 10, 6, 12, 5, 9, 0, 7]);
    bytes("RC2", "table", &[0xd9, 0x78, 0xf9, 0xc4, 0x19, 0xdd, 0xb5, 0xed, 0x28, 0xe9, 0xfd, 0x79]);
    bytes("SM4", "S-box", &[0xd6, 0x90, 0xe9, 0xfe, 0xcc, 0xe1, 0x3d, 0xb7, 0x16, 0xb6, 0x14, 0xc2]);
    bytes("Camellia", "S-box", &[112, 130, 44, 236, 179, 39, 192, 229, 228, 133, 87, 53]);
    bytes("Whirlpool", "S-box", &[0x18, 0x23, 0xc6, 0xe8, 0x87, 0xb8, 0x01, 0x4f, 0x36, 0xa6, 0xd2, 0xf5]);
    bytes("MD2", "table", &[41, 46, 67, 201, 162, 216, 124, 1, 61, 54, 84, 161]);
    bytes("ChaCha20 or Salsa20", "constant for 256-bit keys", b"expand 32-byte k");
    bytes("ChaCha20 or Salsa20", "constant for 128-bit keys", b"expand 16-byte k");
    bytes("Base64", "alphabet", b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789");
    bytes("Base32", "alphabet", b"ABCDEFGHIJKLMNOPQRSTUVWXYZ234567");
    bytes("Base58", "alphabet", b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz");
    bytes("RSA or another public key", "PEM key", b"-----BEGIN PUBLIC KEY-----");
    bytes("RSA", "PEM key", b"-----BEGIN RSA PUBLIC KEY-----");
    bytes("RSA", "private PEM key", b"-----BEGIN RSA PRIVATE KEY-----");
    bytes("RSA", "object identifier", &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01]);
    bytes("Elliptic curves", "object identifier", &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01]);

    let te: Vec<u32> = sbox[..4]
        .iter()
        .map(|s| {
            let double = s << 1 ^ if s & 0x80 != 0 { 0x1b } else { 0 };
            u32::from_be_bytes([double, *s, *s, double ^ s])
        })
        .collect();
    let mut words = |algorithm, what, w: &[u32]| {
        out.push(Table { algorithm, what, bytes: w.iter().flat_map(|w| w.to_le_bytes()).collect() });
        out.push(Table { algorithm, what, bytes: w.iter().flat_map(|w| w.to_be_bytes()).collect() });
    };
    words("AES", "table of a round", &te);
    words("CRC-32", "table", &crc_table(0xedb8_8320));
    words("CRC-32C", "table", &crc_table(0x82f6_3b78));
    words("CRC-32", "table, highest bit first", &[0, 0x04c1_1db7, 0x0982_3b6e, 0x0d43_26d9, 0x1304_76dc]);
    words("SHA-256", "constants of the rounds", &sha256_k());
    words("MD5", "constants of the steps", &md5_t()[..4]);
    words("Blowfish", "digits of pi", &[0x243f_6a88, 0x85a3_08d3, 0x1319_8a2e, 0x0370_7344]);
    for g in GROUPS.iter().filter(|g| g.values.len() >= 4 && g.values.iter().all(|v| *v <= u64::from(u32::MAX))) {
        let w: Vec<u32> = g.values[..4].iter().map(|v| *v as u32).collect();
        words(g.algorithm, g.what, &w);
    }
    let mut long = |algorithm, what, w: &[u64]| {
        out.push(Table { algorithm, what, bytes: w.iter().flat_map(|w| w.to_le_bytes()).collect() });
        out.push(Table { algorithm, what, bytes: w.iter().flat_map(|w| w.to_be_bytes()).collect() });
    };
    long("SHA-512", "constants of the rounds", &[0x428a_2f98_d728_ae22, 0x7137_4491_23ef_65cd]);
    long("SHA-512 or BLAKE2b", "initial state", &[0x6a09_e667_f3bc_c908, 0xbb67_ae85_84ca_a73b]);
    long("SHA-3", "constants of the rounds", &[1, 0x8082, 0x8000_0000_0000_808a, 0x8000_0000_8000_8000]);
    out
}

/// Numbers that say something when so many of them are in one function.
struct Group {
    algorithm: &'static str,
    what: &'static str,
    values: &'static [u64],
    need: usize,
}

const fn group(algorithm: &'static str, what: &'static str, values: &'static [u64], need: usize) -> Group {
    Group { algorithm, what, values, need }
}

const GROUPS: [Group; 20] = [
    group("MD5 or SHA-1", "initial state", &[0x6745_2301, 0xefcd_ab89, 0x98ba_dcfe, 0x1032_5476], 4),
    group("SHA-1", "constants of the rounds", &[0x5a82_7999, 0x6ed9_eba1, 0x8f1b_bcdc, 0xca62_c1d6], 3),
    group(
        "SHA-256",
        "initial state",
        &[0x6a09_e667, 0xbb67_ae85, 0x3c6e_f372, 0xa54f_f53a, 0x510e_527f, 0x9b05_688c, 0x1f83_d9ab, 0x5be0_cd19],
        4,
    ),
    group("SHA-224", "initial state", &[0xc105_9ed8, 0x367c_d507, 0x3070_dd17, 0xf70e_5939], 4),
    group("SHA-256", "constants of the rounds", &[0x428a_2f98, 0x7137_4491, 0xb5c0_fbcf, 0xe9b5_dba5], 4),
    group(
        "SHA-512 or BLAKE2b",
        "initial state",
        &[0x6a09_e667_f3bc_c908, 0xbb67_ae85_84ca_a73b, 0x3c6e_f372_fe94_f82b, 0xa54f_f53a_5f1d_36f1],
        3,
    ),
    group("SM3", "initial state", &[0x7380_166f, 0x4914_b2b9, 0x1724_42d7, 0xda8a_0600], 3),
    group("MD5", "constants of the steps", &[0xd76a_a478, 0xe8c7_b756, 0x2420_70db, 0xc1bd_ceee], 4),
    group("ChaCha20 or Salsa20", "constant for 256-bit keys", &[0x6170_7865, 0x3320_646e, 0x7962_2d32, 0x6b20_6574], 3),
    group("Poly1305", "mask of the key", &[0x0fff_fffc_0fff_ffff, 0x0fff_fffc_0fff_fffc], 2),
    group("RC5 or RC6", "constants of the key", &[0xb7e1_5163, 0x9e37_79b9], 2),
    group("TEA, XTEA or XXTEA", "delta; hashes mix with the same number", &[0x9e37_79b9], 1),
    group("TEA, XTEA or XXTEA", "delta, negated; hashes mix with the same number", &[0x61c8_8647], 1),
    group("CRC-32", "polynomial", &[0xedb8_8320], 1),
    group("CRC-32C", "polynomial", &[0x82f6_3b78], 1),
    group("FNV", "offset and prime of 32 bits", &[0x811c_9dc5, 0x0100_0193], 2),
    group("FNV", "offset and prime of 64 bits", &[0xcbf2_9ce4_8422_2325, 0x0000_0100_0000_01b3], 2),
    group("MurmurHash3", "constants", &[0xcc9e_2d51, 0x1b87_3593], 2),
    group("xxHash", "primes", &[0x9e37_79b1, 0x85eb_ca77, 0xc2b2_ae3d, 0x27d4_eb2f], 2),
    group("SipHash", "constants", &[0x736f_6d65_7073_6575, 0x646f_7261_6e64_6f6d], 2),
];

pub(crate) fn collect(place: &Place, code: &Code, signature: &Signature, t: &mut Triage) {
    t.crypto = find(place, code, signature);
    if t.crypto.len() >= MOST {
        t.notes.push(format!("more than {MOST} constants of ciphers and checks; the rest is not listed"));
    }
}

fn find(place: &Place, code: &Code, signature: &Signature) -> Vec<Constant> {
    let bytes = place.data;
    let mut out: Vec<Constant> = Vec::new();
    let tables = tables();
    let mut first: HashMap<[u8; 4], Vec<usize>> = HashMap::new();
    // Almost every place in the file is sorted out by its first two bytes.
    let mut maybe = vec![false; 1 << 16];
    for (n, t) in tables.iter().enumerate() {
        let b = &t.bytes;
        first.entry([b[0], b[1], b[2], b[3]]).or_default().push(n);
        maybe[usize::from(b[0]) << 8 | usize::from(b[1])] = true;
    }
    for (i, b) in bytes.windows(4).enumerate() {
        if !maybe[usize::from(b[0]) << 8 | usize::from(b[1])] {
            continue;
        }
        for t in first.get(&[b[0], b[1], b[2], b[3]]).into_iter().flatten().map(|n| &tables[*n]) {
            if bytes[i..].starts_with(&t.bytes) && out.len() < MOST {
                let (offset, addr) = place.of(i);
                // Every certificate names the algorithm of its key.
                if !signature.names(offset, t.bytes.len()) {
                    let (algorithm, what) = (t.algorithm.into(), t.what.into());
                    out.push(Constant { algorithm, what, offset, addr, function: None });
                }
            }
        }
    }
    // Two tables can begin with the same numbers.
    out.dedup_by(|a, b| a.offset == b.offset && a.algorithm == b.algorithm);

    let wanted: BTreeSet<u64> = GROUPS.iter().flat_map(|g| g.values.iter().copied()).collect();
    let mut by_function: BTreeMap<Option<u64>, BTreeMap<u64, u64>> = BTreeMap::new();
    for (v, at, f) in &code.numbers {
        // Of a number of 32 bits the upper half is only the sign.
        let v = if *v >> 31 == 0x1_ffff_ffff { *v & 0xffff_ffff } else { *v };
        if wanted.contains(&v) {
            by_function.entry(*f).or_default().entry(v).or_insert(*at);
        }
    }
    for (f, there) in by_function {
        let hit = |g: &&Group| g.values.iter().filter(|v| there.contains_key(v)).count() >= g.need;
        let hits: Vec<&Group> = GROUPS.iter().filter(hit).collect();
        for g in &hits {
            // RC5 has the number of TEA, too.
            if g.need == 1 && hits.iter().any(|o| o.need > 1 && o.values.contains(&g.values[0])) {
                continue;
            }
            let at = g.values.iter().find_map(|v| there.get(v)).copied().unwrap_or(0);
            if out.len() < MOST {
                out.push(Constant {
                    algorithm: g.algorithm.into(),
                    what: g.what.into(),
                    offset: place.offset(at).unwrap_or(0),
                    addr: Some(at),
                    function: f,
                });
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tables_are_the_published_ones() {
        let s = aes_box();
        assert_eq!(s[..8], [0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5]);
        assert_eq!((s[0x53], s[0xff]), (0xed, 0x16));
        assert_eq!(crc_table(0xedb8_8320)[1..4], [0x7707_3096, 0xee0e_612c, 0x9909_51ba]);
        assert_eq!(sha256_k()[..4], [0x428a_2f98, 0x7137_4491, 0xb5c0_fbcf, 0xe9b5_dba5]);
        assert_eq!(sha256_start(), GROUPS[2].values.iter().map(|v| *v as u32).collect::<Vec<_>>());
        assert_eq!(md5_t()[..4], [0xd76a_a478, 0xe8c7_b756, 0x2420_70db, 0xc1bd_ceee]);
        assert!(tables().iter().all(|t| t.bytes.len() >= 7));
        assert!(tables().iter().any(|t| t.bytes[..4] == 0xc663_63a5u32.to_be_bytes()));
    }
}
