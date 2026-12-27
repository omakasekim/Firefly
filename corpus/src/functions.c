/* Small functions as they are found in every kind of program. No library is used, so that all code in the samples
 * is ours. self_test() runs them all and gives 0 if every result is right: an obfuscated build must still do. */
#include "sample.h"

#define KEEP __attribute__((noinline))

KEEP u32 gcd(u32 a, u32 b) {
    while (b) {
        u32 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

KEEP u32 mix(u32 x, u32 y) {
    x ^= y + 0x9e3779b9u;
    x += (x << 6) ^ (x >> 2);
    x = (x & 0xffff00ffu) | ((x ^ y) & 0xff00u);
    return x - (y | 5);
}

KEEP u32 clamp(int v, int low, int high) {
    if (v < low) return (u32)low;
    if (v > high) return (u32)high;
    return (u32)v;
}

KEEP u32 classify(u32 kind, u32 v) {
    switch (kind) {
    case 0: return v + 1;
    case 1: return v * 3;
    case 2: return v ^ 0x5a5a;
    case 3: return v >> 3;
    case 4: return ~v;
    case 5: return v % 10;
    case 6: return (v << 5) | (v >> 27);
    default: return 0;
    }
}

KEEP u32 count_bits(u64 v) {
    u32 n = 0;
    for (; v; v &= v - 1) n++;
    return n;
}

KEEP u32 length(const char *s) {
    u32 n = 0;
    while (s[n]) n++;
    return n;
}

KEEP u32 fnv1a(const u8 *p, u32 n) {
    u32 h = 0x811c9dc5u;
    for (u32 i = 0; i < n; i++) h = (h ^ p[i]) * 0x01000193u;
    return h;
}

KEEP u32 ror13(const char *s) {
    u32 h = 0;
    for (; *s; s++) h = ((h >> 13) | (h << 19)) + (u8)*s;
    return h;
}

KEEP u32 adler(const u8 *p, u32 n) {
    u32 a = 1, b = 0;
    for (u32 i = 0; i < n; i++) {
        a = (a + p[i]) % 65521;
        b = (b + a) % 65521;
    }
    return b << 16 | a;
}

KEEP u32 crc(const u8 *p, u32 n) {
    u32 c = ~0u;
    for (u32 i = 0; i < n; i++) {
        c ^= p[i];
        for (int k = 0; k < 8; k++) c = c >> 1 ^ (0xedb88320u & -(c & 1));
    }
    return ~c;
}

KEEP void decode(u8 *out, const u8 *in, u32 n, u8 key) {
    for (u32 i = 0; i < n; i++) {
        out[i] = in[i] ^ key;
        key = (u8)(key * 5 + 1);
    }
}

KEEP void tea(u32 *v, const u32 *k) {
    u32 a = v[0], b = v[1], s = 0;
    for (int i = 0; i < 32; i++) {
        s += 0x9e3779b9u;
        a += ((b << 4) + k[0]) ^ (b + s) ^ ((b >> 5) + k[1]);
        b += ((a << 4) + k[2]) ^ (a + s) ^ ((a >> 5) + k[3]);
    }
    v[0] = a;
    v[1] = b;
}

KEEP void sort(int *v, int n) {
    for (int i = 1; i < n; i++) {
        int x = v[i], j = i - 1;
        while (j >= 0 && v[j] > x) {
            v[j + 1] = v[j];
            j--;
        }
        v[j + 1] = x;
    }
}

KEEP int find(const int *v, int n, int x) {
    int a = 0, b = n - 1;
    while (a <= b) {
        int m = a + (b - a) / 2;
        if (v[m] == x) return m;
        if (v[m] < x) a = m + 1;
        else b = m - 1;
    }
    return -1;
}

KEEP u32 license_check(u32 user, u32 serial) {
    u32 want = mix(user, 0x1337) ^ 0xa5a5a5a5u;
    if (serial == 0) return 0;
    if ((serial ^ want) & 0xffff) return 1;
    return serial >> 16 == want >> 16 ? 2 : 1;
}

static const u8 text[] = "The quick brown fox jumps over the lazy dog";

u32 self_test(void) {
    u32 n = sizeof text - 1;
    if (gcd(1071, 462) != 21 || gcd(0, 5) != 5) return 1;
    if (mix(1, 2) != 0x488b2aa1u) return 2;
    if (clamp(-5, -2, 9) != (u32)-2 || clamp(50, -2, 9) != 9 || clamp(4, -2, 9) != 4) return 3;
    if (classify(0, 7) != 8 || classify(1, 7) != 21 || classify(2, 7) != 0x5a5d || classify(3, 80) != 10) return 4;
    if (classify(4, 7) != ~7u || classify(5, 37) != 7 || classify(6, 0x80000001u) != 48 || classify(7, 7)) return 5;
    if (count_bits(0xf0f00000000000ffull) != 16 || count_bits(0)) return 6;
    if (length((const char *)text) != n) return 7;
    if (fnv1a(text, n) != 0x048fff90u) return 8;
    if (ror13("LoadLibraryA") != 0xec0e4e8eu) return 9;
    if (adler(text, n) != 0x5bdc0fdau) return 10;
    if (crc(text, n) != 0x414fa339u) return 11;
    u8 a[48], b[48];
    decode(a, text, n, 0x37);
    decode(b, a, n, 0x37);
    if (a[0] == 'T' || fnv1a(b, n) != 0x048fff90u) return 12;
    u32 v[2] = {0, 0}, k[4] = {0, 0, 0, 0};
    tea(v, k);
    if (v[0] != 0x41ea3a0au || v[1] != 0x94baa940u) return 13;
    int s[7] = {5, -3, 9, 0, 2, 2, -8};
    sort(s, 7);
    if (s[0] != -8 || s[1] != -3 || s[4] != 2 || s[6] != 9) return 14;
    if (find(s, 7, 5) != 5 || find(s, 7, 1) != -1) return 15;
    u32 right = mix(7, 0x1337) ^ 0xa5a5a5a5u;
    if (license_check(7, right) != 2 || license_check(7, right + 1) != 1 || license_check(7, 0)) return 16;
    return 0;
}
