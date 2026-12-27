//! Sets of numbers. A condition that compares one term with constants says no more than that its value is in such a
//! set, however it is written, so conditions on the same term can be joined and written in one way.

use firefly_ir::{Width, mask};

/// Numbers of `w` bits, as sorted ranges from the first to the last number. No two of them touch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Set {
    w: Width,
    parts: Vec<(u128, u128)>,
}

impl Set {
    pub fn none(w: Width) -> Set {
        Set { w, parts: vec![] }
    }

    /// From `lo` upwards to `hi`, both included. If `hi` is below `lo`, the way leads over the largest number to 0.
    pub fn between(w: Width, lo: u128, hi: u128) -> Set {
        let (lo, hi) = (lo & mask(w), hi & mask(w));
        if lo <= hi { Set { w, parts: vec![(lo, hi)] } } else { Set::of(w, vec![(0, hi), (lo, mask(w))]) }
    }

    fn of(w: Width, mut parts: Vec<(u128, u128)>) -> Set {
        parts.sort_unstable();
        let mut out: Vec<(u128, u128)> = vec![];
        for (lo, hi) in parts {
            match out.last_mut() {
                Some(last) if lo <= last.1 || lo - last.1 == 1 => last.1 = last.1.max(hi),
                _ => out.push((lo, hi)),
            }
        }
        Set { w, parts: out }
    }

    pub fn is_empty(&self) -> bool {
        self.parts.is_empty()
    }

    pub fn is_all(&self) -> bool {
        self.parts == [(0, mask(self.w))]
    }

    pub fn has(&self, v: u128) -> bool {
        self.parts.iter().any(|(lo, hi)| (*lo..=*hi).contains(&v))
    }

    pub fn not(&self) -> Set {
        let mut parts = vec![];
        // The first number that is not decided yet, if there is one.
        let mut next = Some(0);
        for (lo, hi) in &self.parts {
            if let Some(n) = next
                && n < *lo
            {
                parts.push((n, lo - 1));
            }
            next = (*hi < mask(self.w)).then(|| hi + 1);
        }
        parts.extend(next.map(|n| (n, mask(self.w))));
        Set { w: self.w, parts }
    }

    pub fn or(&self, o: &Set) -> Set {
        Set::of(self.w, self.parts.iter().chain(&o.parts).copied().collect())
    }

    pub fn and(&self, o: &Set) -> Set {
        self.not().or(&o.not()).not()
    }

    pub fn xor(&self, o: &Set) -> Set {
        self.or(o).and(&self.and(o).not())
    }

    /// All numbers that are in the set after `c` was added to them.
    pub fn minus(&self, c: u128) -> Set {
        let moved = |v: u128| v.wrapping_sub(c) & mask(self.w);
        let each = self.parts.iter().flat_map(|(lo, hi)| {
            if hi - lo == mask(self.w) { vec![(*lo, *hi)] } else { Set::between(self.w, moved(*lo), moved(*hi)).parts }
        });
        Set::of(self.w, each.collect())
    }

    /// The numbers of the set that fit into fewer bits.
    pub fn narrow(&self, w: Width) -> Set {
        let most = mask(w);
        let parts = self.parts.iter().filter(|p| p.0 <= most).map(|(lo, hi)| (*lo, (*hi).min(most))).collect();
        Set { w, parts }
    }

    /// The first and the last number, if the set is one range on the circle on which 0 follows the largest number.
    pub fn arc(&self) -> Option<(u128, u128)> {
        match self.parts[..] {
            [(lo, hi)] => Some((lo, hi)),
            [(0, hi), (lo, last)] if last == mask(self.w) => Some((lo, hi)),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Each operation against a list of all numbers of 3 bits, for all sets of them.
    #[test]
    fn sets_are_sets() {
        let of = |bits: u32| {
            (0..8u128).filter(|v| bits >> v & 1 == 1).fold(Set::none(3), |s, v| s.or(&Set::between(3, v, v)))
        };
        let bits = |s: &Set| (0..8u128).filter(|v| s.has(*v)).fold(0u32, |b, v| b | 1 << v);
        for a in 0..256u32 {
            let s = of(a);
            assert_eq!(bits(&s), a);
            assert_eq!((s.is_empty(), s.is_all()), (a == 0, a == 255));
            assert_eq!(bits(&s.not()), !a & 255);
            assert_eq!(bits(&s.narrow(2)), a & 15);
            for c in 0..8u128 {
                let want = (0..8u128).filter(|v| s.has((v + c) & 7)).fold(0, |b, v| b | 1 << v);
                assert_eq!(bits(&s.minus(c)), want);
                // Equal sets are written in the same way.
                assert_eq!(s.minus(c), of(want));
            }
            if let Some((lo, hi)) = s.arc() {
                assert_eq!(Set::between(3, lo, hi), s);
            }
            for b in 0..256u32 {
                let t = of(b);
                assert_eq!((s.or(&t), s.and(&t), s.xor(&t)), (of(a | b), of(a & b), of(a ^ b)));
            }
        }
    }

    #[test]
    fn the_largest_width() {
        let all = Set::between(128, 0, u128::MAX);
        assert!(all.is_all() && all.not().is_empty() && all.minus(5).is_all());
        let s = Set::between(128, u128::MAX, 3);
        assert_eq!(s.arc(), Some((u128::MAX, 3)));
        assert_eq!(s.minus(4).arc(), Some((u128::MAX - 4, u128::MAX)));
        assert_eq!(s.not().arc(), Some((4, u128::MAX - 1)));
    }
}
