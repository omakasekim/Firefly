//! Reads from bytes nobody can trust: out of range is `None`, never a panic.

#[derive(Clone, Copy)]
pub struct Reader<'a> {
    data: &'a [u8],
}

impl<'a> Reader<'a> {
    pub fn new(data: &'a [u8]) -> Self {
        Reader { data }
    }

    pub fn len(&self) -> u64 {
        self.data.len() as u64
    }

    pub fn is_empty(&self) -> bool {
        self.data.is_empty()
    }

    pub fn slice(&self, at: u64, len: u64) -> Option<&'a [u8]> {
        let (a, end) = (usize::try_from(at).ok()?, usize::try_from(at.checked_add(len)?).ok()?);
        self.data.get(a..end)
    }

    /// As much of the range as the file has.
    pub fn part(&self, at: u64, len: u64) -> Reader<'a> {
        let end = at.saturating_add(len).min(self.len());
        Reader::new(self.slice(at, end.saturating_sub(at)).unwrap_or(&[]))
    }

    fn array<const N: usize>(&self, at: u64) -> Option<[u8; N]> {
        self.slice(at, N as u64)?.try_into().ok()
    }

    pub fn u8(&self, at: u64) -> Option<u8> {
        self.array::<1>(at).map(|b| b[0])
    }

    pub fn u16(&self, at: u64) -> Option<u16> {
        self.array(at).map(u16::from_le_bytes)
    }

    pub fn u32(&self, at: u64) -> Option<u32> {
        self.array(at).map(u32::from_le_bytes)
    }

    pub fn u64(&self, at: u64) -> Option<u64> {
        self.array(at).map(u64::from_le_bytes)
    }

    pub fn u32_be(&self, at: u64) -> Option<u32> {
        self.array(at).map(u32::from_be_bytes)
    }

    pub fn u64_be(&self, at: u64) -> Option<u64> {
        self.array(at).map(u64::from_be_bytes)
    }

    /// Text up to a zero byte, at most `max` bytes. What is not UTF-8 is replaced.
    pub fn text(&self, at: u64, max: u64) -> Option<String> {
        let rest = self.part(at, max).data;
        if at >= self.len() {
            return None;
        }
        let end = rest.iter().position(|b| *b == 0).unwrap_or(rest.len());
        Some(String::from_utf8_lossy(&rest[..end]).into_owned())
    }

    /// An unsigned LEB128 number, and where the next byte is.
    pub fn uleb(&self, mut at: u64) -> Option<(u64, u64)> {
        let mut v = 0u64;
        for i in 0..10 {
            let b = self.u8(at)?;
            at += 1;
            let part = u64::from(b & 0x7f);
            if i == 9 && part > 1 {
                return None;
            }
            v |= part << (7 * i);
            if b & 0x80 == 0 {
                return Some((v, at));
            }
        }
        None
    }

    /// A signed LEB128 number, and where the next byte is.
    pub fn sleb(&self, mut at: u64) -> Option<(i64, u64)> {
        let mut v = 0i64;
        for i in 0..10u32 {
            let b = self.u8(at)?;
            at += 1;
            v |= i64::from(b & 0x7f).checked_shl(7 * i).unwrap_or(0);
            if b & 0x80 == 0 {
                let used = 7 * (i + 1);
                if used < 64 && b & 0x40 != 0 {
                    v |= -1i64 << used;
                }
                return Some((v, at));
            }
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn leb() {
        let r = Reader::new(&[0xe5, 0x8e, 0x26, 0x7f, 0x80, 0x7f, 0x80]);
        assert_eq!(r.uleb(0), Some((624_485, 3)));
        assert_eq!(r.sleb(3), Some((-1, 4)));
        assert_eq!(r.sleb(4), Some((-128, 6)));
        assert_eq!(r.uleb(6), None);
        assert_eq!(Reader::new(&[0xff; 12]).uleb(0), None);
    }

    #[test]
    fn out_of_range() {
        let r = Reader::new(b"abc");
        assert_eq!(r.u32(0), None);
        assert_eq!(r.u8(u64::MAX), None);
        assert_eq!(r.slice(1, u64::MAX), None);
        assert_eq!(r.text(1, 99).as_deref(), Some("bc"));
        assert_eq!(r.text(3, 99), None);
        assert_eq!(r.part(2, u64::MAX).len(), 1);
        assert_eq!(r.part(9, 1).len(), 0);
    }
}
