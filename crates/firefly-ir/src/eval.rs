//! What the operators mean.

use crate::{BinOp, CmpOp, UnOp, Width, mask};

/// The value as a signed number.
pub fn signed(w: Width, v: u128) -> i128 {
    let up = 128 - u32::from(w);
    ((v << up) as i128) >> up
}

pub fn un(op: UnOp, w: Width, a: u128) -> u128 {
    let r = match op {
        UnOp::Not => !a,
        UnOp::Neg => a.wrapping_neg(),
    };
    r & mask(w)
}

pub fn bin(op: BinOp, w: Width, a: u128, b: u128) -> u128 {
    let bits = u128::from(w);
    let (x, y) = (signed(w, a), signed(w, b));
    let r = match op {
        BinOp::Add => a.wrapping_add(b),
        BinOp::Sub => a.wrapping_sub(b),
        BinOp::Mul => a.wrapping_mul(b),
        BinOp::UDiv => a.checked_div(b).unwrap_or(u128::MAX),
        BinOp::URem => a.checked_rem(b).unwrap_or(a),
        BinOp::SDiv if b == 0 => {
            if x < 0 {
                1
            } else {
                u128::MAX
            }
        }
        BinOp::SDiv => x.wrapping_div(y) as u128,
        BinOp::SRem if b == 0 => a,
        BinOp::SRem => x.wrapping_rem(y) as u128,
        BinOp::And => a & b,
        BinOp::Or => a | b,
        BinOp::Xor => a ^ b,
        BinOp::Shl => {
            if b < bits {
                a << b
            } else {
                0
            }
        }
        BinOp::LShr => {
            if b < bits {
                a >> b
            } else {
                0
            }
        }
        BinOp::AShr => (x >> b.min(127)) as u128,
    };
    r & mask(w)
}

pub fn cmp(op: CmpOp, w: Width, a: u128, b: u128) -> bool {
    match op {
        CmpOp::Eq => a == b,
        CmpOp::Ne => a != b,
        CmpOp::Ult => a < b,
        CmpOp::Ule => a <= b,
        CmpOp::Slt => signed(w, a) < signed(w, b),
        CmpOp::Sle => signed(w, a) <= signed(w, b),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_edges() {
        assert_eq!(bin(BinOp::UDiv, 8, 7, 0), 0xff);
        assert_eq!(bin(BinOp::URem, 8, 7, 0), 7);
        assert_eq!(bin(BinOp::SDiv, 8, 0xf9, 0), 1);
        assert_eq!(bin(BinOp::SDiv, 8, 0x80, 0xff), 0x80);
        assert_eq!(bin(BinOp::SDiv, 128, 1 << 127, u128::MAX), 1 << 127);
        assert_eq!(bin(BinOp::SRem, 8, 0xf9, 4), 0xfd);
        assert_eq!(bin(BinOp::Shl, 128, 1, 128), 0);
        assert_eq!(bin(BinOp::AShr, 8, 0x80, 200), 0xff);
        assert_eq!(bin(BinOp::AShr, 1, 1, 1), 1);
        assert_eq!(un(UnOp::Neg, 1, 1), 1);
        assert!(cmp(CmpOp::Slt, 64, 1 << 63, 0));
        assert!(!cmp(CmpOp::Ult, 64, 1 << 63, 0));
    }
}
