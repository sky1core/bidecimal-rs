//! `sum_is_negative` with `kernel::cmp` replaced by a stub that asserts the
//! W128 format and the Verus precondition of `cmp_128`, which `cmp` calls at
//! W128, and returns any ordering.
//!
//! Verus proves that `cmp_128` returns the order of its operands' exact
//! values. This harness proves that, for every ordering of the two magnitudes,
//! `sum_is_negative` returns the sign of a nonzero exact sum or difference:
//! the common sign for equal effective signs, and otherwise the effective sign
//! of the operand with the larger magnitude.

use core::cmp::Ordering;
use core::sync::atomic::{AtomicBool, AtomicI32, AtomicU8, AtomicU64, Ordering as Memory};

use crate::layout::{Unpacked, Width};

struct Recorded {
    calls: AtomicU8,
    order: AtomicU8,
    a_neg: AtomicBool,
    a_high: AtomicU64,
    a_low: AtomicU64,
    a_exp: AtomicI32,
    b_neg: AtomicBool,
    b_high: AtomicU64,
    b_low: AtomicU64,
    b_exp: AtomicI32,
}

static CMP: Recorded = Recorded {
    calls: AtomicU8::new(0),
    order: AtomicU8::new(0),
    a_neg: AtomicBool::new(false),
    a_high: AtomicU64::new(0),
    a_low: AtomicU64::new(0),
    a_exp: AtomicI32::new(0),
    b_neg: AtomicBool::new(false),
    b_high: AtomicU64::new(0),
    b_low: AtomicU64::new(0),
    b_exp: AtomicI32::new(0),
};

const P34: u128 = 10_000_000_000_000_000_000_000_000_000_000_000;

/// Decimal128 range, written out: coefficient below `10^34`, exponent in
/// `-6176..=6111`.
fn in_decimal128_range(v: Unpacked) -> bool {
    v.coeff < P34 && v.exp >= -6176 && v.exp <= 6111
}

fn cmp_stub<W: Width>(a: Unpacked, b: Unpacked) -> Ordering {
    kani::assert(
        W::LAYOUT.digits == 34 && W::LAYOUT.qmin == -6176 && W::LAYOUT.qmax == 6111,
        "CMP_WIDTH",
    );
    kani::assert(
        in_decimal128_range(a) && in_decimal128_range(b),
        "CMP_REQUIRES",
    );
    CMP.calls.fetch_add(1, Memory::SeqCst);
    CMP.a_neg.store(a.neg, Memory::SeqCst);
    CMP.a_high.store((a.coeff >> 64) as u64, Memory::SeqCst);
    CMP.a_low.store(a.coeff as u64, Memory::SeqCst);
    CMP.a_exp.store(a.exp, Memory::SeqCst);
    CMP.b_neg.store(b.neg, Memory::SeqCst);
    CMP.b_high.store((b.coeff >> 64) as u64, Memory::SeqCst);
    CMP.b_low.store(b.coeff as u64, Memory::SeqCst);
    CMP.b_exp.store(b.exp, Memory::SeqCst);
    let order = kani::any::<u8>() % 3;
    CMP.order.store(order, Memory::SeqCst);
    match order {
        0 => Ordering::Less,
        1 => Ordering::Equal,
        _ => Ordering::Greater,
    }
}

fn recorded(neg: &AtomicBool, high: &AtomicU64, low: &AtomicU64, exp: &AtomicI32) -> Unpacked {
    Unpacked {
        neg: neg.load(Memory::SeqCst),
        coeff: (u128::from(high.load(Memory::SeqCst)) << 64) | u128::from(low.load(Memory::SeqCst)),
        exp: exp.load(Memory::SeqCst),
    }
}

fn any_decimal128_fields() -> Unpacked {
    let v = Unpacked {
        neg: kani::any(),
        coeff: kani::any(),
        exp: kani::any(),
    };
    kani::assume(in_decimal128_range(v));
    v
}

#[kani::proof]
#[kani::stub(crate::kernel::cmp, cmp_stub)]
fn sum_is_negative_gives_the_sign_of_a_nonzero_sum() {
    let x = any_decimal128_fields();
    let y = any_decimal128_fields();
    let subtract: bool = kani::any();
    let got = super::sum_is_negative(x, y, subtract);
    let y_neg = y.neg != subtract;
    if x.neg == y_neg {
        kani::assume(x.coeff != 0 || y.coeff != 0);
        kani::assert(got == x.neg, "COMMON_SIGN");
        kani::assert(
            CMP.calls.load(Memory::SeqCst) == 0,
            "NO_CMP_FOR_COMMON_SIGN",
        );
    } else {
        kani::assert(CMP.calls.load(Memory::SeqCst) == 1, "CMP_CALLED_ONCE");
        let a = recorded(&CMP.a_neg, &CMP.a_high, &CMP.a_low, &CMP.a_exp);
        let b = recorded(&CMP.b_neg, &CMP.b_high, &CMP.b_low, &CMP.b_exp);
        kani::assert(
            !a.neg
                && a.coeff == x.coeff
                && a.exp == x.exp
                && !b.neg
                && b.coeff == y.coeff
                && b.exp == y.exp,
            "CMP_ON_MAGNITUDES",
        );
        let order = CMP.order.load(Memory::SeqCst);
        // Equal magnitudes with opposite effective signs give a zero sum,
        // outside the function's contract.
        kani::assume(order != 1);
        kani::cover!(order == 0, "COVER_SECOND_LARGER");
        kani::cover!(order == 2, "COVER_FIRST_LARGER");
        let want = if order == 0 { y_neg } else { x.neg };
        kani::assert(got == want, "LARGER_MAGNITUDE_SIGN");
    }
    kani::cover!(subtract && x.neg == y.neg, "COVER_SUBTRACT_OPPOSITE");
}
