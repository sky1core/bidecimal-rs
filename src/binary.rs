#![deny(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic
)]

//! Manual binary floating-point conversion. See the scaling and
//! single-rounding arguments in docs/VERIFICATION.md.

use crate::layout::{InRange, Unpacked, Width};
use crate::operand::sealed::Class;
use crate::tables::{
    BINARY_POW5, BINARY_POW5_CACHE, BINARY_POW5_CACHE_EXT, F32_POW10, F64_POW10, pow10, pow10_64,
};

pub(crate) enum Converted<W: Width> {
    Finite(InRange<W>),
    Infinite(bool),
    Nan { neg: bool, payload: u128 },
}

struct Text {
    bytes: [u8; 48],
    start: usize,
}

impl Text {
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "scientific prepends at most 41 bytes into 48 bytes; start is positive before each write"
    )]
    fn prepend(&mut self, byte: u8) {
        self.start -= 1;
        self.bytes[self.start] = byte;
    }

    #[expect(
        clippy::arithmetic_side_effects,
        reason = "division decreases the integer; each remainder is below 10 and width is decremented only when positive"
    )]
    fn integer(&mut self, mut value: u64, mut width: u32) {
        loop {
            self.prepend(b'0' + (value % 10) as u8);
            value /= 10;
            width = width.saturating_sub(1);
            if value == 0 && width == 0 {
                break;
            }
        }
    }

    #[expect(
        clippy::expect_used,
        reason = "start is within the 48-byte buffer and all written bytes are ASCII digits, signs or e"
    )]
    fn as_str(&self) -> &str {
        core::str::from_utf8(self.bytes.get(self.start..).expect("bounded text"))
            .expect("ASCII scientific notation")
    }
}

#[expect(
    clippy::arithmetic_side_effects,
    reason = "the divisor is the nonzero constant 10^19; splitting a <=34-digit coefficient leaves a <=15-digit high part and a 19-digit low part"
)]
fn scientific(value: Unpacked) -> Text {
    let mut text = Text {
        bytes: [0; 48],
        start: 48,
    };
    text.integer(u64::from(value.exp.unsigned_abs()), 1);
    if value.exp < 0 {
        text.prepend(b'-');
    }
    text.prepend(b'e');
    if value.coeff <= u128::from(u64::MAX) {
        text.integer(value.coeff as u64, 1);
    } else {
        let divisor = u128::from(pow10_64(19));
        text.integer((value.coeff % divisor) as u64, 19);
        text.integer((value.coeff / divisor) as u64, 1);
    }
    if value.neg {
        text.prepend(b'-');
    }
    text
}

#[expect(
    clippy::expect_used,
    reason = "the Clinger exponent |q|<=22 indexes the 23 exact powers"
)]
pub(crate) fn to_f64(value: Class) -> f64 {
    match value {
        Class::Finite(value) => {
            if cfg!(not(all(target_arch = "x86", not(target_feature = "sse2"))))
                && value.coeff <= 1_u128 << 53
                && value.exp.unsigned_abs() <= 22
            {
                let power = *F64_POW10
                    .get(value.exp.unsigned_abs() as usize)
                    .expect("Clinger exponent within table");
                let coefficient = value.coeff as u64 as f64;
                let magnitude = if value.exp < 0 {
                    coefficient / power
                } else {
                    coefficient * power
                };
                if value.neg { -magnitude } else { magnitude }
            } else {
                to_f64_general(value)
            }
        }
        Class::Infinite(neg) => f64::from_bits((u64::from(neg) << 63) | 0x7ff0_0000_0000_0000),
        Class::Nan { neg, payload } => {
            let payload = if payload < (1_u128 << 51) {
                payload as u64
            } else {
                0
            };
            f64::from_bits((u64::from(neg) << 63) | 0x7ff8_0000_0000_0000 | payload)
        }
    }
}

#[inline(never)]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::expect_used,
    reason = "extended Clinger multiplies C<=2^53 by 10^k<=10^15 in u128; scientific writes a nonempty valid finite decimal literal; core parsing returns a rounded value, including infinity or zero on range overflow or underflow"
)]
fn to_f64_general(value: Unpacked) -> f64 {
    if cfg!(not(all(target_arch = "x86", not(target_feature = "sse2"))))
        && value.exp > 22
        && value.exp <= 37
        && value.coeff <= 1_u128 << 53
    {
        let integer = value.coeff * u128::from(pow10_64((value.exp - 22) as u32));
        // Both operands are exact: integer <= 2^53 and 10^22 = 5^22 * 2^22.
        // The final multiply is the only rounding of C * 10^q.
        if integer <= 1_u128 << 53 {
            let magnitude = integer as u64 as f64 * F64_POW10[22];
            return if value.neg { -magnitude } else { magnitude };
        }
    }
    if let Some(bits) = cached_binary::<false>(value) {
        return f64::from_bits(bits);
    }
    scientific(value)
        .as_str()
        .parse()
        .expect("valid exact decimal")
}

#[expect(
    clippy::expect_used,
    reason = "the Clinger exponent |q|<=10 indexes the 11 exact powers"
)]
pub(crate) fn to_f32(value: Class) -> f32 {
    match value {
        Class::Finite(value) => {
            if cfg!(not(all(target_arch = "x86", not(target_feature = "sse2"))))
                && value.coeff <= 1_u128 << 24
                && value.exp.unsigned_abs() <= 10
            {
                let power = *F32_POW10
                    .get(value.exp.unsigned_abs() as usize)
                    .expect("Clinger exponent within table");
                let coefficient = value.coeff as u32 as f32;
                let magnitude = if value.exp < 0 {
                    coefficient / power
                } else {
                    coefficient * power
                };
                if value.neg { -magnitude } else { magnitude }
            } else if value.coeff != 0
                && value.coeff <= u128::from(u64::MAX)
                && value.exp < 0
                && value.exp >= -17
            {
                rational_f32::<false>(value)
            } else {
                to_f32_general(value)
            }
        }
        Class::Infinite(neg) => f32::from_bits((u32::from(neg) << 31) | 0x7f80_0000),
        Class::Nan { neg, payload } => {
            let payload = if payload < (1_u128 << 22) {
                payload as u32
            } else {
                0
            };
            f32::from_bits((u32::from(neg) << 31) | 0x7fc0_0000 | payload)
        }
    }
}

#[inline(never)]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::expect_used,
    reason = "extended Clinger multiplies C<=2^24 by 10^k<=10^7 in u128 and uses table index 10; scientific writes valid exact decimal syntax and parse is instantiated directly for f32; range endpoints return rounded infinity or signed zero, not a syntax error"
)]
fn to_f32_general(value: Unpacked) -> f32 {
    if cfg!(not(all(target_arch = "x86", not(target_feature = "sse2"))))
        && value.exp > 10
        && value.exp <= 17
        && value.coeff <= 1_u128 << 24
    {
        let integer = value.coeff * u128::from(pow10_64((value.exp - 10) as u32));
        // integer <= 2^24 and 10^10 are exact f32 operands, so only the product rounds.
        if integer <= 1_u128 << 24 {
            let magnitude = integer as u32 as f32 * F32_POW10[10];
            return if value.neg { -magnitude } else { magnitude };
        }
    }
    if let Some(bits) = cached_binary::<true>(value) {
        return f32::from_bits(bits as u32);
    }
    if value.exp < 0 && value.exp >= -37 {
        return rational_f32::<true>(value);
    }
    scientific(value)
        .as_str()
        .parse()
        .expect("valid exact decimal")
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "C<10^34; truncation drops 1..15 digits to w<10^19; q in -342..308 indexes 651 entries; normalized w is 64 bits, exact carrying multiplies form 192 bits, shifts are bounded by leading_zeros<64"
)]
fn cached_binary<const SINGLE: bool>(value: Unpacked) -> Option<u64> {
    let (fraction, bias, max_exp, sign) = if SINGLE {
        (23, 127, 127, u64::from(value.neg) << 31)
    } else {
        (52, 1023, 1023, u64::from(value.neg) << 63)
    };
    if value.coeff == 0 {
        return Some(sign);
    }
    let mut q = value.exp;
    let (w, truncated) = if value.coeff > u128::from(u64::MAX) {
        let drop = crate::kernel::digits(value.coeff) - 19;
        let (w, remainder) = crate::kernel::div_rem_pow10(value.coeff, drop);
        q += drop as i32;
        (w as u64, remainder != 0)
    } else {
        (value.coeff as u64, false)
    };
    let infinity = ((2 * bias + 1) as u64) << fraction;
    if q > if SINGLE { 38 } else { 308 } {
        return Some(sign | infinity);
    }
    if q < if SINGLE { -64 } else { -342 } {
        return Some(sign);
    }
    let cache = BINARY_POW5_CACHE[(q + 342) as usize];
    let zeros = w.leading_zeros();
    let normalized = w << zeros;
    let (_, carry) = normalized.carrying_mul(cache as u64, 0);
    let (middle, high) = normalized.carrying_mul((cache >> 64) as u64, carry);
    let lower = (u128::from(high) << 64) | u128::from(middle);
    // The floored 128-bit cache loses <1 unit; dropping the product's low
    // limb adds <1. A discarded decimal tail adds <cache / 2^(64-zeros).
    let error = if truncated {
        (cache >> (64 - zeros)) + 3
    } else {
        2
    };
    let upper = lower.checked_add(error)?;
    let scale = ((q * 217706) >> 16) - 63 - zeros as i32;
    let exponent = lower.bit_width() as i32 - 1 + scale;
    if exponent > max_exp {
        return Some(sign | infinity);
    }
    let shift =
        (lower.bit_width() - fraction - 1).max((1 - bias - fraction as i32 - scale).max(0) as u32);
    if shift > 128 {
        return Some(sign);
    }
    let lo = rounded_binary_significand(lower, shift);
    let hi = rounded_binary_significand(upper, shift);
    if lo != hi {
        return None;
    }
    let bits = if exponent < 1 - bias {
        lo
    } else {
        (((exponent + bias - 1) as u64) << fraction) + lo
    };
    Some(sign | bits.min(infinity))
}

#[expect(
    clippy::arithmetic_side_effects,
    reason = "shift is 74..128 (f64) or 103..128 (f32); the quotient has at most 53 bits before its rounding increment, the remainder mask and halfway shifts are below 128"
)]
fn rounded_binary_significand(value: u128, shift: u32) -> u64 {
    if shift == 128 {
        return u64::from(value > 1_u128 << 127);
    }
    let quotient = (value >> shift) as u64;
    let remainder = value & ((1_u128 << shift) - 1);
    let halfway = 1_u128 << (shift - 1);
    quotient + u64::from(remainder > halfway || (remainder == halfway && quotient & 1 != 0))
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "narrow: 0<C<2^64, k<=17, scaled N<2^64 and D<2^41; wide: C<10^34, k<=37, normalization and 24-bit scaling fit u128 since bit_width(5^37)+24<128. The result is normal f32 in both cases; remainder*2 fits u128"
)]
fn rational_f32<const WIDE: bool>(value: Unpacked) -> f32 {
    let numerator = value.coeff;
    let k = value.exp.unsigned_abs();
    let denominator = BINARY_POW5[k as usize];
    let mut exponent = numerator.bit_width() as i32 - denominator.bit_width() as i32;
    let below = if exponent >= 0 {
        numerator < denominator << exponent
    } else {
        numerator << -exponent < denominator
    };
    exponent -= i32::from(below);
    let shift = 23 - exponent;
    let (numerator, denominator) = if shift >= 0 {
        (numerator << shift, denominator)
    } else {
        (numerator, denominator << -shift)
    };
    let (mut coefficient, increment) = if WIDE {
        let quotient = (numerator / denominator) as u32;
        let remainder = numerator % denominator;
        (
            quotient,
            remainder * 2 > denominator || (remainder * 2 == denominator && quotient & 1 != 0),
        )
    } else {
        let numerator = numerator as u64;
        let denominator = denominator as u64;
        let quotient = (numerator / denominator) as u32;
        let remainder = numerator % denominator;
        (
            quotient,
            remainder * 2 > denominator || (remainder * 2 == denominator && quotient & 1 != 0),
        )
    };
    coefficient += u32::from(increment);
    if coefficient == 1 << 24 {
        coefficient >>= 1;
        exponent += 1;
    }
    let biased = (exponent - k as i32 + 127) as u32;
    f32::from_bits((u32::from(value.neg) << 31) | (biased << 23) | (coefficient - (1 << 23)))
}

pub(crate) fn from_f64<W: Width>(value: f64) -> Converted<W> {
    from_bits::<W, false>(value.to_bits())
}

pub(crate) fn from_f32<W: Width>(value: f32) -> Converted<W> {
    from_bits::<W, true>(u64::from(value.to_bits()))
}

#[expect(
    clippy::arithmetic_side_effects,
    reason = "field widths are constants: every shift is <=63 and every mask is a power of two minus one"
)]
fn from_bits<W: Width, const SINGLE: bool>(bits: u64) -> Converted<W> {
    let (fraction_bits, bias, exponent_mask, sign_bit, source_digits) = if SINGLE {
        (23, 127, 255, 31, f32::DIGITS)
    } else {
        (52, 1023, 2047, 63, f64::DIGITS)
    };
    let neg = bits >> sign_bit != 0;
    let fraction = bits & ((1_u64 << fraction_bits) - 1);
    let raw_exponent = (bits >> fraction_bits) & exponent_mask;
    if raw_exponent == exponent_mask {
        return if fraction == 0 {
            Converted::Infinite(neg)
        } else {
            Converted::Nan {
                neg,
                payload: u128::from(fraction & ((1_u64 << (fraction_bits - 1)) - 1)),
            }
        };
    }
    if raw_exponent == 0 && fraction == 0 {
        return Converted::Finite(InRange::unchecked(Unpacked {
            neg,
            coeff: 0,
            exp: 0,
        }));
    }

    let (significand, exponent) = reduced_significand(fraction, raw_exponent, fraction_bits, bias);
    let precision = W::LAYOUT.digits.min(source_digits);
    if let Some(integer) = exact_integer(significand, exponent) {
        return rounded_integer::<W>(integer, exponent.min(0), neg, precision);
    }
    let (coefficient, quantum) =
        rounded_by_cached_power(significand, exponent, precision, W::LAYOUT.qmin);
    finish::<W>(coefficient, quantum, neg, precision)
}

/// The finite nonzero source value as `m * 2^e`, where `m` is odd if `e < 0`.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "m<2^53 and -1074<=e<=971; m is nonzero, so the shift is <=52 and leaves e<=0"
)]
fn reduced_significand(
    fraction: u64,
    raw_exponent: u64,
    fraction_bits: i32,
    bias: i32,
) -> (u64, i32) {
    let (significand, exponent) = if raw_exponent == 0 {
        (fraction, 1 - bias - fraction_bits)
    } else {
        (
            fraction | 1_u64 << fraction_bits,
            raw_exponent as i32 - bias - fraction_bits,
        )
    };
    if exponent >= 0 {
        return (significand, exponent);
    }
    let cancelled = significand.trailing_zeros().min(exponent.unsigned_abs());
    (significand >> cancelled, exponent + cancelled as i32)
}

/// `m * 2^e` in units of `10^min(e, 0)`, if the bit widths certify that it
/// fits u128.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "m<2^53 and e<=971 bound the sums; the shift and the product run only below 2^128"
)]
fn exact_integer(significand: u64, exponent: i32) -> Option<u128> {
    if exponent >= 0 {
        return (significand.bit_width() + exponent as u32 <= 128)
            .then(|| u128::from(significand) << exponent);
    }
    let power = BINARY_POW5.get(exponent.unsigned_abs() as usize)?;
    (significand.bit_width() + power.bit_width() <= 128).then(|| u128::from(significand) * power)
}

#[expect(
    clippy::arithmetic_side_effects,
    reason = "integer is nonzero and has <=39 digits; drop<=1074, but the divisor is read only for drop<=len; drop=39 is below half since integer<2^128<5*10^38; other divisors fit u128 and quotient<=10^15"
)]
fn rounded_integer<W: Width>(
    integer: u128,
    quantum: i32,
    neg: bool,
    precision: u32,
) -> Converted<W> {
    let len = crate::kernel::digits(integer);
    let drop = len
        .saturating_sub(precision)
        .max((W::LAYOUT.qmin - quantum).max(0) as u32);
    let coefficient = if drop == 0 {
        integer
    } else if drop > len || drop >= 39 {
        0
    } else {
        let divisor = pow10(drop);
        let coefficient = integer / divisor;
        let remainder = integer % divisor;
        coefficient
            + u128::from(
                remainder > divisor / 2 || (remainder == divisor / 2 && coefficient & 1 != 0),
            )
    };
    finish::<W>(coefficient, quantum + drop as i32, neg, precision)
}

#[expect(
    clippy::arithmetic_side_effects,
    reason = "coefficient<=10^precision for precision in 6..=15; exponent>=qmin and <=1074 before carry. Sealed widths have P=7/16/34; padding<P, table powers<=10^34 and multiplication is checked"
)]
fn finish<W: Width>(
    mut coefficient: u128,
    mut exponent: i32,
    neg: bool,
    precision: u32,
) -> Converted<W> {
    if coefficient == pow10(precision) {
        coefficient /= 10;
        exponent += 1;
    }
    if coefficient == 0 {
        return Converted::Finite(InRange::unchecked(Unpacked {
            neg,
            coeff: 0,
            exp: 0,
        }));
    }
    if exponent > W::LAYOUT.qmax {
        let padding = (exponent - W::LAYOUT.qmax) as u32;
        if padding >= W::LAYOUT.digits {
            return Converted::Infinite(neg);
        }
        match coefficient.checked_mul(pow10(padding)) {
            Some(padded) if padded < pow10(W::LAYOUT.digits) => {
                coefficient = padded;
                exponent = W::LAYOUT.qmax;
            }
            _ => return Converted::Infinite(neg),
        }
    }
    // Every caller passes q>=qmin; carry can only raise it. The branch above
    // enforces q<=qmax and coefficient<10^P. P and precision are positive, so
    // q=0 zero and every retained nonzero result satisfy InRange's
    // preconditions.
    Converted::Finite(InRange::unchecked(Unpacked {
        neg,
        coeff: coefficient,
        exp: exponent,
    }))
}

// Fixed-point logarithms, not general-purpose approximations. Arithmetic
// signed shifts implement floor, including negative exponents. The exact
// identities over these finite domains are checked with BigUint in tests:
// floor(E * log10(2)) = (E * 78913) >> 18, -1074 <= E <= 1023;
// floor(s * log2(10)) = (s * 217706) >> 16, -342 <= s <= 338.
// Both products fit i32. Changing the supported source format requires
// re-establishing the domains, cache coverage and these integer identities.

// The decimal quantum q for values in [2^E, 2^(E+1)), the cached power for
// 10^-q, and the right shift that scales the upper 128 product bits to x/10^q.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "E in -1074..=1023, precision in 6..=15 and qmin<=-101 give s in -302..=338, so both products fit i32 and both table indexes are in range"
)]
fn cached_scale(binary_order: i32, precision: u32, qmin: i32) -> (u128, i32, i32) {
    // Since 2^E <= x < 2^(E+1), floor(log10(2^E)) underestimates
    // floor(log10(x)) by at most one. Before the qmin clamp, scaling by
    // 10^-q gives less than 2*10^precision, so at most one decimal digit
    // must be dropped. The clamp can only decrease the scaled value.
    let quantum = (((binary_order * 78913) >> 18) - precision as i32 + 1).max(qmin);
    let s = -quantum;
    let power = if s <= 308 {
        BINARY_POW5_CACHE[(s + 342) as usize]
    } else {
        BINARY_POW5_CACHE_EXT[(s - 309) as usize]
    };
    (power, quantum, 126 - binary_order - ((s * 217706) >> 16))
}

// Round m * 2^e once to a coefficient and a decimal quantum. Called only for
// values the exact u128 paths do not take, with 0 < m < 2^53 and precision in
// {6, 7, 15}. The exact scaled value lies in [low, low+2] units of 2^-shift.
// For none of these inputs does that interval contain a rounding midpoint or
// the digit-count threshold, so rounding low rounds the exact value;
// no_input_scales_to_a_rounding_boundary checks this for every input.
#[inline(never)]
#[expect(
    clippy::arithmetic_side_effects,
    reason = "m has at most 53 bits, so E is in -1074..=1023; a 64-by-128-bit product shifted right by 64 is below 2^128; the quantum is at least qmin and at most 302"
)]
fn rounded_by_cached_power(m: u64, e: i32, precision: u32, qmin: i32) -> (u128, i32) {
    let (power, quantum, shift) = cached_scale(e + m.bit_width() as i32 - 1, precision, qmin);
    let w = u128::from(m << m.leading_zeros());
    let low = w * (power >> 64) + ((w * u128::from(power as u64)) >> 64);
    let (coefficient, dropped) = round_scaled(low, shift, precision);
    (coefficient, quantum + i32::from(dropped))
}

// Nearest-even integer rounding of h * 2^-shift, and whether one decimal
// digit was dropped to keep `precision` digits.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "every cached scale has shift>=77; 128 and larger shifts have their own branches; the coefficient is at most 10^precision"
)]
fn round_scaled(h: u128, shift: i32, precision: u32) -> (u128, bool) {
    if shift >= 128 {
        return (u128::from(shift == 128 && h > 1_u128 << 127), false);
    }
    let integer = h >> shift;
    let fraction = h & ((1_u128 << shift) - 1);
    if integer >= pow10(precision) {
        let quotient = integer / 10;
        let digit = integer % 10;
        let up = digit > 5 || (digit == 5 && (fraction != 0 || quotient & 1 != 0));
        (quotient + u128::from(up), true)
    } else {
        let half = 1_u128 << (shift - 1);
        let up = fraction > half || (fraction == half && integer & 1 != 0);
        (integer + u128::from(up), false)
    }
}

#[cfg(test)]
#[path = "interval_tests.rs"]
mod interval_tests;
