//! Fixed-width IEEE 754-2019 decimal types with exact or explicitly rounded
//! results.
//!
//! | Type | Storage | Significant digits | Exponent q (coefficient × 10^q) |
//! |---|---|---|---|
//! | [`Decimal32`] | 4 bytes | 7 | −101 … 90 |
//! | [`Decimal64`] | 8 bytes | 16 | −398 … 369 |
//! | [`Decimal128`] | 16 bytes | 34 | −6176 … 6111 |
//!
//! A value is the BID encoding of the IEEE 754-2019 interchange format of its
//! width. Every finite value is supported: zeros of either sign and every
//! representation (cohort member) of every finite number. So are both
//! infinities and quiet and signaling NaNs, with the IEEE 754-2019 results
//! for decimal operations on them and no status flags. Binary conversions
//! use their separately documented project NaN bit policy.
//! [`OrderedDecimal`] gives `Eq`, `Ord`, and `Hash` for use as a key, as
//! `OrderedFloat` does for `f64`.
//!
//! # Results
//!
//! Apart from the explicit binary floating-point conversions, every operation
//! returns the exact result, a result rounded in a direction the caller named,
//! an IEEE 754-2019 infinity or NaN, or an [`Error`], without default rounding.
//! Division by zero gives an infinity, or NaN for `0 / 0`, also with finite
//! operands. The binary conversions instead use their fixed nearest-even
//! contract and return values without errors or status flags.
//!
//! - Addition, subtraction, multiplication, division, narrowing conversion,
//!   and parsing have a form without a direction and a `_rounded` form that
//!   takes a [`Rounding`].
//! - For those arithmetic, narrowing and parsing operations, without a
//!   direction a result whose exact magnitude exceeds the largest finite
//!   value is [`Error::Overflow`]; any other nonrepresentable result is
//!   [`Error::Inexact`].
//! - With a direction, a result that is not exactly representable is rounded
//!   once in that direction and uses the least possible exponent. When the
//!   result, rounded in that direction as if the exponent range were
//!   unbounded, exceeds the largest finite value of the result type in
//!   magnitude, it is the IEEE 754-2019 overflow result for that direction:
//!   an infinity or the largest finite value of the result's sign.
//! - Quantize and rounding to a multiple always take a [`Rounding`] and round
//!   once in that direction. Their result exponent and errors are documented
//!   on each method.
//! - The inherent `to_f64`/`to_f32` methods round the exact decimal value
//!   directly to the target binary format, nearest with ties to even.
//!   `from_f64`/`from_f32` round the exact binary value once to at most
//!   `min(Self::DIGITS, 15)`/`min(Self::DIGITS, 6)` significant decimal digits
//!   and then remove fractional trailing zeros. Overflow gives signed
//!   infinity; underflow is gradual or signed zero. Binary-to-decimal zero
//!   has exponent zero. These methods do not change other operations.
//! - An exact result uses the preferred exponent of the operation, or the
//!   representable exponent closest to it.
//! - The sign of a zero result follows IEEE 754-2019; where that sign depends
//!   on the rounding direction, a call without a direction gives +0.
//! - No operation panics; failures of fallible operations are reported
//!   through [`Result`].
//!
//! # Features
//!
//! The optional `serde` feature implements `Serialize` and `Deserialize` for
//! all three decimal types and [`OrderedDecimal<T>`], keeping `no_std` without
//! requiring allocation. Serialization uses [`Display`](core::fmt::Display)
//! strings. Deserialization accepts strings or exact integers and requires
//! a format supporting `deserialize_any`. Fractional values must be sent as
//! strings; floating-point inputs are rejected. String round trips do not
//! retain positive exponents (coefficient 1, exponent 5 becomes `"100000"`) or NaN sign, payload,
//! or signaling state. `OrderedDecimal<T>` delegates to its wrapped value.
//!
//! # Example
//!
//! ```
//! use bidecimal::{Decimal32, Decimal64, Decimal128, Error, Rounding};
//!
//! let a = Decimal32::parse("1.53")?;
//! let b = Decimal64::parse("2.5")?;
//! let product = Decimal128::mul(a, b)?;
//! assert_eq!(product.to_string(), "3.825");
//!
//! let step = Decimal32::parse("0.05")?;
//! let floor = a.round_to_multiple(step, Rounding::TowardNegative)?;
//! assert_eq!(floor.to_string(), "1.50");
//!
//! assert_eq!(Decimal32::parse("1.23456789"), Err(Error::Inexact));
//! # Ok::<(), Error>(())
//! ```

#![no_std]
#![cfg_attr(not(verus_keep_ghost), forbid(unsafe_code))]
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#![deny(missing_docs)]
#![cfg_attr(
    test,
    allow(
        clippy::disallowed_methods,
        reason = "tests compute powers independently of the library tables"
    )
)]

#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

mod binary;
mod display;
mod error;
mod kernel;
mod layout;
mod narrow;
mod operand;
mod ordered;
mod parse;
mod rounding;
#[cfg(feature = "serde")]
mod serde_support;
mod tables;
mod types;
#[cfg(verus_keep_ghost)]
mod verus_goal;
#[cfg(verus_keep_ghost)]
mod verus_model;
#[cfg(verus_keep_ghost)]
mod verus_std;

pub use error::Error;
pub use operand::Operand;
pub use ordered::OrderedDecimal;
pub use rounding::Rounding;
pub use types::{Decimal32, Decimal64, Decimal128, Stripped};

#[cfg(any(
    test,
    feature = "sqlx-0_9-mysql",
    feature = "diesel-2-mysql",
    feature = "mysql_common-0_37",
    feature = "sqlx-0_9-postgres",
    feature = "diesel-2-postgres",
    feature = "postgres-types-0_2"
))]
extern crate std;

#[cfg(any(
    feature = "sqlx-0_9-mysql",
    feature = "diesel-2-mysql",
    feature = "mysql_common-0_37",
    feature = "sqlx-0_9-postgres",
    feature = "diesel-2-postgres",
    feature = "postgres-types-0_2"
))]
mod database;

#[cfg(kani)]
mod addsub_proofs;
#[cfg(test)]
mod addsub_tests;
#[cfg(test)]
mod bits_tests;
#[cfg(test)]
mod compare_tests;
#[cfg(test)]
mod convert_tests;
#[cfg(test)]
mod div_tests;
#[cfg(test)]
mod fit_tests;
#[cfg(test)]
mod format_tests;
#[cfg(test)]
mod int_scale_tests;
#[cfg(test)]
mod kernel_tests;
#[cfg(kani)]
mod layout_proofs;
#[cfg(test)]
mod mul_tests;
#[cfg(kani)]
mod muldiv_proofs;
#[cfg(test)]
mod multiple_tests;
#[cfg(test)]
mod parse_tests;
#[cfg(test)]
mod quantize_tests;
#[cfg(test)]
mod refbid;
#[cfg(kani)]
mod route_proofs;
#[cfg(all(test, feature = "serde"))]
mod serde_tests;
#[cfg(kani)]
mod special_proofs;
#[cfg(test)]
mod special_tests;
#[cfg(test)]
mod test_support;
#[cfg(test)]
mod trailing_zero_tests;

#[cfg(test)]
mod binary_float_tests;
