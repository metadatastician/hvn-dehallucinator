// SPDX-License-Identifier: MPL-2.0
// SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
//! Does not compile, so no case runs: a claim of passes here has no
//! measurement under it. The type error is deliberate.

pub fn add(a: u32, b: u32) -> u32 { a + b + "1" }

#[cfg(test)]
mod tests {
    use super::add;
    #[test] fn zero() { assert_eq!(add(0, 0), 0); }
}
