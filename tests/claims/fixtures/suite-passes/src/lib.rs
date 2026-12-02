// SPDX-License-Identifier: MPL-2.0
// SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
//! Four cases, all passing: the claim "4 cases passed" is TRUE here.

pub fn add(a: u32, b: u32) -> u32 { a + b }

#[cfg(test)]
mod tests {
    use super::add;
    #[test] fn zero()      { assert_eq!(add(0, 0), 0); }
    #[test] fn one()       { assert_eq!(add(1, 0), 1); }
    #[test] fn commutes()  { assert_eq!(add(2, 3), add(3, 2)); }
    #[test] fn carries()   { assert_eq!(add(9, 1), 10); }
}
