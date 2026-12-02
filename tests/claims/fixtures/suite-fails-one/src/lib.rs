// SPDX-License-Identifier: MPL-2.0
// SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
//! Four cases, one failing (3 passed, 1 failed): the claim "4 cases passed"
//! is FALSE here. The failure is deliberate and is what the test must catch.

pub fn add(a: u32, b: u32) -> u32 { a + b }

#[cfg(test)]
mod tests {
    use super::add;
    #[test] fn zero()      { assert_eq!(add(0, 0), 0); }
    #[test] fn one()       { assert_eq!(add(1, 0), 1); }
    #[test] fn commutes()  { assert_eq!(add(2, 3), add(3, 2)); }
    #[test] fn wrong_sum() { assert_eq!(add(2, 2), 5, "deliberately false"); }
}
