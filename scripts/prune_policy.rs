// SPDX-License-Identifier: MPL-2.0

/// What to do with a Dependabot updates list after classifying its entries.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PruneDecision {
    RefuseEmpty,
    Unchanged,
    Rewrite,
}

/// Rewrite only when at least one ecosystem is retained and one is removed.
///
/// ```
/// use hvn_mint_tools::{decision, PruneDecision::*};
/// assert_eq!(decision(0, 0), RefuseEmpty);
/// assert_eq!(decision(0, 2), RefuseEmpty);
/// assert_eq!(decision(2, 0), Unchanged);
/// assert_eq!(decision(2, 1), Rewrite);
/// ```
pub fn decision(kept: usize, dropped: usize) -> PruneDecision {
    if kept == 0 {
        PruneDecision::RefuseEmpty
    } else if dropped == 0 {
        PruneDecision::Unchanged
    } else {
        PruneDecision::Rewrite
    }
}
