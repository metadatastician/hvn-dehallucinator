{-# OPTIONS --safe --without-K --cubical-compatible #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
module ZeroTotalComplete where

open import ResidualEvidence.Prelude
open import Fibre using (complete; task; status; running)
open import EngineCore

-- Must fail. Before issue #61 the model let `update` run on a 0-item state,
-- so a counted zero over nothing wrote COMPLETE (task 0 0 1 complete), which
-- the engine refuses (exit 1, PR #60). The model now refuses it too
-- (EngineCore.update-zero-total-refused, EngineCore.complete-has-baseline).
invalid : status (after (update (counted 0)) (task 0 0 0 running)) ≡ complete
invalid = refl   -- refused here
