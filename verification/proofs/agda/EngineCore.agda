{-# OPTIONS --safe --without-K --cubical-compatible #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell

-- The engine's command semantics, mechanised (HD-1, re-derived 2026-10-14).
--
-- The 2026-08-27 EngineCore.lean is in nothing pushed; this re-derives its
-- claims in the proof kernel (Agda --safe --without-K) rather than Lean, which
-- the estate keeps as provenance only. The model is engine/Engine.hs read
-- command by command:
--
--   init n            n > 0: write n / 0 / 0 / RUNNING             exit 0
--                     n = 0: refused, state untouched (a baseline of
--                     0 makes COMPLETE vacuous; PR #60)            exit 1
--   init-from r       a counted baseline n > 0 as init; a counted 0
--                     or a failed reading: refused, untouched       exit 1
--   init-unbound      init or init-from naming a verifier that does   exit 1
--                     not resolve on the allowlist: refused, untouched
--                     (ADR 0004; a bound verifier later revoked or
--                     missing is a failed reading, update failed)
--   attempt           refuseIfStopped; bumpOrTrip                    exit 0 / 1 / 3
--   update r          on a 0-item state: refused, untouched        exit 1
--                     (PR #60, issue #61); otherwise
--                     refuseIfStopped; bumpOrTrip; then a count m
--                     derives completed and status (Fibre.update), and
--                     a failed count demotes COMPLETE (Fibre.refuse) exit 0 / 1 / 3 / 4
--   verify r          read only; a count exits 0, a failed reading   exit 0 / 4
--                     exits 4 (unmeasured), as update does
--   status            read only                                      exit 0
--
-- The verifier's output is a Reading: a count, or a failure. Nothing a caller
-- types is a Reading; the engine obtains it by running the verifier. The state,
-- `update` and `refuse` are Fibre's, so the two models cannot drift apart.
--
-- Proved here:
--   guarantee              COMPLETE is introduced by no command except an
--                          update whose reading is a counted zero
--   update-complete-only-from-zero (on a baseline of at least one item),
--   update-zero-total-refused, update-complete, init-never-complete
--   complete-has-baseline  COMPLETE stands only over a baseline of at least
--                          one item, in every run from the start state
--                          (issue #61; engine/Engine.hs#parseState refuses a
--                          state file that breaks it)
--   init-zero-refused, init-from-zero-refused   (PR #60)
--   regress, refuse-demotes, nonzero-not-complete
--   attempt-charges, update-charges
--   attempt-trips, update-trips, stop-refuses-attempt, stop-refuses-update
--   stop-absorbs           a stopped engine stays stopped under any run of
--                          non-reset commands
--   verify-read-only, verify-unmeasured, show-read-only, init-resets,
--   init-from-measures,
--   init-from-failed-unchanged, init-unbound-refused (ADR 0004)
--   within-preserved       the attempt budget bounds every run: a state that
--                          is not stopped has attempts <= total + 5
--   bounded-preserved      completed <= total
--   agrees-update, agrees-refuse   the update branches are Fibre's
--   incident               the Incident replayed; incident-original, the
--                          original engine writing COMPLETE from a typed 0
--
-- PROOF-POLICY section 4 exception (metadatastician/standards,
-- 3-practice/PROOF-POLICY.adoc, owner decision 2026-11-09). Obligation:
-- HD-1A, the engine's command semantics. These statements are about
-- Engine.hs, so section 1 makes them engineering, whose mapped prover is
-- Idris2. Tool: Agda, because the model is stated over Fibre and through it
-- residual-evidence-types' Agda Core, pinned; Idris2 cannot import that Core.
-- Recorded in docs/status/PROOF-STATUS.adoc.
--
-- Checked by scripts/check-agda-kernel.sh (residual-evidence-types pinned, via
-- Fibre) under --safe --without-K --cubical-compatible --no-libraries. That
-- this model matches Engine.hs is TESTED, not proved: tests/difftest.sh has
-- the kernel reproduce the real engine's recorded traces (HD-F-E).

module EngineCore where

open import Agda.Builtin.Nat using (_-_; _<_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import ResidualEvidence.Prelude
open import Fibre
  using (Status; running; complete; emergency-stop;
         TaskState; task; totalItems; completed; attempts; status;
         derive; demote; refuse)
  renaming (update to fibre-update)

------------------------------------------------------------------------
-- Small facts

data _⊎_ (A B : Set) : Set where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

absurd : {A : Set} → ⊥ → A
absurd ()

≤-refl : (n : Nat) → n ≤ n
≤-refl zero    = z≤n
≤-refl (suc n) = s≤s (≤-refl n)

≤-step : {m n : Nat} → m ≤ n → m ≤ suc n
≤-step z≤n     = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

-- The builtin `<` answering false is a `≤` the other way.
<-false : (m n : Nat) → (m < n) ≡ false → n ≤ m
<-false m       zero    _ = z≤n
<-false zero    (suc n) ()
<-false (suc m) (suc n) e = s≤s (<-false m n e)

monus-≤ : (t m : Nat) → (t - m) ≤ t
monus-≤ zero    zero    = z≤n
monus-≤ zero    (suc m) = z≤n
monus-≤ (suc t) zero    = ≤-refl (suc t)
monus-≤ (suc t) (suc m) = ≤-step (monus-≤ t m)

------------------------------------------------------------------------
-- Commands, readings, exits

data Reading : Set where
  counted : Nat → Reading
  failed  : Reading

data Command : Set where
  init      : Nat → Command
  init-from : Reading → Command
  -- init or init-from naming a verifier that does not resolve on the
  -- allowlist (malformed, unlisted, missing; ADR 0004): refused, untouched.
  init-unbound : Command
  attempt   : Command
  update    : Reading → Command
  verify    : Reading → Command
  show      : Command

-- Exit codes 0, 1, 3, 4 (2 is a usage error, outside the model).
data Exit : Set where
  ok refused tripped unmeasured : Exit

------------------------------------------------------------------------
-- The step function

-- bumpOrTrip: every attempt and update is charged first.
charge : TaskState → TaskState
charge (task t c a st) = task t c (suc a) st

-- The breaker trips when the charged count exceeds totalItems + attemptSlack (5).
trips : TaskState → Bool
trips (task t c a st) = (t + 5) < suc a

stop : TaskState → TaskState
stop (task t c a st) = task t c a emergency-stop

Continue : Set
Continue = TaskState → TaskState × Exit

tripOr : Bool → TaskState → Continue → TaskState × Exit
tripOr true  s′ k = stop s′ , tripped
tripOr false s′ k = k s′

-- refuseIfStopped, then bumpOrTrip, then the command's own work.
guarded : Status → TaskState → Continue → TaskState × Exit
guarded emergency-stop s k = s , refused
guarded running        s k = tripOr (trips s) (charge s) k
guarded complete       s k = tripOr (trips s) (charge s) k

-- `update` on a state whose totalItems is 0 is refused before anything is
-- charged: exit 1, state untouched (engine/Engine.hs#updateFromVerifier, PR #60,
-- issue #61). The engine refuses a stopped state first; both refusals leave the
-- state as it was, so the order does not show.
baselined : TaskState → Continue → TaskState × Exit
baselined (task zero    c a st) k = task zero c a st , refused
baselined (task (suc t) c a st) k = guarded st (task (suc t) c a st) k

charged : Continue
charged s′ = s′ , ok

measured : Nat → Continue
measured m (task t c a st) = task t (t - m) a (derive m) , ok

unconfirmed : Continue
unconfirmed (task t c a st) = task t c a (demote st) , unmeasured

-- What an update does once charged, by reading.
continuation : Reading → Continue
continuation (counted m) = measured m
continuation failed      = unconfirmed

step : Command → TaskState → TaskState × Exit
step (init zero)             s = s , refused
step (init (suc n))          s = task (suc n) 0 0 running , ok
step (init-from (counted zero))    s = s , refused
step (init-from (counted (suc n))) s = task (suc n) 0 0 running , ok
step (init-from failed)      s = s , refused
step init-unbound           s = s , refused
step attempt                 s = guarded (status s) s charged
step (update (counted m))    s = baselined s (measured m)
step (update failed)         s = baselined s unconfirmed
step (verify (counted n))    s = s , ok
step (verify failed)         s = s , unmeasured
step show                    s = s , ok

after : Command → TaskState → TaskState
after cmd s = fst (step cmd s)

------------------------------------------------------------------------
-- THE GUARANTEE

running≢complete : ¬ (running ≡ complete)
running≢complete ()

stop≢complete : ¬ (emergency-stop ≡ complete)
stop≢complete ()

demote-not-complete : (st : Status) → ¬ (demote st ≡ complete)
demote-not-complete running        ()
demote-not-complete complete       ()
demote-not-complete emergency-stop ()

-- An update writes COMPLETE only when its reading is a counted zero.
update-complete-from : (b : Bool) (t c a : Nat) (st : Status) (r : Reading) →
  status (fst (tripOr b (task t c (suc a) st) (continuation r))) ≡ complete →
  r ≡ counted 0
update-complete-from true  t c a st r ()
update-complete-from false t c a st (counted zero)    e = refl
update-complete-from false t c a st (counted (suc m)) ()
update-complete-from false t c a st failed            e = absurd (demote-not-complete st e)

-- On a baseline of at least one item, an update writes COMPLETE only when its
-- reading is a counted zero.
update-complete-only-from-zero : (r : Reading) (t c a : Nat) (st : Status) →
  status (after (update r) (task (suc t) c a st)) ≡ complete → r ≡ counted 0
update-complete-only-from-zero (counted m) t c a emergency-stop ()
update-complete-only-from-zero (counted m) t c a running  e =
  update-complete-from ((suc t + 5) < suc a) (suc t) c a running (counted m) e
update-complete-only-from-zero (counted m) t c a complete e =
  update-complete-from ((suc t + 5) < suc a) (suc t) c a complete (counted m) e
update-complete-only-from-zero failed t c a emergency-stop ()
update-complete-only-from-zero failed t c a running  e =
  update-complete-from ((suc t + 5) < suc a) (suc t) c a running failed e
update-complete-only-from-zero failed t c a complete e =
  update-complete-from ((suc t + 5) < suc a) (suc t) c a complete failed e

-- An update on a 0-item state is refused: nothing is charged or written
-- (PR #60, issue #61).
update-zero-total-refused : (r : Reading) (c a : Nat) (st : Status) →
  step (update r) (task zero c a st) ≡ (task zero c a st , refused)
update-zero-total-refused (counted m) c a st = refl
update-zero-total-refused failed      c a st = refl

-- Any update: COMPLETE afterwards was there already (a refused update), or
-- the reading was a counted zero.
update-complete : (r : Reading) (s : TaskState) → status (after (update r) s) ≡ complete →
  (status s ≡ complete) ⊎ (r ≡ counted 0)
update-complete (counted m) (task zero    c a st) e = inl e
update-complete failed      (task zero    c a st) e = inl e
update-complete r (task (suc t) c a st) e = inr (update-complete-only-from-zero r t c a st e)

-- init writes RUNNING or refuses (leaving the state): it never introduces COMPLETE.
init-never-complete : (n : Nat) (s : TaskState) → status (after (init n) s) ≡ complete → status s ≡ complete
init-never-complete zero    s e = e
init-never-complete (suc n) s ()

-- An attempt never introduces COMPLETE: it keeps the status, or stops.
attempt-keeps : (b : Bool) (t c a : Nat) (st : Status) →
  status (fst (tripOr b (task t c (suc a) st) charged)) ≡ complete → st ≡ complete
attempt-keeps true  t c a st ()
attempt-keeps false t c a st e = e

-- THE GUARANTEE: no command introduces COMPLETE except an update whose
-- reading is a counted zero. Everything else either finds COMPLETE already
-- there or does not write it.
guarantee : (cmd : Command) (s : TaskState) → status (after cmd s) ≡ complete →
  (status s ≡ complete) ⊎ (cmd ≡ update (counted 0))
guarantee (init zero)                   s e = inl e
guarantee (init (suc n))                s ()
guarantee (init-from (counted zero))    s e = inl e
guarantee (init-from (counted (suc n))) s ()
guarantee (init-from failed)      s e = inl e
guarantee init-unbound            s e = inl e
guarantee attempt (task t c a emergency-stop) e = inl e
guarantee attempt (task t c a running)  e =
  inl (attempt-keeps ((t + 5) < suc a) t c a running e)
guarantee attempt (task t c a complete) e = inl refl
guarantee (update r) s e with update-complete r s e
... | inl p = inl p
... | inr p = inr (cong update p)
guarantee (verify (counted n)) s e = inl e
guarantee (verify failed)      s e = inl e
guarantee show   s e = inl e

------------------------------------------------------------------------
-- Regress and refuse

-- A recorded COMPLETE and a non-zero count: the engine writes RUNNING.
regress : (t c a k : Nat) → ((suc t + 5) < suc a) ≡ false →
  status (after (update (counted (suc k))) (task (suc t) c a complete)) ≡ running
regress t c a k e = go ((suc t + 5) < suc a) e
  where
  go : (b : Bool) → b ≡ false →
       status (fst (tripOr b (task (suc t) c (suc a) complete) (measured (suc k)))) ≡ running
  go false refl = refl

-- A recorded COMPLETE and no count: demoted, attempt charged, nothing derived.
refuse-demotes : (t c a : Nat) → ((suc t + 5) < suc a) ≡ false →
  step (update failed) (task (suc t) c a complete) ≡ (task (suc t) c (suc a) running , unmeasured)
refuse-demotes t c a e = go ((suc t + 5) < suc a) e
  where
  go : (b : Bool) → b ≡ false →
       tripOr b (task (suc t) c (suc a) complete) unconfirmed ≡ (task (suc t) c (suc a) running , unmeasured)
  go false refl = refl

nonzero-not-complete : (k t c a : Nat) (st : Status) →
  ¬ (status (after (update (counted (suc k))) (task (suc t) c a st)) ≡ complete)
nonzero-not-complete k t c a st e with update-complete-only-from-zero (counted (suc k)) t c a st e
... | ()

------------------------------------------------------------------------
-- The attempt budget

attempt-charges : (t c a : Nat) (st : Status) → ¬ (st ≡ emergency-stop) →
  ((t + 5) < suc a) ≡ false → attempts (after attempt (task t c a st)) ≡ suc a
attempt-charges t c a emergency-stop ns e = absurd (ns refl)
attempt-charges t c a running  ns e = go ((t + 5) < suc a) e
  where
  go : (b : Bool) → b ≡ false → attempts (fst (tripOr b (task t c (suc a) running) charged)) ≡ suc a
  go false refl = refl
attempt-charges t c a complete ns e = go ((t + 5) < suc a) e
  where
  go : (b : Bool) → b ≡ false → attempts (fst (tripOr b (task t c (suc a) complete) charged)) ≡ suc a
  go false refl = refl

update-charges : (r : Reading) (t c a : Nat) (st : Status) → ¬ (st ≡ emergency-stop) →
  ((suc t + 5) < suc a) ≡ false → attempts (after (update r) (task (suc t) c a st)) ≡ suc a
update-charges r t c a emergency-stop ns e = absurd (ns refl)
update-charges (counted m) t c a running  ns e = go ((suc t + 5) < suc a) e
  where
  go : (b : Bool) → b ≡ false → attempts (fst (tripOr b (task (suc t) c (suc a) running) (measured m))) ≡ suc a
  go false refl = refl
update-charges (counted m) t c a complete ns e = go ((suc t + 5) < suc a) e
  where
  go : (b : Bool) → b ≡ false → attempts (fst (tripOr b (task (suc t) c (suc a) complete) (measured m))) ≡ suc a
  go false refl = refl
update-charges failed t c a running  ns e = go ((suc t + 5) < suc a) e
  where
  go : (b : Bool) → b ≡ false → attempts (fst (tripOr b (task (suc t) c (suc a) running) unconfirmed)) ≡ suc a
  go false refl = refl
update-charges failed t c a complete ns e = go ((suc t + 5) < suc a) e
  where
  go : (b : Bool) → b ≡ false → attempts (fst (tripOr b (task (suc t) c (suc a) complete) unconfirmed)) ≡ suc a
  go false refl = refl

-- Past totalItems + 5 the breaker writes EMERGENCY_STOP (exit 3).
trip-on : (t c a : Nat) (st : Status) (k : Continue) → ((t + 5) < suc a) ≡ true →
  tripOr ((t + 5) < suc a) (task t c (suc a) st) k ≡ (task t c (suc a) emergency-stop , tripped)
trip-on t c a st k e = go ((t + 5) < suc a) e
  where
  go : (b : Bool) → b ≡ true → tripOr b (task t c (suc a) st) k ≡ (task t c (suc a) emergency-stop , tripped)
  go true refl = refl

attempt-trips : (t c a : Nat) → ((t + 5) < suc a) ≡ true →
  step attempt (task t c a running) ≡ (task t c (suc a) emergency-stop , tripped)
attempt-trips t c a = trip-on t c a running charged

update-trips : (t c a m : Nat) → ((suc t + 5) < suc a) ≡ true →
  step (update (counted m)) (task (suc t) c a complete) ≡ (task (suc t) c (suc a) emergency-stop , tripped)
update-trips t c a m = trip-on (suc t) c a complete (measured m)

-- EMERGENCY_STOP is terminal for work: attempt and update are refused (exit 1).
stop-refuses-attempt : (t c a : Nat) →
  step attempt (task t c a emergency-stop) ≡ (task t c a emergency-stop , refused)
stop-refuses-attempt t c a = refl

stop-refuses-update : (r : Reading) (t c a : Nat) →
  step (update r) (task t c a emergency-stop) ≡ (task t c a emergency-stop , refused)
stop-refuses-update (counted m) zero    c a = refl
stop-refuses-update (counted m) (suc t) c a = refl
stop-refuses-update failed      zero    c a = refl
stop-refuses-update failed      (suc t) c a = refl

-- Commands that are not a deliberate reset (init, a counted init-from).
data Work : Command → Set where
  w-attempt : Work attempt
  w-update  : (r : Reading) → Work (update r)
  w-verify  : (r : Reading) → Work (verify r)
  w-show    : Work show

data AllWork : List Command → Set where
  []  : AllWork []
  _∷_ : {c : Command} {cs : List Command} → Work c → AllWork cs → AllWork (c ∷ cs)

run : List Command → TaskState → TaskState
run []         s = s
run (c ∷ cs)   s = run cs (after c s)

stopped-fixed : {c : Command} → Work c → (t d a : Nat) →
  after c (task t d a emergency-stop) ≡ task t d a emergency-stop
stopped-fixed w-attempt             t d a = refl
stopped-fixed (w-update (counted m)) zero    d a = refl
stopped-fixed (w-update (counted m)) (suc t) d a = refl
stopped-fixed (w-update failed)     zero    d a = refl
stopped-fixed (w-update failed)     (suc t) d a = refl
stopped-fixed (w-verify (counted n)) t d a = refl
stopped-fixed (w-verify failed)     t d a = refl
stopped-fixed w-show                t d a = refl

stop-absorbs : (cs : List Command) → AllWork cs → (t d a : Nat) →
  run cs (task t d a emergency-stop) ≡ task t d a emergency-stop
stop-absorbs []       []       t d a = refl
stop-absorbs (c ∷ cs) (w ∷ ws) t d a =
  trans (cong (run cs) (stopped-fixed w t d a)) (stop-absorbs cs ws t d a)

------------------------------------------------------------------------
-- Read-only commands and resets

-- verify never writes; it exits unmeasured when no count can be taken.
verify-read-only : (r : Reading) (s : TaskState) → after (verify r) s ≡ s
verify-read-only (counted n) s = refl
verify-read-only failed      s = refl

verify-unmeasured : (s : TaskState) → step (verify failed) s ≡ (s , unmeasured)
verify-unmeasured s = refl

show-read-only : (s : TaskState) → step show s ≡ (s , ok)
show-read-only s = refl

init-resets : (n : Nat) (s : TaskState) → step (init (suc n)) s ≡ (task (suc n) 0 0 running , ok)
init-resets n s = refl

-- A zero baseline is refused and leaves the state untouched (PR #60): with
-- nothing to measure against, "0 remaining" would be vacuous.
init-zero-refused : (s : TaskState) → step (init zero) s ≡ (s , refused)
init-zero-refused s = refl

init-from-measures : (n : Nat) (s : TaskState) →
  step (init-from (counted (suc n))) s ≡ (task (suc n) 0 0 running , ok)
init-from-measures n s = refl

init-from-zero-refused : (s : TaskState) → step (init-from (counted zero)) s ≡ (s , refused)
init-from-zero-refused s = refl

init-from-failed-unchanged : (s : TaskState) → step (init-from failed) s ≡ (s , refused)
init-from-failed-unchanged s = refl

-- A baseline whose verifier does not resolve on the allowlist is refused and
-- leaves the state untouched (ADR 0004).
init-unbound-refused : (s : TaskState) → step init-unbound s ≡ (s , refused)
init-unbound-refused s = refl

------------------------------------------------------------------------
-- Invariants preserved by every command

-- The budget: a state that is not stopped has attempts <= totalItems + 5.
Within : TaskState → Set
Within s = (status s ≡ emergency-stop) ⊎ (attempts s ≤ totalItems s + 5)

within-charged : (t c a : Nat) (st : Status) (k : Continue) →
  ((s′ : TaskState) → totalItems (fst (k s′)) ≡ totalItems s′) →
  ((s′ : TaskState) → attempts (fst (k s′)) ≡ attempts s′) →
  (b : Bool) → ((t + 5) < suc a) ≡ b → Within (fst (tripOr b (task t c (suc a) st) k))
within-charged t c a st k tot att true  e = inl refl
within-charged t c a st k tot att false e =
  inr (subst2 (λ x y → x ≤ y + 5)
              (sym (att (task t c (suc a) st)))
              (sym (tot (task t c (suc a) st)))
              (<-false (t + 5) (suc a) e))
  where
  subst2 : {A B : Set} (P : A → B → Set) {x x′ : A} {y y′ : B} →
           x ≡ x′ → y ≡ y′ → P x y → P x′ y′
  subst2 P refl refl p = p

charged-tot : (s′ : TaskState) → totalItems (fst (charged s′)) ≡ totalItems s′
charged-tot s′ = refl
charged-att : (s′ : TaskState) → attempts (fst (charged s′)) ≡ attempts s′
charged-att s′ = refl
measured-tot : (m : Nat) (s′ : TaskState) → totalItems (fst (measured m s′)) ≡ totalItems s′
measured-tot m (task t c a st) = refl
measured-att : (m : Nat) (s′ : TaskState) → attempts (fst (measured m s′)) ≡ attempts s′
measured-att m (task t c a st) = refl
unconfirmed-tot : (s′ : TaskState) → totalItems (fst (unconfirmed s′)) ≡ totalItems s′
unconfirmed-tot (task t c a st) = refl
unconfirmed-att : (s′ : TaskState) → attempts (fst (unconfirmed s′)) ≡ attempts s′
unconfirmed-att (task t c a st) = refl

within-guarded : (t c a : Nat) (st : Status) (k : Continue) →
  ((s′ : TaskState) → totalItems (fst (k s′)) ≡ totalItems s′) →
  ((s′ : TaskState) → attempts (fst (k s′)) ≡ attempts s′) →
  Within (task t c a st) → Within (fst (guarded st (task t c a st) k))
within-guarded t c a emergency-stop k tot att w = w
within-guarded t c a running  k tot att w = within-charged t c a running  k tot att ((t + 5) < suc a) refl
within-guarded t c a complete k tot att w = within-charged t c a complete k tot att ((t + 5) < suc a) refl

within-preserved : (cmd : Command) (s : TaskState) → Within s → Within (after cmd s)
within-preserved (init zero)                   s w = w
within-preserved (init (suc n))                s w = inr z≤n
within-preserved (init-from (counted zero))    s w = w
within-preserved (init-from (counted (suc n))) s w = inr z≤n
within-preserved (init-from failed)      s w = w
within-preserved init-unbound            s w = w
within-preserved attempt (task t c a st) w =
  within-guarded t c a st charged charged-tot charged-att w
within-preserved (update (counted m)) (task zero c a st) w = w
within-preserved (update (counted m)) (task (suc t) c a st) w =
  within-guarded (suc t) c a st (measured m) (measured-tot m) (measured-att m) w
within-preserved (update failed) (task zero c a st) w = w
within-preserved (update failed) (task (suc t) c a st) w =
  within-guarded (suc t) c a st unconfirmed unconfirmed-tot unconfirmed-att w
within-preserved (verify (counted n)) s w = w
within-preserved (verify failed)      s w = w
within-preserved show   s w = w

-- completed never exceeds totalItems.
Bounded : TaskState → Set
Bounded s = completed s ≤ totalItems s

bounded-tripOr : (b : Bool) (t c a : Nat) (st : Status) (k : Continue) →
  Bounded (task t c (suc a) st) → Bounded (fst (k (task t c (suc a) st))) →
  Bounded (fst (tripOr b (task t c (suc a) st) k))
bounded-tripOr true  t c a st k p q = p
bounded-tripOr false t c a st k p q = q

bounded-preserved : (cmd : Command) (s : TaskState) → Bounded s → Bounded (after cmd s)
bounded-preserved (init zero)                   s p = p
bounded-preserved (init (suc n))                s p = z≤n
bounded-preserved (init-from (counted zero))    s p = p
bounded-preserved (init-from (counted (suc n))) s p = z≤n
bounded-preserved (init-from failed)      s p = p
bounded-preserved init-unbound            s p = p
bounded-preserved attempt (task t c a emergency-stop) p = p
bounded-preserved attempt (task t c a running)  p = bounded-tripOr ((t + 5) < suc a) t c a running  charged p p
bounded-preserved attempt (task t c a complete) p = bounded-tripOr ((t + 5) < suc a) t c a complete charged p p
bounded-preserved (update (counted m)) (task zero c a st) p = p
bounded-preserved (update failed)      (task zero c a st) p = p
bounded-preserved (update (counted m)) (task (suc t) c a emergency-stop) p = p
bounded-preserved (update (counted m)) (task (suc t) c a running)  p =
  bounded-tripOr ((suc t + 5) < suc a) (suc t) c a running  (measured m) p (monus-≤ (suc t) m)
bounded-preserved (update (counted m)) (task (suc t) c a complete) p =
  bounded-tripOr ((suc t + 5) < suc a) (suc t) c a complete (measured m) p (monus-≤ (suc t) m)
bounded-preserved (update failed) (task (suc t) c a emergency-stop) p = p
bounded-preserved (update failed) (task (suc t) c a running)  p = bounded-tripOr ((suc t + 5) < suc a) (suc t) c a running  unconfirmed p p
bounded-preserved (update failed) (task (suc t) c a complete) p = bounded-tripOr ((suc t + 5) < suc a) (suc t) c a complete unconfirmed p p
bounded-preserved (verify (counted n)) s p = p
bounded-preserved (verify failed)      s p = p
bounded-preserved show   s p = p

-- COMPLETE stands only over a baseline of at least one item. A 0-item baseline
-- is refused by init and init-from, and an update on a 0-item state is refused,
-- so no command writes COMPLETE over total 0 (PR #60, issue #61). The engine's
-- parseState refuses a state file that breaks this, as it does the other two.
Baselined : TaskState → Set
Baselined s = status s ≡ complete → 1 ≤ totalItems s

baselined-tripOr : (b : Bool) (t c a : Nat) (st : Status) (k : Continue) →
  Baselined (task t c (suc a) st) → Baselined (fst (k (task t c (suc a) st))) →
  Baselined (fst (tripOr b (task t c (suc a) st) k))
baselined-tripOr true  t c a st k p q ()
baselined-tripOr false t c a st k p q = q

-- Baselined depends only on total and status: any c and a will do.
positive : (t c a : Nat) (st : Status) → Baselined (task (suc t) c a st)
positive t c a st e = s≤s z≤n

complete-has-baseline : (cmd : Command) (s : TaskState) → Baselined s → Baselined (after cmd s)
complete-has-baseline (init zero)                   s p = p
complete-has-baseline (init (suc n))                s p ()
complete-has-baseline (init-from (counted zero))    s p = p
complete-has-baseline (init-from (counted (suc n))) s p ()
complete-has-baseline (init-from failed)            s p = p
complete-has-baseline init-unbound                    s p = p
complete-has-baseline attempt (task t c a emergency-stop) p = p
complete-has-baseline attempt (task t c a running)  p =
  baselined-tripOr ((t + 5) < suc a) t c a running  charged (λ ()) (λ ())
complete-has-baseline attempt (task t c a complete) p =
  baselined-tripOr ((t + 5) < suc a) t c a complete charged p p
complete-has-baseline (update (counted m)) (task zero c a st) p = p
complete-has-baseline (update failed)      (task zero c a st) p = p
complete-has-baseline (update (counted m)) (task (suc t) c a emergency-stop) p = p
complete-has-baseline (update (counted m)) (task (suc t) c a running)  p =
  baselined-tripOr ((suc t + 5) < suc a) (suc t) c a running  (measured m)
    (positive t c (suc a) _) (positive t c (suc a) _)
complete-has-baseline (update (counted m)) (task (suc t) c a complete) p =
  baselined-tripOr ((suc t + 5) < suc a) (suc t) c a complete (measured m)
    (positive t c (suc a) _) (positive t c (suc a) _)
complete-has-baseline (update failed) (task (suc t) c a emergency-stop) p = p
complete-has-baseline (update failed) (task (suc t) c a running)  p =
  baselined-tripOr ((suc t + 5) < suc a) (suc t) c a running  unconfirmed
    (positive t c (suc a) _) (positive t c (suc a) _)
complete-has-baseline (update failed) (task (suc t) c a complete) p =
  baselined-tripOr ((suc t + 5) < suc a) (suc t) c a complete unconfirmed
    (positive t c (suc a) _) (positive t c (suc a) _)
complete-has-baseline (verify (counted n)) s p = p
complete-has-baseline (verify failed)      s p = p
complete-has-baseline show                 s p = p

-- The model's start state, task 0 0 0 running, satisfies it, so every run does.
complete-has-baseline-run : (cs : List Command) (s : TaskState) → Baselined s → Baselined (run cs s)
complete-has-baseline-run []       s p = p
complete-has-baseline-run (c ∷ cs) s p = complete-has-baseline-run cs (after c s) (complete-has-baseline c s p)

start-baselined : Baselined (task 0 0 0 running)
start-baselined ()

------------------------------------------------------------------------
-- The update branches are Fibre's

agrees-update : (t c a m : Nat) (st : Status) → ¬ (st ≡ emergency-stop) →
  ((suc t + 5) < suc a) ≡ false → after (update (counted m)) (task (suc t) c a st) ≡ fibre-update (task (suc t) c a st) m
agrees-update t c a m emergency-stop ns e = absurd (ns refl)
agrees-update t c a m running  ns e = go ((suc t + 5) < suc a) e
  where
  go : (b : Bool) → b ≡ false → fst (tripOr b (task (suc t) c (suc a) running) (measured m)) ≡ fibre-update (task (suc t) c a running) m
  go false refl = refl
agrees-update t c a m complete ns e = go ((suc t + 5) < suc a) e
  where
  go : (b : Bool) → b ≡ false → fst (tripOr b (task (suc t) c (suc a) complete) (measured m)) ≡ fibre-update (task (suc t) c a complete) m
  go false refl = refl

agrees-refuse : (t c a : Nat) (st : Status) → ¬ (st ≡ emergency-stop) →
  ((suc t + 5) < suc a) ≡ false → after (update failed) (task (suc t) c a st) ≡ refuse (task (suc t) c a st)
agrees-refuse t c a emergency-stop ns e = absurd (ns refl)
agrees-refuse t c a running  ns e = go ((suc t + 5) < suc a) e
  where
  go : (b : Bool) → b ≡ false → fst (tripOr b (task (suc t) c (suc a) running) unconfirmed) ≡ refuse (task (suc t) c a running)
  go false refl = refl
agrees-refuse t c a complete ns e = go ((suc t + 5) < suc a) e
  where
  go : (b : Bool) → b ≡ false → fst (tripOr b (task (suc t) c (suc a) complete) unconfirmed) ≡ refuse (task (suc t) c a complete)
  go false refl = refl

------------------------------------------------------------------------
-- The Incident

-- Today's engine on the Incident record: measured 15272, RUNNING, nothing done.
incident : step (update (counted 15272)) (task 16 16 0 complete) ≡ (task 16 0 1 running , ok)
incident = refl

-- The original engine (root commit 4c91e71): `update <remaining>` took the
-- number from the caller, charged no attempt, and wrote COMPLETE when it was 0.
original-update : Nat → TaskState → TaskState
original-update zero    (task t c a st) = task t t a complete
original-update (suc r) (task t c a st) = task t (t - suc r) a st

-- A typed 0 was enough: the original engine wrote 16 / 16 / 0 / COMPLETE with
-- no measurement at all, which no command of the model above can do
-- (guarantee).
incident-original : original-update 0 (task 16 0 0 running) ≡ task 16 16 0 complete
incident-original = refl
