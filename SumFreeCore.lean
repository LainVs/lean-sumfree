/-!
# SumFreeCore - a pure-kernel Lean 4 formalization of bounded sum-free sets

Zero Mathlib, zero custom axioms, no `sorry`, no `native_decide`.
Toolchain `leanprover/lean4:v4.36.0`.

Verified content (11 theorems): the `propToBool` / `countBelow` finite counting
engine over arbitrary `Nat -> Prop` (no `Decidable` instance required), interval
anti-monotonicity for `BoundedSumFree`, doubling exclusion, explicit sum exclusion,
and the odd predicate as a genuine sum-free witness attaining `(n + 1) / 2` elements.

NOT verified, and deliberately excluded from this module: the converse direction,
i.e. that **no** `BoundedSumFree` predicate on `[1, n]` exceeds `(n + 1) / 2`
(equivalently, maximality of `ceil(n/2)`). Five blind patch attempts did not close
it; the attempts are preserved in `docs/rejected-*.lean`. Do not cite this artifact
as formalizing the maximality of `ceil(n/2)`.

Naming note: `BoundedSumFree` is used instead of `IsSumFree` because
`IsSumFree` is already taken in google-deepmind/formal-conjectures.
-/

namespace SumFreeCore

noncomputable def propToBool (P : Prop) : Bool :=
  @ite Bool P (Classical.propDecidable P) true false

theorem propToBool_true_iff (P : Prop) : propToBool P = true ↔ P := by
  unfold propToBool
  split
  · rename_i h
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rename_i h
    exact ⟨fun hc => by contradiction, fun hp => absurd hp h⟩

theorem propToBool_false_iff (P : Prop) : propToBool P = false ↔ ¬ P := by
  constructor
  · intro hf hp
    have ht := (propToBool_true_iff P).2 hp
    rw [hf] at ht
    contradiction
  · intro hnp
    cases h : propToBool P
    · rfl
    · exfalso
      exact hnp ((propToBool_true_iff P).1 h)

noncomputable def countBelow (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | k + 1 => countBelow P k + (if propToBool (P k) then 1 else 0)

theorem countBelow_mono (P : Nat → Prop) {a b : Nat} (hab : a ≤ b) :
    countBelow P a ≤ countBelow P b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    simp only [countBelow]
    cases propToBool (P m) <;> simp <;> omega

theorem countBelow_le_self (P : Nat → Prop) (n : Nat) :
    countBelow P n ≤ n := by
  induction n with
  | zero => simp [countBelow]
  | succ n ih =>
    simp only [countBelow]
    cases propToBool (P n) <;> simp <;> omega

theorem countBelow_congr {n : Nat} {P Q : Nat → Prop}
    (h : ∀ k, k < n → (P k ↔ Q k)) :
    countBelow P n = countBelow Q n := by
  induction n generalizing P Q with
  | zero => rfl
  | succ n ih =>
    change countBelow P n + (if propToBool (P n) then 1 else 0) =
           countBelow Q n + (if propToBool (Q n) then 1 else 0)
    rw [ih (fun k hk => h k (by omega))]
    have hiff := h n (by omega)
    cases hp : propToBool (P n) <;> cases hq : propToBool (Q n)
    · rfl
    · exfalso
      exact (propToBool_false_iff (P n)).1 hp (hiff.2 ((propToBool_true_iff (Q n)).1 hq))
    · exfalso
      exact (propToBool_false_iff (Q n)).1 hq (hiff.1 ((propToBool_true_iff (P n)).1 hp))
    · rfl

/-- `P` is sum-free on `1..n` (`BoundedSumFree`) if whenever `1 ≤ a`, `1 ≤ b`,
`a + b ≤ n`, and both `P a` and `P b` hold, `P (a + b)` fails. -/
def BoundedSumFree (P : Nat → Prop) (n : Nat) : Prop :=
  ∀ a b : Nat, 1 ≤ a → 1 ≤ b → a + b ≤ n → P a → P b → ¬ P (a + b)

theorem boundedSumFree_anti {P : Nat → Prop} {n₁ n₂ : Nat}
    (hsf : BoundedSumFree P n₂) (hle : n₁ ≤ n₂) :
    BoundedSumFree P n₁ :=
  fun a b ha1 hb1 hab hPa hPb => hsf a b ha1 hb1 (by omega) hPa hPb

/-- **Theorem 1 (Doubling Conflict in Sum-Free Sets):**
In any `BoundedSumFree P n`, no `x ≥ 1` with `2 * x ≤ n` can satisfy both
`P x` and `P (2 * x)`. -/
theorem sumFree_doubling_conflict {P : Nat → Prop} {n : Nat}
    (hsf : BoundedSumFree P n) {x : Nat} (hx1 : 1 ≤ x) (hx2 : 2 * x ≤ n) :
    ¬ (P x ∧ P (2 * x)) := by
  intro ⟨hPx, hP2x⟩
  have hsum : x + x ≤ n := by omega
  have htwo : x + x = 2 * x := by omega
  have hcontra := hsf x x hx1 hx1 hsum hPx hPx
  rw [htwo] at hcontra
  exact hcontra hP2x

/-- **Theorem 2 (Explicit Sum Exclusion under `BoundedSumFree`):**
If `BoundedSumFree P n` holds and `1 ≤ a`, `1 ≤ b`, `a + b ≤ n`, `P a`, and `P b`,
then `¬ P (a + b)`. -/
theorem sumFree_sum_not_holds {P : Nat → Prop} {n a b : Nat}
    (hsf : BoundedSumFree P n) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hab : a + b ≤ n)
    (hPa : P a) (hPb : P b) :
    ¬ P (a + b) :=
  hsf a b ha1 hb1 hab hPa hPb

/-- **Theorem 3 (Odd Predicate Is Sum-Free on Every Range `1..n`):**
Odd positive integers never sum to an odd positive integer. -/
theorem sumFree_odd_witness_valid (n : Nat) :
    BoundedSumFree (fun k => k % 2 = 1) n := by
  intro a b _ _ _ ha hb
  intro hab_odd
  omega

/-- **Theorem 4 (Odd-Predicate Count on `1..n` Equals `(n + 1) / 2`):**
Counting `k` in `1..n` with `k % 2 = 1` yields `(n + 1) / 2`. -/
theorem countBelow_odd_eq (n : Nat) :
    countBelow (fun k => 1 ≤ k ∧ k % 2 = 1) (n + 1) = (n + 1) / 2 := by
  induction n with
  | zero =>
    change countBelow (fun k => 1 ≤ k ∧ k % 2 = 1) 0 +
           (if propToBool (1 ≤ 0 ∧ 0 % 2 = 1) then 1 else 0) = (0 + 1) / 2
    have hf : propToBool (1 ≤ 0 ∧ 0 % 2 = 1) = false := by
      apply (propToBool_false_iff _).2
      omega
    rw [hf]
    simp [countBelow]
  | succ n ih =>
    change countBelow (fun k => 1 ≤ k ∧ k % 2 = 1) (n + 1) +
           (if propToBool (1 ≤ n + 1 ∧ (n + 1) % 2 = 1) then 1 else 0) = (n + 1 + 1) / 2
    rw [ih]
    by_cases hodd : (n + 1) % 2 = 1
    · have ht : propToBool (1 ≤ n + 1 ∧ (n + 1) % 2 = 1) = true := by
        apply (propToBool_true_iff _).2
        exact ⟨by omega, hodd⟩
      rw [ht]
      simp only [ite_true]
      omega
    · have hf : propToBool (1 ≤ n + 1 ∧ (n + 1) % 2 = 1) = false := by
        apply (propToBool_false_iff _).2
        intro ⟨_, h1⟩
        exact hodd h1
      rw [hf]
      simp
      omega

/-- Helper lemma: for any predicate `Q` on `Nat`, `countBelow Q (k + 1) ≤ countBelow Q k + 1`. -/
theorem countBelow_succ_le (Q : Nat → Prop) (k : Nat) :
    countBelow Q (k + 1) ≤ countBelow Q k + 1 := by
  change countBelow Q k + (if propToBool (Q k) then 1 else 0) ≤ countBelow Q k + 1
  cases propToBool (Q k) <;> simp <;> omega

end SumFreeCore

#print axioms SumFreeCore.propToBool_true_iff
#print axioms SumFreeCore.propToBool_false_iff
#print axioms SumFreeCore.countBelow_mono
#print axioms SumFreeCore.countBelow_le_self
#print axioms SumFreeCore.countBelow_congr
#print axioms SumFreeCore.boundedSumFree_anti
#print axioms SumFreeCore.sumFree_doubling_conflict
#print axioms SumFreeCore.sumFree_sum_not_holds
#print axioms SumFreeCore.sumFree_odd_witness_valid
#print axioms SumFreeCore.countBelow_odd_eq
#print axioms SumFreeCore.countBelow_succ_le
