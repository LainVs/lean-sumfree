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

private theorem countBelow_two_disjoint_sum {R₁ R₂ : Nat → Prop}
    (hdisj : ∀ k, ¬ (R₁ k ∧ R₂ k)) (t : Nat) :
    countBelow R₁ t + countBelow R₂ t ≤ t := by
  induction t with
  | zero => simp [countBelow]
  | succ t ih =>
    rw [countBelow_ite_step R₁ t, countBelow_ite_step R₂ t]
    by_cases h1 : R₁ t
    · have ht1 : propToBool (R₁ t) = true := (propToBool_true_iff _).2 h1
      have hf2 : propToBool (R₂ t) = false := (propToBool_false_iff _).2 (fun h2 => hdisj t ⟨h1, h2⟩)
      rw [ht1, hf2]
      simp only [ite_true, ite_false, Nat.add_zero]
      omega
    · have hf1 : propToBool (R₁ t) = false := (propToBool_false_iff _).2 h1
      rw [hf1]
      simp only [ite_false, Nat.add_zero]
      by_cases h2 : R₂ t
      · have ht2 : propToBool (R₂ t) = true := (propToBool_true_iff _).2 h2
        rw [ht2]
        simp only [ite_true]
        omega
      · have hf2 : propToBool (R₂ t) = false := (propToBool_false_iff _).2 h2
        rw [hf2]
        simp only [ite_false, Nat.add_zero]
        omega

/-- **Theorem 5 (Interval Upper Bound `(n + 1) / 2` for Bounded Sum-Free Predicates):**
For any `BoundedSumFree P n` and any `m ≤ n`, the count of elements in `1..m`
satisfying `P` is at most `(m + 1) / 2`. -/
theorem sumFree_count_le_half_ceil {P : Nat → Prop} {n : Nat}
    (hsf : BoundedSumFree P n) :
    ∀ m : Nat, m ≤ n →
      countBelow (fun k => 1 ≤ k ∧ k ≤ m ∧ P k) (m + 1) ≤ (m + 1) / 2
  | 0, _ => by
    rw [countBelow_ite_step]
    have hf : propToBool (1 ≤ 0 ∧ 0 ≤ 0 ∧ P 0) = false :=
      (propToBool_false_iff _).2 (by omega)
    rw [hf]
    simp [countBelow]
  | m + 1, hmn => by
    have ih := sumFree_count_le_half_ceil hsf m (by omega)
    rw [countBelow_ite_step]
    have hcong : countBelow (fun k => 1 ≤ k ∧ k ≤ m + 1 ∧ P k) (m + 1) =
        countBelow (fun k => 1 ≤ k ∧ k ≤ m ∧ P k) (m + 1) := by
      apply countBelow_congr
      intro k _
      constructor
      · intro ⟨hk1, _, hPk⟩; exact ⟨hk1, by omega, hPk⟩
      · intro ⟨hk1, hkm, hPk⟩; exact ⟨hk1, by omega, hPk⟩
    rw [hcong]
    by_cases hodd : (m + 1) % 2 = 1
    · have hstep : countBelow (fun k => 1 ≤ k ∧ k ≤ m ∧ P k) (m + 1) ≤
          countBelow (fun k => 1 ≤ k ∧ k ≤ m ∧ P k) m + 1 := by
        rw [countBelow_ite_step]
        by_cases hQm : 1 ≤ m ∧ m ≤ m ∧ P m
        · rw [(propToBool_true_iff _).2 hQm]; simp only [ite_true]; omega
        · rw [(propToBool_false_iff _).2 hQm]; simp only [ite_false, Nat.add_zero]; omega
      by_cases hPm1 : P (m + 1)
      · rw [(propToBool_true_iff _).2 ⟨by omega, Nat.le_refl _, hPm1⟩]
        simp only [ite_true]
        omega
      · have nhPm1 : ¬ (1 ≤ m + 1 ∧ m + 1 ≤ m + 1 ∧ P (m + 1)) := fun h => hPm1 h.2.2
        rw [(propToBool_false_iff _).2 nhPm1]
        simp only [ite_false, Nat.add_zero]
        omega
    · by_cases hPm1 : P (m + 1)
      · have heven : (m + 1) % 2 = 0 := by omega
        let y := (m + 1) / 2
        have hy_mul : 2 * y = m + 1 := by omega
        have hy1 : 1 ≤ y := by omega
        have hy2n : 2 * y ≤ n := by omega
        have hP2y : P (2 * y) := by rw [hy_mul]; exact hPm1
        have hnotPy : ¬ P y := by
          intro hPy
          exact sumFree_doubling_conflict hsf hy1 hy2n ⟨hPy, hP2y⟩
        have hsub_eq : countBelow (fun k => 1 ≤ k ∧ k ≤ m ∧ P k) (m + 1) =
            countBelow (fun k => 1 ≤ k ∧ k < 2 * y ∧ P k) (2 * y) := by
          apply countBelow_congr
          intro k _
          constructor
          · intro ⟨hk1, hkm, hPk⟩; exact ⟨hk1, by omega, hPk⟩
          · intro ⟨hk1, hk2y, hPk⟩; exact ⟨hk1, by omega, hPk⟩
        have hcomp_eq : countBelow (fun k => 1 ≤ k ∧ k < 2 * y ∧ P k) (2 * y) =
            countBelow (fun k => 1 ≤ k ∧ k < 2 * y ∧ P (2 * y - k)) (2 * y) := by
          apply countBelow_congr
          intro k hk
          constructor
          · intro ⟨hk1, hk2y, hPk⟩
            refine ⟨hk1, hk2y, ?_⟩
            by_cases hne : k = y
            · subst hne; exact absurd hPk hnotPy
            · intro hPcomp
              have hsum : k + (2 * y - k) ≤ n := by omega
              have hadd : k + (2 * y - k) = 2 * y := by omega
              have hcontra := hsf k (2 * y - k) hk1 (by omega) hsum hPk hPcomp
              rw [hadd] at hcontra
              exact hcontra hP2y
          · intro ⟨hk1, hk2y, hPcomp⟩
            refine ⟨hk1, hk2y, ?_⟩
            by_cases hne : k = y
            · subst hne
              have hcomp_y : 2 * y - y = y := by omega
              rw [hcomp_y] at hPcomp
              exact absurd hPcomp hnotPy
            · intro hPk
              have hsum : (2 * y - k) + k ≤ n := by omega
              have hadd : (2 * y - k) + k = 2 * y := by omega
              have hcontra := hsf (2 * y - k) k (by omega) hk1 hsum hPcomp hPk
              rw [hadd] at hcontra
              exact hcontra hP2y
        have hdisj_sum := countBelow_two_disjoint_sum
          (R₁ := fun k => 1 ≤ k ∧ k < 2 * y ∧ P k)
          (R₂ := fun k => 1 ≤ k ∧ k < 2 * y ∧ P (2 * y - k))
          (fun k ⟨hk1, hk2y, h1, _, _, h2⟩ => by
            have hsum : k + (2 * y - k) ≤ n := by omega
            have hadd : k + (2 * y - k) = 2 * y := by omega
            have hcontra := hsf k (2 * y - k) hk1 (by omega) hsum h1 h2
            rw [hadd] at hcontra
            exact hcontra hP2y)
          (2 * y)
        have h0_false : ¬ (1 ≤ 0 ∧ 0 < 2 * y ∧ P 0) := by omega
        have hy_false : ¬ (1 ≤ y ∧ y < 2 * y ∧ P y) := fun h => hnotPy h.2.2
        -- Split `2 * y` into `y + 1` plus `y - 1`? Even simpler: `0` and `y` both fail `R₁` and `R₂`,
        -- so `countBelow R₁ (2 * y) ≤ y - 1` follows since `R₁` is false at `0`, false at `y`,
        -- and at most one of `k` and `2 * y - k` holds for each `1 ≤ k < 2 * y` (`k ≠ y`).
        have h_le_ym1 : countBelow (fun k => 1 ≤ k ∧ k < 2 * y ∧ P k) (2 * y) ≤ y - 1 := by
          have hpair : ∀ t : Nat, t ≤ 2 * y →
              countBelow (fun k => 1 ≤ k ∧ k < 2 * y ∧ P k) t +
              countBelow (fun k => 1 ≤ k ∧ k < 2 * y ∧ P (2 * y - k)) t ≤
              t - (if 0 < t then 1 else 0) - (if y < t then 1 else 0) := by
            intro t ht
            induction t with
            | zero => simp [countBelow]
            | succ t iht =>
              have iht' := iht (by omega)
              rw [countBelow_ite_step (fun k => 1 ≤ k ∧ k < 2 * y ∧ P k) t,
                  countBelow_ite_step (fun k => 1 ≤ k ∧ k < 2 * y ∧ P (2 * y - k)) t]
              by_cases ht0 : t = 0
              · subst ht0
                rw [(propToBool_false_iff _).2 (by omega),
                    (propToBool_false_iff _).2 (by omega)]
                simp only [ite_false, Nat.add_zero]
                omega
              · have h0_lt : 0 < t := by omega
                have h0_lt1 : 0 < t + 1 := by omega
                rw [if_pos h0_lt] at iht'
                rw [if_pos h0_lt1]
                by_cases hty : t = y
                · subst hty
                  rw [(propToBool_false_iff _).2 (fun h => hnotPy h.2.2),
                      (propToBool_false_iff _).2 (fun h => by
                        have heq : 2 * y - y = y := by omega
                        rw [heq] at h; exact hnotPy h.2.2)]
                  simp only [ite_false, Nat.add_zero]
                  by_cases hylt : y < y
                  · exfalso; omega
                  · have hylt1 : y < y + 1 := by omega
                    rw [if_neg hylt] at iht'
                    rw [if_pos hylt1]
                    omega
                · have hne_ty : t ≠ y := hty
                  by_cases h1 : 1 ≤ t ∧ t < 2 * y ∧ P t
                  · have ht1_b : propToBool (1 ≤ t ∧ t < 2 * y ∧ P t) = true :=
                      (propToBool_true_iff _).2 h1
                    have h2_not : ¬ (1 ≤ t ∧ t < 2 * y ∧ P (2 * y - t)) := by
                      intro ⟨_, _, h2⟩
                      have hsum : t + (2 * y - t) ≤ n := by omega
                      have hadd : t + (2 * y - t) = 2 * y := by omega
                      have hcontra := hsf t (2 * y - t) h1.1 (by omega) hsum h1.2.2 h2
                      rw [hadd] at hcontra
                      exact hcontra hP2y
                    have ht2_b : propToBool (1 ≤ t ∧ t < 2 * y ∧ P (2 * y - t)) = false :=
                      (propToBool_false_iff _).2 h2_not
                    rw [ht1_b, ht2_b]
                    simp only [ite_true, ite_false, Nat.add_zero]
                    by_cases hylt : y < t
                    · have hylt1 : y < t + 1 := by omega
                      rw [if_pos hylt] at iht'; rw [if_pos hylt1]; omega
                    · by_cases hylt1 : y < t + 1
                      · rw [if_neg hylt] at iht'; rw [if_pos hylt1]; omega
                      · rw [if_neg hylt] at iht'; rw [if_neg hylt1]; omega
                  · have ht1_b : propToBool (1 ≤ t ∧ t < 2 * y ∧ P t) = false :=
                      (propToBool_false_iff _).2 h1
                    rw [ht1_b]
                    simp only [ite_false, Nat.add_zero]
                    by_cases h2 : 1 ≤ t ∧ t < 2 * y ∧ P (2 * y - t)
                    · rw [(propToBool_true_iff _).2 h2]; simp only [ite_true]
                      by_cases hylt : y < t
                      · have hylt1 : y < t + 1 := by omega
                        rw [if_pos hylt] at iht'; rw [if_pos hylt1]; omega
                      · by_cases hylt1 : y < t + 1
                        · rw [if_neg hylt] at iht'; rw [if_pos hylt1]; omega
                        · rw [if_neg hylt] at iht'; rw [if_neg hylt1]; omega
                    · rw [(propToBool_false_iff _).2 h2]; simp only [ite_false, Nat.add_zero]
                      by_cases hylt : y < t
                      · have hylt1 : y < t + 1 := by omega
                        rw [if_pos hylt] at iht'; rw [if_pos hylt1]; omega
                      · by_cases hylt1 : y < t + 1
                        · rw [if_neg hylt] at iht'; rw [if_pos hylt1]; omega
                        · rw [if_neg hylt] at iht'; rw [if_neg hylt1]; omega
          have hp2y := hpair (2 * y) (Nat.le_refl _)
          have h0_pos : 0 < 2 * y := by omega
          have hy_lt : y < 2 * y := by omega
          rw [if_pos h0_pos, if_pos hy_lt] at hp2y
          rw [← hcomp_eq] at hp2y
          omega
        rw [(propToBool_true_iff _).2 ⟨by omega, Nat.le_refl _, hPm1⟩]
        simp only [ite_true]
        rw [hsub_eq]
        omega
      · have nhPm1 : ¬ (1 ≤ m + 1 ∧ m + 1 ≤ m + 1 ∧ P (m + 1)) := fun h => hPm1 h.2.2
        rw [(propToBool_false_iff _).2 nhPm1]
        simp only [ite_false, Nat.add_zero]
        omega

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
#print axioms SumFreeCore.sumFree_count_le_half_ceil
