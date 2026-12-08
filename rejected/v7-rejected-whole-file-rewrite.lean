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
    change countBelow P m + (if propToBool (P m) then 1 else 0) ≤ countBelow P b
    by_cases hPm : P m
    · have ht : propToBool (P m) = true := (propToBool_true_iff _).2 hPm
      rw [ht]
      simp only [ite_true]
      omega
    · have hf : propToBool (P m) = false := (propToBool_false_iff _).2 hPm
      rw [hf]
      simp only [ite_false, Nat.add_zero]
      exact ih

theorem countBelow_le_self (P : Nat → Prop) (n : Nat) :
    countBelow P n ≤ n := by
  induction n with
  | zero => simp [countBelow]
  | succ n ih =>
    change countBelow P n + (if propToBool (P n) then 1 else 0) ≤ n + 1
    by_cases hPn : P n
    · have ht : propToBool (P n) = true := (propToBool_true_iff _).2 hPn
      rw [ht]
      simp only [ite_true]
      omega
    · have hf : propToBool (P n) = false := (propToBool_false_iff _).2 hPn
      rw [hf]
      simp only [ite_false, Nat.add_zero]
      omega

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
    simp only [countBelow, ite_false, Nat.add_zero]
    rfl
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
      simp only [ite_false, Nat.add_zero]
      omega

/-- Helper lemma: for any predicate `Q` on `Nat`, `countBelow Q (k + 1) ≤ countBelow Q k + 1`. -/
theorem countBelow_succ_le (Q : Nat → Prop) (k : Nat) :
    countBelow Q (k + 1) ≤ countBelow Q k + 1 := by
  change countBelow Q k + (if propToBool (Q k) then 1 else 0) ≤ countBelow Q k + 1
  by_cases hQk : Q k
  · have ht : propToBool (Q k) = true := (propToBool_true_iff _).2 hQk
    rw [ht]
    simp only [ite_true]
    omega
  · have hf : propToBool (Q k) = false := (propToBool_false_iff _).2 hQk
    rw [hf]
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
    change countBelow (fun k => 1 ≤ k ∧ k ≤ 0 ∧ P k) 0 +
           (if propToBool (1 ≤ 0 ∧ 0 ≤ 0 ∧ P 0) then 1 else 0) ≤ (0 + 1) / 2
    have hf : propToBool (1 ≤ 0 ∧ 0 ≤ 0 ∧ P 0) = false := by
      apply (propToBool_false_iff _).2
      omega
    rw [hf]
    simp only [countBelow, ite_false, Nat.add_zero]
    omega
  | m + 1, hmn => by
    have ih := sumFree_count_le_half_ceil hsf m (by omega)
    change countBelow (fun k => 1 ≤ k ∧ k ≤ m + 1 ∧ P k) (m + 1) +
           (if propToBool (1 ≤ m + 1 ∧ m + 1 ≤ m + 1 ∧ P (m + 1)) then 1 else 0) ≤
           (m + 1 + 1) / 2
    have hcong : countBelow (fun k => 1 ≤ k ∧ k ≤ m + 1 ∧ P k) (m + 1) =
        countBelow (fun k => 1 ≤ k ∧ k ≤ m ∧ P k) (m + 1) := by
      apply countBelow_congr
      intro k hk
      constructor
      · intro ⟨hk1, _, hPk⟩
        exact ⟨hk1, by omega, hPk⟩
      · intro ⟨hk1, hkm, hPk⟩
        exact ⟨hk1, by omega, hPk⟩
    rw [hcong]
    by_cases hodd : (m + 1) % 2 = 1
    · have hstep := countBelow_succ_le (fun k => 1 ≤ k ∧ k ≤ m ∧ P k) m
      by_cases hPm1 : P (m + 1)
      · have ht : propToBool (1 ≤ m + 1 ∧ m + 1 ≤ m + 1 ∧ P (m + 1)) = true :=
          (propToBool_true_iff _).2 ⟨by omega, Nat.le_refl _, hPm1⟩
        rw [ht]
        simp only [ite_true]
        omega
      · have hf : propToBool (1 ≤ m + 1 ∧ m + 1 ≤ m + 1 ∧ P (m + 1)) = false := by
          apply (propToBool_false_iff _).2
          intro ⟨_, _, hp⟩; exact hPm1 hp
        rw [hf]
        simp only [ite_false, Nat.add_zero]
        omega
    · by_cases hPm1 : P (m + 1)
      · have heven : (m + 1) % 2 = 0 := by omega
        let y := (m + 1) / 2
        have hy_mul : 2 * y = m + 1 := by omega
        have hy1 : 1 ≤ y := by omega
        have hy2n : 2 * y ≤ n := by omega
        have hnotPy : ¬ P y := by
          intro hPy
          exact sumFree_doubling_conflict hsf hy1 hy2n ⟨hPy, by rw [hy_mul]; exact hPm1⟩
        have hlt_m1 : y < m + 1 := by omega
        have htight : countBelow (fun k => 1 ≤ k ∧ k ≤ m ∧ P k) (m + 1) ≤ (m + 1) / 2 := by
          have hsplit : ∀ t : Nat, t ≤ m + 1 →
              countBelow (fun k => 1 ≤ k ∧ k ≤ m ∧ P k) t ≤
                countBelow (fun k => 1 ≤ k ∧ k % 2 = 1) t +
                (if y < t then 0 else 1) := by
            intro t ht
            induction t with
            | zero =>
              simp only [countBelow]
              by_cases hylt0 : y < 0
              · exfalso; omega
              · simp only [hylt0, ite_false, Nat.zero_add]
                omega
            | succ t iht =>
              change countBelow (fun k => 1 ≤ k ∧ k ≤ m ∧ P k) t +
                     (if propToBool (1 ≤ t ∧ t ≤ m ∧ P t) then 1 else 0) ≤
                     (countBelow (fun k => 1 ≤ k ∧ k % 2 = 1) t +
                      (if propToBool (1 ≤ t ∧ t % 2 = 1) then 1 else 0)) +
                     (if y < t + 1 then 0 else 1)
              have iht' : countBelow (fun k => 1 ≤ k ∧ k ≤ m ∧ P k) t ≤
                  countBelow (fun k => 1 ≤ k ∧ k % 2 = 1) t +
                  (if y < t then 0 else 1) := iht (by omega)
              by_cases hPt : 1 ≤ t ∧ t ≤ m ∧ P t
              · have htPt : propToBool (1 ≤ t ∧ t ≤ m ∧ P t) = true :=
                  (propToBool_true_iff _).2 hPt
                rw [htPt]
                simp only [ite_true]
                have hne_yt : y ≠ t := fun h => hnotPy (by subst h; exact hPt.2.2)
                by_cases hodd_t : t % 2 = 1
                · have ht_odd : propToBool (1 ≤ t ∧ t % 2 = 1) = true :=
                    (propToBool_true_iff _).2 ⟨hPt.1, hodd_t⟩
                  rw [ht_odd]
                  simp only [ite_true]
                  by_cases hylt : y < t
                  · have hylt1 : y < t + 1 := by omega
                    rw [if_pos hylt] at iht'
                    rw [if_pos hylt1]
                    omega
                  · have hylt1 : y < t + 1 := by omega
                    rw [if_neg hylt] at iht'
                    rw [if_pos hylt1]
                    omega
                · have hf_odd : propToBool (1 ≤ t ∧ t % 2 = 1) = false := by
                    apply (propToBool_false_iff _).2
                    intro ⟨_, ho⟩; exact hodd_t ho
                  rw [hf_odd]
                  simp only [ite_false, Nat.add_zero]
                  by_cases hylt : y < t
                  · have hylt1 : y < t + 1 := by omega
                    rw [if_pos hylt] at iht'
                    rw [if_pos hylt1]
                    omega
                  · have hylt1 : ¬ (y < t + 1) := by omega
                    rw [if_neg hylt] at iht'
                    rw [if_neg hylt1]
                    omega
              · have hfPt : propToBool (1 ≤ t ∧ t ≤ m ∧ P t) = false :=
                  (propToBool_false_iff _).2 hPt
                rw [hfPt]
                simp only [ite_false, Nat.add_zero]
                by_cases hodd_t : t % 2 = 1
                · have ht_odd : propToBool (1 ≤ t ∧ t % 2 = 1) = true := by
                    by_cases ht1 : 1 ≤ t
                    · exact (propToBool_true_iff _).2 ⟨ht1, hodd_t⟩
                    · exfalso; omega
                  rw [ht_odd]
                  simp only [ite_true]
                  by_cases hylt : y < t
                  · have hylt1 : y < t + 1 := by omega
                    rw [if_pos hylt] at iht'
                    rw [if_pos hylt1]
                    omega
                  · have hylt1 : y < t + 1 := by omega
                    rw [if_neg hylt] at iht'
                    rw [if_pos hylt1]
                    omega
                · have hf_odd : propToBool (1 ≤ t ∧ t % 2 = 1) = false := by
                    apply (propToBool_false_iff _).2
                    intro ⟨_, ho⟩; exact hodd_t ho
                  rw [hf_odd]
                  simp only [ite_false, Nat.add_zero]
                  by_cases hylt : y < t
                  · have hylt1 : y < t + 1 := by omega
                    rw [if_pos hylt] at iht'
                    rw [if_pos hylt1]
                    omega
                  · have hylt1 : ¬ (y < t + 1) := by omega
                    rw [if_neg hylt] at iht'
                    rw [if_neg hylt1]
                    omega
          have hs := hsplit (m + 1) (Nat.le_refl _)
          have hodd_eq := countBelow_odd_eq m
          rw [if_pos hlt_m1] at hs
          simp only [Nat.add_zero] at hs
          omega
        have ht1 : propToBool (1 ≤ m + 1 ∧ m + 1 ≤ m + 1 ∧ P (m + 1)) = true :=
          (propToBool_true_iff _).2 ⟨by omega, Nat.le_refl _, hPm1⟩
        rw [ht1]
        simp only [ite_true]
        omega
      · have hf1 : propToBool (1 ≤ m + 1 ∧ m + 1 ≤ m + 1 ∧ P (m + 1)) = false := by
          apply (propToBool_false_iff _).2
          intro ⟨_, _, hp⟩; exact hPm1 hp
        rw [hf1]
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
