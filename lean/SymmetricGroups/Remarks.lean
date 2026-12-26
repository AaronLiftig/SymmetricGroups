import SymmetricGroups.Rows

/-!
# Remarks on peak rows

The sum of a row, the count behind the differences between consecutive rows, and the failure of log-concavity
for the empty set and for `{2}`.
-/

namespace SymmetricGroups

open Polynomial Finset

/-! ### Differences between consecutive rows -/

/-- A last letter equal to the largest one adds no peak. -/
theorem peakSet_ins_last_last {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    peakSet (ins (Fin.last m) (Fin.last m) σ) = peakSet σ := by
  ext i
  rcases lt_trichotomy i m with h | h | h
  · exact mem_peakSet_ins_last _ σ h
  · constructor
    · intro hw
      have h1 := (mem_peakSet.1 hw).2.2.2
      have h2 := letter_le (ins (Fin.last m) (Fin.last m) σ) i
      rw [h, letter_ins_last_last, Fin.val_last] at h1
      rw [h] at h2
      omega
    · intro hσ
      have := (mem_peakSet.1 hσ).1
      omega
  · constructor <;> intro hw <;> have := (mem_peakSet.1 hw).1 <;> omega

/-- Differences between consecutive rows, with `m + 1` for the `n` of `docs/DETAILS.md`, so `n ≥ 1`, and
for every set `S`: `K_n(S) - K_(n-1)(S)` counts, by length, the permutations of `n` letters with
peak set `S` whose last letter is not `n`. Written as a sum, to avoid subtraction. -/
theorem peakRow_succ_eq_add (m : ℕ) (S : Finset ℕ) :
    peakRow (m + 1) S = peakRow m S +
      ∑ w : Equiv.Perm (Fin (m + 1)),
        if peakSet w = S ∧ w (Fin.last m) ≠ Fin.last m then X ^ permLength w else 0 := by
  have h1 : peakRow m S = ∑ w : Equiv.Perm (Fin (m + 1)),
      if peakSet w = S ∧ w (Fin.last m) = Fin.last m then X ^ permLength w else 0 := by
    rw [sum_ins_value (Fin.last m), sum_eq_single (Fin.last m)]
    · refine sum_congr rfl fun σ _ => ?_
      simp only [ins_self, and_true, peakSet_ins_last_last, permLength_ins_last, Fin.val_last,
        Nat.sub_self, zero_add]
    · intro a _ ha
      exact sum_eq_zero fun σ _ => by simp [ha]
    · simp
  rw [h1, ← sum_add_distrib, peakRow]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : peakSet w = S <;> by_cases h' : w (Fin.last m) = Fin.last m <;> simp [h, h']

/-! ### Rows that are not log-concave -/

/-- From the factor `1 + q^4` on, nothing changes below degree 4. -/
theorem prod_one_add_pow_eq {n : ℕ} (hn : 4 ≤ n) :
    ∃ r : ℕ[X], ∏ k ∈ Ico 1 n, (1 + X ^ k) = 1 + X + X ^ 2 + 2 * X ^ 3 + X ^ 4 * r := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨1 + X + X ^ 2, ?_⟩
    rw [prod_Ico_succ_top (by norm_num), prod_Ico_succ_top (by norm_num),
      prod_Ico_succ_top le_rfl, Ico_self, prod_empty]
    ring
  | succ n hn ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    refine ⟨r + X ^ j * (1 + X + X ^ 2 + 2 * X ^ 3 + X ^ 4 * r), ?_⟩
    rw [prod_Ico_succ_top (by omega), hr, pow_add]
    ring

theorem qInt_eq_low {m : ℕ} (hm : 4 ≤ m) :
    ∃ r : ℕ[X], qInt m = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 * r := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨∑ i ∈ range j, X ^ i, ?_⟩
  rw [qInt, sum_range_add, mul_sum]
  simp [sum_range_succ, pow_add]

/-- The row of the empty set begins `1, 1, 1, 2` for every `n ≥ 4`. -/
theorem coeff_peakRow_empty_low {n : ℕ} (hn : 4 ≤ n) :
    (peakRow n ∅).coeff 0 = 1 ∧ (peakRow n ∅).coeff 1 = 1 ∧
      (peakRow n ∅).coeff 2 = 1 ∧ (peakRow n ∅).coeff 3 = 2 := by
  obtain ⟨r, hr⟩ := prod_one_add_pow_eq hn
  rw [prop_4_empty (by omega), hr]
  simp only [two_mul, coeff_add, coeff_one, coeff_X, coeff_X_pow, coeff_X_pow_mul']
  norm_num

/-- The row of the empty set is not log-concave for any `n ≥ 4`. -/
theorem not_logConcave_peakRow_empty {n : ℕ} (hn : 4 ≤ n) : ¬ LogConcave (peakRow n ∅) := by
  intro h
  obtain ⟨-, h1, h2, h3⟩ := coeff_peakRow_empty_low hn
  have := h 1
  simp only [Nat.reduceAdd] at this
  rw [h1, h2, h3] at this
  norm_num at this

/-- The row of `{2}` has no constant term and then begins `1, 2, 3, 5` for every `n ≥ 6`. -/
theorem coeff_peakRow_two_low {n : ℕ} (hn : 6 ≤ n) :
    (peakRow n {2}).coeff 0 = 0 ∧ (peakRow n {2}).coeff 1 = 1 ∧ (peakRow n {2}).coeff 2 = 2 ∧
      (peakRow n {2}).coeff 3 = 3 ∧ (peakRow n {2}).coeff 4 = 5 := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
  obtain ⟨a, ha⟩ := qInt_eq_low (m := j + 1) (by omega)
  obtain ⟨b, hb⟩ := prod_one_add_pow_eq (n := j + 2) (by omega)
  obtain ⟨c, hc⟩ : ∃ c : ℕ[X], peakRow (j + 3) {2} =
      X ^ 1 + 2 * X ^ 2 + 3 * X ^ 3 + 5 * X ^ 4 + X ^ 5 * c := by
    refine ⟨4 + 3 * X + 2 * X ^ 2 + a * (1 + X + X ^ 2 + 2 * X ^ 3) +
      b * (1 + X + X ^ 2 + X ^ 3) + X ^ 4 * a * b, ?_⟩
    rw [prop_4_two, ha, hb]
    ring
  rw [hc]
  simp only [coeff_add, coeff_ofNat_mul, coeff_X_pow, coeff_X_pow_mul']
  norm_num

/-- The row of `{2}` is not log-concave for any `n ≥ 6`. -/
theorem not_logConcave_peakRow_two {n : ℕ} (hn : 6 ≤ n) : ¬ LogConcave (peakRow n {2}) := by
  intro h
  obtain ⟨-, -, h2, h3, h4⟩ := coeff_peakRow_two_low hn
  have := h 2
  simp only [Nat.reduceAdd] at this
  rw [h2, h3, h4] at this
  norm_num at this

/-! ### The ranges are exact -/

/-- At `n = 3` the row of the empty set, `1, 1, 1, 1`, is log-concave. -/
theorem logConcave_peakRow_empty_three : LogConcave (peakRow 3 ∅) := by
  have h : peakRow 3 ∅ = 1 + X + X ^ 2 + X ^ 3 := by
    rw [prop_4_empty (by norm_num), prod_Ico_succ_top (by norm_num),
      prod_Ico_succ_top le_rfl, Ico_self, prod_empty]
    ring
  intro i
  rw [h]
  simp only [coeff_add, coeff_one, coeff_X, coeff_X_pow]
  rcases i with _ | _ | _ | _ | i <;> simp

/-- At `n = 5` the row of `{2}`, `0, 1, 2, 3, 4, 4, 4, 3, 2, 1`, is log-concave. -/
theorem logConcave_peakRow_two_five : LogConcave (peakRow 5 {2}) := by
  have h : peakRow 5 {2} = X ^ 1 + 2 * X ^ 2 + 3 * X ^ 3 + 4 * X ^ 4 + 4 * X ^ 5 +
      4 * X ^ 6 + 3 * X ^ 7 + 2 * X ^ 8 + X ^ 9 := by
    rw [prop_4_two 2, qInt, prod_Ico_succ_top (by norm_num), prod_Ico_succ_top (by norm_num),
      prod_Ico_succ_top le_rfl, Ico_self, prod_empty]
    simp only [sum_range_succ, sum_range_zero]
    ring
  intro i
  rw [h]
  simp only [coeff_add, coeff_ofNat_mul, coeff_X_pow]
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp

/-! ### Adding up a row -/

/-- Adding up a peak row gives the number of permutations with that peak set. -/
theorem eval_peakRow (n : ℕ) (S : Finset ℕ) :
    (peakRow n S).eval 1 = #{w : Equiv.Perm (Fin n) | peakSet w = S} := by
  rw [peakRow, eval_finsetSum, card_filter]
  exact sum_congr rfl fun w _ => by split_ifs <;> simp

end SymmetricGroups
