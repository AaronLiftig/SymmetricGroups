import SymmetricGroups.Rows

/-!
# Length is the fewest swaps of neighboring entries needed to sort

From the introduction of `docs/DETAILS.md`. Swapping the entries at positions `i` and `i + 1`
of `w` gives `w * neighborSwap i`.
-/

namespace SymmetricGroups

open Finset

variable {n : ℕ}

/-- The swap of the neighboring positions `i` and `i + 1`. -/
def neighborSwap (i : Fin n) : Equiv.Perm (Fin (n + 1)) := Equiv.swap i.castSucc i.succ

theorem neighborSwap_mul_self (i : Fin n) : neighborSwap i * neighborSwap i = 1 :=
  Equiv.swap_mul_self _ _

/-- A swap of neighbors changes the order of no other pair of positions. -/
theorem neighborSwap_lt_iff (i : Fin n) {a b : Fin (n + 1)}
    (h : ¬ (a = i.castSucc ∧ b = i.succ)) (h' : ¬ (a = i.succ ∧ b = i.castSucc)) :
    neighborSwap i a < neighborSwap i b ↔ a < b := by
  simp only [neighborSwap, Equiv.swap_apply_def]
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h h'
  split_ifs with h1 h2 h3 h4 h5 h6 <;>
    simp only [Fin.ext_iff, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega

/-- Swapping two neighbors that are in order adds exactly one inversion. -/
theorem permLength_mul_neighborSwap {w : Equiv.Perm (Fin (n + 1))} {i : Fin n}
    (h : w i.castSucc < w i.succ) : permLength (w * neighborSwap i) = permLength w + 1 := by
  have hi : i.castSucc < i.succ := Fin.castSucc_lt_succ
  have hself : ∀ a, neighborSwap i (neighborSwap i a) = a := fun a => by
    simp [neighborSwap]
  have h1 : permLength (w * neighborSwap i) = #{p : Fin (n + 1) × Fin (n + 1) |
      neighborSwap i p.1 < neighborSwap i p.2 ∧ w p.2 < w p.1} := by
    refine card_bij' (fun p _ => (neighborSwap i p.1, neighborSwap i p.2))
      (fun p _ => (neighborSwap i p.1, neighborSwap i p.2)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      have := (mem_filter.1 hp).2
      exact mem_filter.2 ⟨mem_univ _, by simpa [hself] using this⟩
    · rintro ⟨a, b⟩ hp
      have := (mem_filter.1 hp).2
      exact mem_filter.2 ⟨mem_univ _, by simpa [hself] using this⟩
    · rintro ⟨a, b⟩ -; simp [hself]
    · rintro ⟨a, b⟩ -; simp [hself]
  have h2 : univ.filter (fun p : Fin (n + 1) × Fin (n + 1) =>
      neighborSwap i p.1 < neighborSwap i p.2 ∧ w p.2 < w p.1) =
      insert (i.succ, i.castSucc) (univ.filter fun p => p.1 < p.2 ∧ w p.2 < w p.1) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_univ, true_and, mem_insert, Prod.mk.injEq]
    by_cases hx : a = i.castSucc ∧ b = i.succ
    · obtain ⟨rfl, rfl⟩ := hx
      simp [h.not_gt, hi.ne]
    by_cases hy : a = i.succ ∧ b = i.castSucc
    · obtain ⟨rfl, rfl⟩ := hy
      simp [neighborSwap, h, hi]
    rw [neighborSwap_lt_iff i hx hy]
    simp [hy]
  rw [h1, h2, card_insert_of_notMem, permLength]
  simp [hi.not_gt]

/-- One swap of neighbors changes the length by exactly one, up or down. -/
theorem permLength_neighborSwap (w : Equiv.Perm (Fin (n + 1))) (i : Fin n) :
    permLength (w * neighborSwap i) = permLength w + 1 ∨
      permLength w = permLength (w * neighborSwap i) + 1 := by
  rcases lt_or_gt_of_ne (w.injective.ne (Fin.castSucc_lt_succ (i := i)).ne) with h | h
  · exact Or.inl (permLength_mul_neighborSwap h)
  · refine Or.inr ?_
    have h' : (w * neighborSwap i) i.castSucc < (w * neighborSwap i) i.succ := by
      simpa [neighborSwap, Equiv.Perm.mul_apply] using h
    have := permLength_mul_neighborSwap h'
    rwa [mul_assoc, neighborSwap_mul_self, mul_one] at this

theorem permLength_one (n : ℕ) : permLength (1 : Equiv.Perm (Fin n)) = 0 := by
  rw [permLength, card_eq_zero, filter_eq_empty_iff]
  rintro ⟨a, b⟩ - ⟨h1, h2⟩
  exact h1.not_gt h2

/-- A permutation that is not sorted has two neighbors out of order. -/
theorem exists_descent {w : Equiv.Perm (Fin (n + 1))} (hw : w ≠ 1) :
    ∃ i : Fin n, w i.succ < w i.castSucc := by
  by_contra h
  push Not at h
  have hm : StrictMono w := Fin.strictMono_iff_lt_succ.2 fun i =>
    lt_of_le_of_ne (h i) (w.injective.ne (Fin.castSucc_lt_succ (i := i)).ne)
  refine hw (Equiv.ext fun i => ?_)
  have : (w : Fin (n + 1) → Fin (n + 1)) = id :=
    (StrictMono.range_inj_of_wellFoundedLT hm strictMono_id).1 (by simp [w.surjective.range_eq])
  exact congrFun this i

/-- Length is the fewest swaps of neighboring entries needed to sort: some list of `permLength w`
such swaps sorts `w`, and no shorter list does. -/
theorem permLength_isLeast_swaps (w : Equiv.Perm (Fin (n + 1))) :
    IsLeast {m | ∃ l : List (Fin n), l.length = m ∧ w * (l.map neighborSwap).prod = 1}
      (permLength w) := by
  constructor
  · induction hk : permLength w generalizing w with
    | zero =>
      refine ⟨[], rfl, ?_⟩
      by_contra hw
      obtain ⟨i, hi⟩ := exists_descent (w := w) (by simpa using hw)
      have : (i.castSucc, i.succ) ∈ ({p | p.1 < p.2 ∧ w p.2 < w p.1} :
          Finset (Fin (n + 1) × Fin (n + 1))) := by simp [hi]
      rw [permLength, card_eq_zero] at hk
      rw [hk] at this
      exact absurd this (notMem_empty _)
    | succ k ih =>
      have hw : w ≠ 1 := fun h => by rw [h, permLength_one] at hk; omega
      obtain ⟨i, hi⟩ := exists_descent hw
      have h' : (w * neighborSwap i) i.castSucc < (w * neighborSwap i) i.succ := by
        simpa [neighborSwap, Equiv.Perm.mul_apply] using hi
      have hl := permLength_mul_neighborSwap h'
      rw [mul_assoc, neighborSwap_mul_self, mul_one, hk] at hl
      obtain ⟨l, h1, h2⟩ := ih (w * neighborSwap i) (by omega)
      exact ⟨i :: l, by simp [h1], by simpa [mul_assoc] using h2⟩
  · rintro m ⟨l, rfl, h⟩
    induction l generalizing w with
    | nil =>
      have : w = 1 := by simpa using h
      simp [this, permLength_one]
    | cons i l ih =>
      have := ih (w * neighborSwap i) (by simpa [mul_assoc] using h)
      have := permLength_neighborSwap w i
      simp only [List.length_cons]
      omega

end SymmetricGroups
