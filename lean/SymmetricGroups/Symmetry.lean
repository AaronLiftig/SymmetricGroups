import Mathlib.Data.List.GetD
import SymmetricGroups.Rows

/-!
# Reversal, palindromic rows, examples and conjectures of `docs/DETAILS.md`

`GaetzGao` states the published theorem that peak rows are palindromic (arXiv:1912.04933,
Corollary 10). It is not proved here. Results that use it have it as an explicit hypothesis.
-/

namespace SymmetricGroups

open Polynomial Finset

variable {n : ℕ}

/-! ### Reversal -/

/-- The permutation read backwards. -/
def reversal (w : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := Fin.revPerm.trans w

theorem reversal_reversal (w : Equiv.Perm (Fin n)) : reversal (reversal w) = w := by
  ext i; simp [reversal]

theorem letter_reversal (w : Equiv.Perm (Fin n)) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) :
    letter (reversal w) i = letter w (n + 1 - i) := by
  rw [letter_of _ h1 h2, letter_of w (by omega) (by omega)]
  have : Fin.rev (⟨i - 1, by omega⟩ : Fin n) = ⟨n + 1 - i - 1, by omega⟩ :=
    Fin.ext (by simp [Fin.val_rev]; omega)
  simp [reversal, this]

theorem mem_peakSet_reversal (w : Equiv.Perm (Fin n)) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) :
    i ∈ peakSet (reversal w) ↔ n + 1 - i ∈ peakSet w := by
  rw [mem_peakSet, mem_peakSet]
  by_cases h : 2 ≤ i ∧ i < n
  · rw [letter_reversal w (by omega) (by omega), letter_reversal w (by omega) (by omega),
      letter_reversal w (i := i + 1) (by omega) (by omega)]
    have e1 : n + 1 - (i - 1) = n + 1 - i + 1 := by omega
    have e2 : n + 1 - (i + 1) = n + 1 - i - 1 := by omega
    rw [e1, e2]
    constructor <;> rintro ⟨-, -, a, b⟩ <;> exact ⟨by omega, by omega, b, a⟩
  · constructor <;> intro h' <;> omega

/-- Reversal sends the peak set to its mirror image. -/
theorem peakSet_reversal (w : Equiv.Perm (Fin n)) :
    peakSet (reversal w) = mirrorSet n (peakSet w) := by
  ext i
  simp only [mirrorSet, mem_image]
  constructor
  · intro h
    have hm := mem_peakSet.1 h
    exact ⟨n + 1 - i, (mem_peakSet_reversal w (by omega) (by omega)).1 h, by omega⟩
  · rintro ⟨j, hj, rfl⟩
    have hm := mem_peakSet.1 hj
    rw [mem_peakSet_reversal w (by omega) (by omega)]
    have : n + 1 - (n + 1 - j) = j := by omega
    rwa [this]

/-- Reversal keeps the pinnacle set. -/
theorem pinnacleSet_reversal (w : Equiv.Perm (Fin n)) :
    pinnacleSet (reversal w) = pinnacleSet w := by
  rw [pinnacleSet, peakSet_reversal, mirrorSet, image_image, pinnacleSet]
  refine image_congr fun i hi => ?_
  have hm := mem_peakSet.1 hi
  have e : n + 1 - (n + 1 - i) = i := by omega
  simp only [Function.comp_apply]
  rw [letter_reversal w (by omega) (by omega), e]

/-- Reversal sends length `k` to `n(n-1)/2 - k`. -/
theorem permLength_reversal (w : Equiv.Perm (Fin n)) :
    permLength (reversal w) + permLength w = n.choose 2 := by
  have h1 : permLength (reversal w) = #{p : Fin n × Fin n | p.1 < p.2 ∧ w p.1 < w p.2} := by
    refine card_bij' (fun p _ => (p.2.rev, p.1.rev)) (fun p _ => (p.2.rev, p.1.rev)) ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ h; simpa [reversal] using h
    · rintro ⟨i, j⟩ h; simpa [reversal] using h
    · rintro ⟨i, j⟩ -; simp
    · rintro ⟨i, j⟩ -; simp
  have h2 : #{p : Fin n × Fin n | p.1 < p.2} = n.choose 2 := by
    rw [card_filter, Fintype.sum_prod_type, Nat.choose_two_right, ← sum_range_id,
      ← sum_range_reflect, ← Fin.sum_univ_eq_sum_range (fun i => n - 1 - i) n]
    refine sum_congr rfl fun i _ => ?_
    rw [← card_filter]
    have : ({j | i < j} : Finset (Fin n)) = Ioi i := by ext; simp
    rw [this, Fin.card_Ioi]
  rw [h1, permLength, ← h2, ← filter_filter, ← filter_filter,
    ← card_filter_add_card_filter_not (s := {p : Fin n × Fin n | p.1 < p.2})
      (fun p => w p.1 < w p.2)]
  congr 2
  refine filter_congr fun p hp => ?_
  have hne : w p.1 ≠ w p.2 := fun h => (ne_of_lt (mem_filter.1 hp).2) (w.injective h)
  exact ⟨fun h => h.not_gt, fun h => lt_of_le_of_ne (not_lt.1 h) hne.symm⟩

theorem permLength_le (w : Equiv.Perm (Fin n)) : permLength w ≤ n.choose 2 := by
  have := permLength_reversal w; omega

theorem natDegree_peakRow_le (n : ℕ) (S : Finset ℕ) : (peakRow n S).natDegree ≤ n.choose 2 := by
  refine natDegree_sum_le_of_forall_le _ _ fun w _ => ?_
  split_ifs
  · simpa using permLength_le w
  · simp

theorem natDegree_pinnacleRow_le (n : ℕ) (P : Finset ℕ) :
    (pinnacleRow n P).natDegree ≤ n.choose 2 := by
  refine natDegree_sum_le_of_forall_le _ _ fun w _ => ?_
  split_ifs
  · simpa using permLength_le w
  · simp

/-! ### Proposition 1 -/

/-- Proposition 1: every pinnacle row is palindromic. -/
theorem prop_1 (n : ℕ) (P : Finset ℕ) : Palindromic (n.choose 2) (pinnacleRow n P) := by
  refine ⟨natDegree_pinnacleRow_le n P, fun k hk => ?_⟩
  rw [coeff_pinnacleRow, coeff_pinnacleRow]
  refine card_bij' (fun w _ => reversal w) (fun w _ => reversal w) ?_ ?_
    (fun w _ => reversal_reversal w) (fun w _ => reversal_reversal w)
  all_goals
    intro w hw
    obtain ⟨h1, h2⟩ := (mem_filter.1 hw).2
    have := permLength_reversal w
    exact mem_filter.2 ⟨mem_univ _, by rw [pinnacleSet_reversal, h1], by omega⟩

/-! ### Mirror images and the theorem of Gaetz and Gao -/

theorem mirrorSet_mirrorSet {S : Finset ℕ} (hS : ∀ s ∈ S, s ≤ n) :
    mirrorSet n (mirrorSet n S) = S := by
  rw [mirrorSet, mirrorSet, image_image]
  conv_rhs => rw [← image_id (s := S)]
  refine image_congr fun i hi => ?_
  have := hS i hi
  simp only [Function.comp_apply, id]
  omega

/-- The row of the mirror image is the row read backwards. -/
theorem coeff_peakRow_mirror {S : Finset ℕ} (hS : ∀ s ∈ S, s ≤ n) {k : ℕ}
    (hk : k ≤ n.choose 2) :
    (peakRow n (mirrorSet n S)).coeff k = (peakRow n S).coeff (n.choose 2 - k) := by
  rw [coeff_peakRow, coeff_peakRow]
  refine card_bij' (fun w _ => reversal w) (fun w _ => reversal w) ?_ ?_
    (fun w _ => reversal_reversal w) (fun w _ => reversal_reversal w)
  all_goals
    intro w hw
    obtain ⟨h1, h2⟩ := (mem_filter.1 hw).2
    have := permLength_reversal w
    have := permLength_le w
    refine mem_filter.2 ⟨mem_univ _, ?_, by omega⟩
    simp only [peakSet_reversal, h1, mirrorSet_mirrorSet hS]

/-- The theorem of Gaetz and Gao (arXiv:1912.04933, Corollary 10): every peak row is palindromic.
A statement only; it is a hypothesis wherever it is used. -/
def GaetzGao : Prop := ∀ (n : ℕ) (S : Finset ℕ), Palindromic (n.choose 2) (peakRow n S)

/-- Given the theorem of Gaetz and Gao, mirror-image peak sets have the same row. -/
theorem peakRow_mirror (hG : GaetzGao) {S : Finset ℕ} (hS : ∀ s ∈ S, s ≤ n) :
    peakRow n (mirrorSet n S) = peakRow n S := by
  ext k
  by_cases hk : k ≤ n.choose 2
  · rw [coeff_peakRow_mirror hS hk, ← (hG n S).2 k hk]
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_peakRow_le _ _) (by omega)),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_peakRow_le _ _) (by omega))]

/-- Conversely, equal rows for all mirror images give the theorem of Gaetz and Gao: the two
statements are equivalent. -/
theorem gaetzGao_iff :
    GaetzGao ↔ ∀ (n : ℕ) (S : Finset ℕ), (∀ s ∈ S, s ≤ n) →
      peakRow n (mirrorSet n S) = peakRow n S := by
  refine ⟨fun hG n S hS => peakRow_mirror hG hS, fun h n S => ?_⟩
  refine ⟨natDegree_peakRow_le n S, fun k hk => ?_⟩
  by_cases hS : ∀ s ∈ S, s ≤ n
  · rw [← coeff_peakRow_mirror hS hk, h n S hS]
  · have h0 : peakRow n S = 0 := peakRow_eq_zero fun ⟨w, hw⟩ => hS fun s hs => by
      have := (mem_peakSet.1 (hw ▸ hs : s ∈ peakSet w)).1
      omega
    simp [h0]

/-! ### Proposition 3 -/

/-- Proposition 3, with `n + 1` for the `n` of `docs/DETAILS.md`, from the theorem of Gaetz and Gao: if
`{2}`, `M` and `n - 1` together form a peak set of `n + 1` letters, then replacing `M` by its
image under `m ↦ n + 1 - m` keeps the row. -/
theorem prop_3 (hG : GaetzGao) {M : Finset ℕ}
    (hT : IsPeakSet (n + 1) (insert 2 (insert (n - 1) M))) :
    peakRow (n + 1) (insert 2 (insert (n - 1) M)) =
      peakRow (n + 1) (insert 2 (insert (n - 1) (M.image (n + 1 - ·)))) := by
  obtain ⟨w, hw⟩ := hT
  have hmem : ∀ s ∈ insert 2 (insert (n - 1) M), 2 ≤ s ∧ s < n := fun s hs => by
    have hs' : s ∈ peakSet w := hw ▸ hs
    have h1 := mem_peakSet.1 hs'
    refine ⟨h1.2.1, lt_of_le_of_ne (by omega) fun h => ?_⟩
    have hn1 : n - 1 ∈ peakSet w := hw ▸ mem_insert_of_mem (mem_insert_self _ _)
    refine not_adjacent_peaks hn1 ?_
    have : n - 1 + 1 = s := by omega
    rwa [this]
  have h2 := hmem 2 (mem_insert_self _ _)
  have hU : insert 2 (insert (n - 1) (M.image (n + 1 - ·))) =
      mirrorSet n (insert 2 (insert (n - 1) M)) := by
    have e1 : n + 1 - 2 = n - 1 := by omega
    have e2 : n + 1 - (n - 1) = 2 := by omega
    simp only [mirrorSet, image_insert, e1, e2]
    exact insert_comm _ _ _
  have hT' : n - 1 ∈ insert 2 (insert (n - 1) M) := mem_insert_of_mem (mem_insert_self _ _)
  rw [prop_4_top hT' fun s hs => (hmem s hs).2, prop_4_top (n := n)
    (S := insert 2 (insert (n - 1) (M.image (n + 1 - ·))))
    (mem_insert_of_mem (mem_insert_self _ _)) ?_, hU,
    peakRow_mirror hG fun s hs => (hmem s hs).2.le]
  intro s hs
  rw [hU, mirrorSet, mem_image] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  have := hmem t ht
  omega

/-! ### Proposition 4: palindromic differences -/

theorem Palindromic.reflect_eq {N : ℕ} {p : ℕ[X]} (h : Palindromic N p) : reflect N p = p := by
  ext k
  rw [coeff_reflect]
  by_cases hk : k ≤ N
  · rw [revAt_le hk, h.2 k hk]
  · rw [revAt_eq_self_of_lt (by omega)]

theorem Palindromic.mul {M N : ℕ} {p q : ℕ[X]} (hp : Palindromic M p) (hq : Palindromic N q) :
    Palindromic (M + N) (p * q) := by
  refine ⟨natDegree_mul_le.trans (add_le_add hp.1 hq.1), fun k hk => ?_⟩
  have h := reflect_mul p q hp.1 hq.1
  rw [hp.reflect_eq, hq.reflect_eq] at h
  conv_lhs => rw [← h]
  rw [coeff_reflect, revAt_le hk]

theorem coeff_qInt (n k : ℕ) : (qInt n).coeff k = if k < n then 1 else 0 := by
  rw [qInt, finsetSum_coeff]
  simp [coeff_X_pow]

theorem palindromic_qInt (hn : 1 ≤ n) : Palindromic (n - 1) (qInt n) := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_, fun k hk => ?_⟩
  · rw [coeff_qInt, ite_eq_right (by omega)]
  · rw [coeff_qInt, coeff_qInt, ite_eq_left (by omega), ite_eq_left (by omega)]

/-- Proposition 4, first bullet, from the theorem of Gaetz and Gao, with `n + 1` for the `n` of the
notes: if the largest element of `S` is `n - 1`, the difference `K_(n+1)(S) - K_n(S)` is one
leading zero followed by a palindromic row. -/
theorem prop_4_palindromic (hG : GaetzGao) {S : Finset ℕ} (h : n - 1 ∈ S) (hS : ∀ s ∈ S, s < n) :
    ∃ d, peakRow (n + 1) S = peakRow n S + X * d ∧ Palindromic (n - 1 + n.choose 2) d :=
  ⟨_, prop_4_top_difference h hS,
    (palindromic_qInt (by have := hS _ h; omega)).mul (hG n S)⟩

/-! ### Statements of the two conjectures -/

/-- `p` is palindromic after removing the zeros at its two ends. -/
def PalindromicTrimmed (p : ℤ[X]) : Prop :=
  ∃ c, (∀ i j, i + j = c → p.coeff i = p.coeff j) ∧ ∀ i, c < i → p.coeff i = 0

/-- Conjecture B of `docs/DETAILS.md`, with `n + 1` for its `n`: for a non-empty peak set `S` of `n`
letters the difference of the rows for `n + 1` and `n` letters is palindromic only if the largest
element of `S` is `n - 1` or `S = {2}`. Open. -/
def ConjectureB : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), S.Nonempty → IsPeakSet n S →
    PalindromicTrimmed ((peakRow (n + 1) S).map (Nat.castRingHom ℤ) -
      (peakRow n S).map (Nat.castRingHom ℤ)) → n - 1 ∈ S ∨ S = {2}

/-- Conjecture C of `docs/DETAILS.md`: every peak row is unimodal, and log-concave unless `S` is
empty, `{2}` or `{n - 1}`. Open. -/
def ConjectureC : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), IsPeakSet n S →
    Unimodal (peakRow n S) ∧ (S ≠ ∅ → S ≠ {2} → S ≠ {n - 1} → LogConcave (peakRow n S))

/-! ### Examples -/

/-- The permutation 2 5 1 4 3 of `docs/DETAILS.md`. -/
def detailsExample : Equiv.Perm (Fin 5) :=
  ⟨![1, 4, 0, 3, 2], ![2, 0, 4, 3, 1], by decide, by decide⟩

/-- The example: 2 5 1 4 3 has peak set `{2, 4}`, pinnacle set `{4, 5}` and length 5. -/
theorem details_example :
    (List.map (letter detailsExample) [1, 2, 3, 4, 5] = [2, 5, 1, 4, 3]) ∧
      peakSet detailsExample = {2, 4} ∧ pinnacleSet detailsExample = {4, 5} ∧
      permLength detailsExample = 5 := by
  decide +kernel

/-- The identity has no peak and length 0. -/
example : peakSet (1 : Equiv.Perm (Fin 5)) = ∅ ∧ permLength (1 : Equiv.Perm (Fin 5)) = 0 := by
  decide +kernel

/-- `p` is the row with the entries `L`, starting at length 0. -/
def HasRow (p : ℕ[X]) (L : List ℕ) : Prop := ∀ k, p.coeff k = L.getD k 0

theorem hasRow_of_map {p : ℕ[X]} {N : ℕ} {L : List ℕ} (hN : p.natDegree ≤ N)
    (h : (List.range (N + 1)).map p.coeff = L) : HasRow p L := by
  subst h
  intro k
  by_cases hk : k < N + 1
  · simp [List.getD_eq_getElem?_getD, hk]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), List.getD_eq_default _ _ (by simp; omega)]

theorem hasRow_peak (n : ℕ) (S : Finset ℕ) {L : List ℕ}
    (h : (List.range (n.choose 2 + 1)).map
      (fun k => #{w : Equiv.Perm (Fin n) | peakSet w = S ∧ permLength w = k}) = L) :
    HasRow (peakRow n S) L :=
  hasRow_of_map (natDegree_peakRow_le n S) <| by
    rw [← h]; exact List.map_congr_left fun k _ => coeff_peakRow n S k

theorem hasRow_pinnacle (n : ℕ) (P : Finset ℕ) {L : List ℕ}
    (h : (List.range (n.choose 2 + 1)).map
      (fun k => #{w : Equiv.Perm (Fin n) | pinnacleSet w = P ∧ permLength w = k}) = L) :
    HasRow (pinnacleRow n P) L :=
  hasRow_of_map (natDegree_pinnacleRow_le n P) <| by
    rw [← h]; exact List.map_congr_left fun k _ => coeff_pinnacleRow n P k

/-- All peak rows for `n = 4`; no other set occurs. -/
theorem peak_rows_four :
    HasRow (peakRow 4 ∅) [1, 1, 1, 2, 1, 1, 1] ∧ HasRow (peakRow 4 {2}) [0, 1, 2, 2, 2, 1, 0] ∧
      HasRow (peakRow 4 {3}) [0, 1, 2, 2, 2, 1, 0] ∧
      ∀ w : Equiv.Perm (Fin 4), peakSet w = ∅ ∨ peakSet w = {2} ∨ peakSet w = {3} := by
  exact ⟨hasRow_peak 4 _ (by decide +kernel), hasRow_peak 4 _ (by decide +kernel),
    hasRow_peak 4 _ (by decide +kernel), by decide +kernel⟩

/-- All pinnacle rows for `n = 4`; no other set occurs. -/
theorem pinnacle_rows_four :
    HasRow (pinnacleRow 4 ∅) [1, 1, 1, 2, 1, 1, 1] ∧
      HasRow (pinnacleRow 4 {3}) [0, 1, 1, 0, 1, 1, 0] ∧
      HasRow (pinnacleRow 4 {4}) [0, 1, 3, 4, 3, 1, 0] ∧
      ∀ w : Equiv.Perm (Fin 4), pinnacleSet w = ∅ ∨ pinnacleSet w = {3} ∨ pinnacleSet w = {4} := by
  exact ⟨hasRow_pinnacle 4 _ (by decide +kernel), hasRow_pinnacle 4 _ (by decide +kernel),
    hasRow_pinnacle 4 _ (by decide +kernel), by decide +kernel⟩

theorem unimodal_of_steps {p : ℕ[X]} (m : ℕ) (h1 : ∀ j < m, p.coeff j ≤ p.coeff (j + 1))
    (h2 : ∀ j, m ≤ j → p.coeff (j + 1) ≤ p.coeff j) : Unimodal p := by
  refine ⟨m, fun i j hij hj => ?_, fun i j hi hij => ?_⟩
  · induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (h1 j (by omega))
  · induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact (h2 j (by omega)).trans ih

theorem HasRow.unimodal {p : ℕ[X]} {L : List ℕ} (h : HasRow p L) (m : ℕ)
    (h1 : ∀ j < m, L.getD j 0 ≤ L.getD (j + 1) 0)
    (h2 : ∀ j < L.length, m ≤ j → L.getD (j + 1) 0 ≤ L.getD j 0) : Unimodal p := by
  refine unimodal_of_steps m (fun j hj => by rw [h, h]; exact h1 j hj) fun j hj => ?_
  rw [h, h]
  by_cases hl : j < L.length
  · exact h2 j hl hj
  · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _

/-- The pinnacle row for `{3}`, `n = 4`, is not unimodal. -/
theorem not_unimodal_pinnacle_three : ¬ Unimodal (pinnacleRow 4 {3}) := by
  rintro ⟨m, h1, h2⟩
  have h := pinnacle_rows_four.2.1
  by_cases hm : 3 ≤ m
  · have := h1 2 3 (by omega) hm
    rw [h, h] at this
    simp at this
  · have := h2 3 4 (by omega) (by omega)
    rw [h, h] at this
    simp at this

theorem unimodal_zero : Unimodal 0 := ⟨0, by simp, by simp⟩

theorem pinnacleRow_eq_zero {P : Finset ℕ} (h : ∀ w : Equiv.Perm (Fin n), pinnacleSet w ≠ P) :
    pinnacleRow n P = 0 :=
  sum_eq_zero fun w _ => ite_eq_right (h w)

/-- The smallest case: for `n ≤ 4` the row of `{3}`, `n = 4`, is the only pinnacle row that is not
unimodal. -/
theorem smallest_not_unimodal (hn : n ≤ 4) (P : Finset ℕ) :
    ¬ Unimodal (pinnacleRow n P) ↔ n = 4 ∧ P = {3} := by
  constructor
  · intro h
    by_contra hne
    refine h ?_
    have small : n ≤ 3 → n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    by_cases h4 : n = 4
    · subst h4
      by_cases h0 : P = ∅
      · subst h0; exact pinnacle_rows_four.1.unimodal 3 (by decide) (by decide)
      by_cases h3 : P = {4}
      · subst h3; exact pinnacle_rows_four.2.2.1.unimodal 3 (by decide) (by decide)
      rw [pinnacleRow_eq_zero fun w hw => ?_]
      · exact unimodal_zero
      · rcases pinnacle_rows_four.2.2.2 w with h' | h' | h' <;> rw [hw] at h' <;> tauto
    · by_cases h0 : P = ∅
      · subst h0
        rcases small (by omega) with rfl | rfl | rfl | rfl
        · exact (hasRow_pinnacle 0 _ (L := [1]) (by decide +kernel)).unimodal 0
            (by decide) (by decide)
        · exact (hasRow_pinnacle 1 _ (L := [1]) (by decide +kernel)).unimodal 0
            (by decide) (by decide)
        · exact (hasRow_pinnacle 2 _ (L := [1, 1]) (by decide +kernel)).unimodal 0
            (by decide) (by decide)
        · exact (hasRow_pinnacle 3 _ (L := [1, 1, 1, 1]) (by decide +kernel)).unimodal 0
            (by decide) (by decide)
      · by_cases h3 : n = 3 ∧ P = {3}
        · obtain ⟨rfl, rfl⟩ := h3
          exact (hasRow_pinnacle 3 _ (L := [0, 1, 1, 0]) (by decide +kernel)).unimodal 1
            (by decide) (by decide)
        · rw [pinnacleRow_eq_zero fun w hw => ?_]
          · exact unimodal_zero
          · rcases small (by omega) with rfl | rfl | rfl | rfl
            · have : ∀ w : Equiv.Perm (Fin 0), pinnacleSet w = ∅ := by decide +kernel
              exact h0 (hw ▸ this w)
            · have : ∀ w : Equiv.Perm (Fin 1), pinnacleSet w = ∅ := by decide +kernel
              exact h0 (hw ▸ this w)
            · have : ∀ w : Equiv.Perm (Fin 2), pinnacleSet w = ∅ := by decide +kernel
              exact h0 (hw ▸ this w)
            · have : ∀ w : Equiv.Perm (Fin 3), pinnacleSet w = ∅ ∨ pinnacleSet w = {3} := by
                decide +kernel
              rcases this w with h' | h'
              · exact h0 (hw ▸ h')
              · exact h3 ⟨rfl, hw ▸ h'⟩
  · rintro ⟨rfl, rfl⟩
    exact not_unimodal_pinnacle_three

/-- `{2}` and `{3}` have the same row at `n = 4`. -/
theorem mirror_rows_four : peakRow 4 {2} = peakRow 4 {3} := by
  ext k; rw [peak_rows_four.2.1, peak_rows_four.2.2.1]

/-- The row drawn in `docs/DETAILS.md`: peak set `{2, 4}`, `n = 6`. -/
theorem peak_row_six :
    HasRow (peakRow 6 {2, 4}) [0, 0, 1, 3, 6, 10, 13, 15, 15, 13, 10, 6, 3, 1, 0, 0] :=
  hasRow_peak 6 _ (by decide +kernel)

/-- The three rows of the sum relation drawn in `docs/DETAILS.md`: peak sets `{2}`, `{2, 5}` and `{3}` at
`n = 6`. -/
theorem relation_rows_six :
    HasRow (peakRow 6 {2}) [0, 1, 2, 3, 5, 6, 7, 8, 8, 7, 6, 5, 3, 2, 1, 0] ∧
      HasRow (peakRow 6 {2, 5}) [0, 0, 1, 3, 5, 8, 11, 12, 12, 11, 8, 5, 3, 1, 0, 0] ∧
      HasRow (peakRow 6 {3}) [0, 1, 3, 6, 10, 14, 18, 20, 20, 18, 14, 10, 6, 3, 1, 0] :=
  ⟨hasRow_peak 6 _ (by decide +kernel), hasRow_peak 6 _ (by decide +kernel),
    hasRow_peak 6 _ (by decide +kernel)⟩

/-- That row is palindromic and unimodal. -/
theorem peak_row_six_shape :
    Palindromic 15 (peakRow 6 {2, 4}) ∧ Unimodal (peakRow 6 {2, 4}) := by
  refine ⟨⟨natDegree_peakRow_le 6 _, fun k hk => ?_⟩, ?_⟩
  · rw [peak_row_six, peak_row_six]
    revert k; decide
  · exact peak_row_six.unimodal 8 (by decide) (by decide)

/-- From the theorem of Gaetz and Gao: `{2, 4, 7}` and `{2, 5, 7}` have the same row at `n = 9`. -/
theorem same_row_nine (hG : GaetzGao) : peakRow 9 {2, 4, 7} = peakRow 9 {2, 5, 7} := by
  have h := prop_3 (n := 8) hG (M := {4})
    ⟨⟨![0, 2, 1, 4, 3, 5, 8, 6, 7], ![0, 2, 1, 4, 3, 5, 7, 8, 6], by decide, by decide⟩,
      by decide +kernel⟩
  have e1 : (insert 2 (insert (8 - 1) {4}) : Finset ℕ) = {2, 4, 7} := by decide
  have e2 : insert 2 (insert (8 - 1) (({4} : Finset ℕ).image (8 + 1 - ·))) = {2, 5, 7} := by decide
  rwa [e1, e2] at h

/-- From the theorem of Gaetz and Gao: `{2, 4, 8}` and `{2, 6, 8}` have the same row at `n = 10`. -/
theorem same_row_ten (hG : GaetzGao) : peakRow 10 {2, 4, 8} = peakRow 10 {2, 6, 8} := by
  have h := prop_3 (n := 9) hG (M := {4})
    ⟨⟨![0, 2, 1, 4, 3, 5, 6, 9, 7, 8], ![0, 2, 1, 4, 3, 5, 6, 8, 9, 7], by decide, by decide⟩,
      by decide +kernel⟩
  have e1 : (insert 2 (insert (9 - 1) {4}) : Finset ℕ) = {2, 4, 8} := by decide
  have e2 : insert 2 (insert (9 - 1) (({4} : Finset ℕ).image (9 + 1 - ·))) = {2, 6, 8} := by decide
  rwa [e1, e2] at h

end SymmetricGroups
