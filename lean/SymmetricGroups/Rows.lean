import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-!
# Peak sets, pinnacle sets and the length of a permutation

Definitions and the elementary propositions of `docs/DETAILS.md`. A permutation of `1, ..., n` is an element of `Equiv.Perm (Fin n)`;
`letter` translates to positions and values counted from 1, as in `docs/DETAILS.md`.

The main tool is `ins p a σ`: put the value `a` at position `p` and relabel the rest by `σ`.
-/

namespace SymmetricGroups

open Polynomial Finset

variable {n : ℕ}

/-! ### Definitions -/

/-- The letter at position `i`, with positions and values counted from 1; 0 outside `1, ..., n`. -/
def letter (w : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  if h : 1 ≤ i ∧ i ≤ n then (w ⟨i - 1, by omega⟩ : ℕ) + 1 else 0

/-- Length: the number of inversions, that is of pairs of positions `i < j` with `w i > w j`. -/
def permLength (w : Equiv.Perm (Fin n)) : ℕ :=
  #{p : Fin n × Fin n | p.1 < p.2 ∧ w p.2 < w p.1}

/-- The peak set: interior positions whose letter is larger than both neighbors. -/
def peakSet (w : Equiv.Perm (Fin n)) : Finset ℕ :=
  {i ∈ range n | 2 ≤ i ∧ letter w (i - 1) < letter w i ∧ letter w (i + 1) < letter w i}

/-- The pinnacle set: the letters at the peaks. -/
def pinnacleSet (w : Equiv.Perm (Fin n)) : Finset ℕ := (peakSet w).image (letter w)

/-- The row `K_n(S)`, as the polynomial whose coefficient of `X^k` counts the permutations of
length `k` with peak set `S`; see `coeff_peakRow`. -/
noncomputable def peakRow (n : ℕ) (S : Finset ℕ) : ℕ[X] :=
  ∑ w : Equiv.Perm (Fin n), if peakSet w = S then X ^ permLength w else 0

/-- The row `Q_n(P)`: the same count for a pinnacle set; see `coeff_pinnacleRow`. -/
noncomputable def pinnacleRow (n : ℕ) (P : Finset ℕ) : ℕ[X] :=
  ∑ w : Equiv.Perm (Fin n), if pinnacleSet w = P then X ^ permLength w else 0

/-- `[n]`, the row `1 1 ... 1` with `n` ones. -/
noncomputable def qInt (n : ℕ) : ℕ[X] := ∑ i ∈ range n, X ^ i

/-- `S + 1`: add 1 to every element. -/
def shiftSet (S : Finset ℕ) : Finset ℕ := S.image (· + 1)

/-- The reverse of a peak set: position `i` goes to `n + 1 - i`. -/
def mirrorSet (n : ℕ) (S : Finset ℕ) : Finset ℕ := S.image (n + 1 - ·)

/-- `p` reads the same backwards when written with the entries `0, ..., N`. -/
def Palindromic (N : ℕ) (p : ℕ[X]) : Prop :=
  p.natDegree ≤ N ∧ ∀ k ≤ N, p.coeff k = p.coeff (N - k)

/-- A row is unimodal if it rises, weakly, up to some entry and falls, weakly, from there on. -/
def Unimodal (p : ℕ[X]) : Prop :=
  ∃ m, (∀ i j, i ≤ j → j ≤ m → p.coeff i ≤ p.coeff j) ∧
    ∀ i j, m ≤ i → i ≤ j → p.coeff j ≤ p.coeff i

/-- Each entry squared is at least the product of its two neighbors. -/
def LogConcave (p : ℕ[X]) : Prop :=
  ∀ i, p.coeff i * p.coeff (i + 2) ≤ p.coeff (i + 1) ^ 2

/-- `S` is the peak set of some permutation of `n` letters. -/
def IsPeakSet (n : ℕ) (S : Finset ℕ) : Prop := ∃ w : Equiv.Perm (Fin n), peakSet w = S

/-! ### Rows are counts -/

theorem coeff_peakRow (n : ℕ) (S : Finset ℕ) (k : ℕ) :
    (peakRow n S).coeff k =
      #{w : Equiv.Perm (Fin n) | peakSet w = S ∧ permLength w = k} := by
  rw [peakRow, finsetSum_coeff, card_filter]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : peakSet w = S <;> simp [h, coeff_X_pow, eq_comm]

theorem coeff_pinnacleRow (n : ℕ) (P : Finset ℕ) (k : ℕ) :
    (pinnacleRow n P).coeff k =
      #{w : Equiv.Perm (Fin n) | pinnacleSet w = P ∧ permLength w = k} := by
  rw [pinnacleRow, finsetSum_coeff, card_filter]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : pinnacleSet w = P <;> simp [h, coeff_X_pow, eq_comm]

/-! ### Elementary facts about letters and peaks -/

theorem letter_of (w : Equiv.Perm (Fin n)) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) :
    letter w i = (w ⟨i - 1, by omega⟩ : ℕ) + 1 := dite_eq_left ⟨h1, h2⟩

theorem letter_succ (w : Equiv.Perm (Fin n)) (i : Fin n) : letter w (i + 1) = (w i : ℕ) + 1 := by
  rw [letter_of w (by omega) (by omega)]; rfl

theorem letter_le (w : Equiv.Perm (Fin n)) (i : ℕ) : letter w i ≤ n := by
  unfold letter; split <;> omega

theorem mem_peakSet {w : Equiv.Perm (Fin n)} {i : ℕ} :
    i ∈ peakSet w ↔ i < n ∧ 2 ≤ i ∧ letter w (i - 1) < letter w i ∧
      letter w (i + 1) < letter w i := by
  simp [peakSet]

/-- Two neighboring positions cannot both be peaks. -/
theorem not_adjacent_peaks {w : Equiv.Perm (Fin n)} {i : ℕ} (h : i ∈ peakSet w) :
    i + 1 ∉ peakSet w := fun h' => by
  have a := (mem_peakSet.1 h).2.2.2
  have b := (mem_peakSet.1 h').2.2.1
  simp only [Nat.add_sub_cancel] at b
  omega

theorem peakRow_eq_zero {S : Finset ℕ} (h : ¬ IsPeakSet n S) : peakRow n S = 0 :=
  sum_eq_zero fun w _ => ite_eq_right fun hw => h ⟨w, hw⟩

/-! ### Inserting one letter -/

/-- The permutation with value `a` at position `p`, and `σ` relabelled in the other places. -/
def ins (p a : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv' p).trans ((Equiv.optionCongr σ).trans (finSuccEquiv' a).symm)

@[simp] theorem ins_self (p a : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) : ins p a σ p = a := by
  simp [ins]

@[simp] theorem ins_succAbove (p a : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ins p a σ (p.succAbove i) = a.succAbove (σ i) := by
  simp [ins]

theorem ins_inj {p a p' a' : Fin (n + 1)} {σ σ' : Equiv.Perm (Fin n)}
    (h : ins p a σ = ins p' a' σ') (hpa : p = p' ∨ a = a') : p = p' ∧ a = a' ∧ σ = σ' := by
  have key : p = p' ∧ a = a' := by
    rcases hpa with rfl | rfl
    · exact ⟨rfl, by simpa using congrArg (· p) h⟩
    · refine ⟨(ins p a σ).injective ?_, rfl⟩
      rw [ins_self, h, ins_self]
  obtain ⟨rfl, rfl⟩ := key
  refine ⟨rfl, rfl, Equiv.ext fun i => ?_⟩
  have := congrArg (· (p.succAbove i)) h
  simpa using this

/-- Every permutation of `n + 1` letters arises once by choosing the letter at position `p`. -/
theorem sum_ins_value {M : Type*} [AddCommMonoid M] (p : Fin (n + 1))
    (f : Equiv.Perm (Fin (n + 1)) → M) : ∑ w, f w = ∑ a, ∑ σ, f (ins p a σ) := by
  rw [← Fintype.sum_prod_type']
  refine (Function.Bijective.sum_comp (e := fun x : Fin (n + 1) × Equiv.Perm (Fin n) =>
    ins p x.1 x.2) ?_ f).symm
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => ?_, by simp [Fintype.card_perm, Nat.factorial_succ]⟩
  obtain ⟨-, h1, h2⟩ := ins_inj h (Or.inl rfl)
  exact Prod.ext h1 h2

/-- Every permutation of `n + 1` letters arises once by choosing the position of the value `a`. -/
theorem sum_ins_position {M : Type*} [AddCommMonoid M] (a : Fin (n + 1))
    (f : Equiv.Perm (Fin (n + 1)) → M) : ∑ w, f w = ∑ p, ∑ σ, f (ins p a σ) := by
  rw [← Fintype.sum_prod_type']
  refine (Function.Bijective.sum_comp (e := fun x : Fin (n + 1) × Equiv.Perm (Fin n) =>
    ins x.1 a x.2) ?_ f).symm
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => ?_, by simp [Fintype.card_perm, Nat.factorial_succ]⟩
  obtain ⟨h1, -, h2⟩ := ins_inj h (Or.inr rfl)
  exact Prod.ext h1 h2

/-! ### The effect of an insertion on the length -/

theorem permLength_eq_sum (w : Equiv.Perm (Fin n)) :
    permLength w = ∑ i, ∑ j, if i < j ∧ w j < w i then 1 else 0 := by
  rw [permLength, card_filter, Fintype.sum_prod_type]

theorem card_succAbove_lt (a : Fin (n + 1)) :
    (∑ j : Fin n, if a.succAbove j < a then 1 else 0) = (a : ℕ) := by
  rw [← card_filter]
  have : #{j : Fin n | a.succAbove j < a} = #(range a) := by
    refine card_bij (fun j _ => (j : ℕ)) ?_ ?_ ?_
    · intro j hj
      have := (Fin.succAbove_lt_iff_castSucc_lt a j).1 (by simpa using hj)
      simpa [Fin.lt_def] using this
    · intro i _ j _ h; exact Fin.ext h
    · intro b hb
      have hb' : b < a := by simpa using hb
      refine ⟨⟨b, by omega⟩, ?_, rfl⟩
      exact mem_filter.2 ⟨mem_univ _, (Fin.succAbove_lt_iff_castSucc_lt a _).2 hb'⟩
  rw [this, card_range]

theorem card_lt_succAbove (a : Fin (n + 1)) :
    (∑ j : Fin n, if a < a.succAbove j then 1 else 0) = n - (a : ℕ) := by
  have h := card_succAbove_lt a
  have h2 : (∑ j : Fin n, if a.succAbove j < a then 1 else 0) +
      (∑ j : Fin n, if a < a.succAbove j then 1 else 0) = n := by
    rw [← sum_add_distrib]
    calc _ = ∑ _j : Fin n, 1 := sum_congr rfl fun j _ => by
          rcases lt_or_gt_of_ne (Fin.succAbove_ne a j) with h | h
          · simp [h, h.not_gt]
          · simp [h, h.not_gt]
      _ = n := by simp
  omega

/-- A first letter `a` (counted from 0) adds `a` inversions. -/
theorem permLength_ins_zero (a : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    permLength (ins 0 a σ) = a + permLength σ := by
  have hlt : ∀ i : Fin n, 0 < (0 : Fin (n + 1)).succAbove i := fun i => by
    rw [Fin.succAbove_zero]; exact Fin.succ_pos i
  rw [permLength_eq_sum, permLength_eq_sum, Fin.sum_univ_succAbove _ 0]
  simp only [Fin.sum_univ_succAbove _ (0 : Fin (n + 1)), ins_self, ins_succAbove, lt_irrefl,
    false_and, ite_false, zero_add, hlt, (hlt _).not_gt, true_and,
    Fin.succAbove_lt_succAbove_iff]
  congr 1
  rw [← card_succAbove_lt a]
  exact Equiv.sum_comp σ fun j => if a.succAbove j < a then 1 else 0

/-- A last letter `a` (counted from 0) adds `n - a` inversions. -/
theorem permLength_ins_last (a : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    permLength (ins (Fin.last n) a σ) = (n - a) + permLength σ := by
  have hlt : ∀ i : Fin n, (Fin.last n).succAbove i < Fin.last n := fun i => by
    rw [Fin.succAbove_last]; exact Fin.castSucc_lt_last i
  rw [permLength_eq_sum, permLength_eq_sum, Fin.sum_univ_succAbove _ (Fin.last n)]
  simp only [Fin.sum_univ_succAbove _ (Fin.last n), ins_self, ins_succAbove, lt_irrefl,
    false_and, ite_false, zero_add, hlt, (hlt _).not_gt, true_and,
    Fin.succAbove_lt_succAbove_iff, sum_const_zero, sum_add_distrib]
  congr 1
  rw [← card_lt_succAbove a]
  exact Equiv.sum_comp σ fun j => if a < a.succAbove j then 1 else 0

/-! ### The effect of an insertion on peaks and pinnacles -/

/-- Relabelling: make room for the value `a + 1`. -/
theorem letter_ins_zero (a : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) {i : ℕ} (h1 : 1 ≤ i)
    (h2 : i ≤ n) :
    letter (ins 0 a σ) (i + 1) = if letter σ i ≤ a then letter σ i else letter σ i + 1 := by
  have h : ins 0 a σ (Fin.succ ⟨i - 1, by omega⟩) = a.succAbove (σ ⟨i - 1, by omega⟩) := by
    rw [← ins_succAbove 0 a σ, Fin.succAbove_zero]
  have e : (⟨i + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.succ ⟨i - 1, by omega⟩ :=
    Fin.ext (by simp; omega)
  rw [letter_of _ (by omega) (by omega), letter_of σ h1 h2, e, h, Fin.succAbove]
  simp only [Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp <;> omega

theorem letter_ins_zero_one (a : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    letter (ins 0 a σ) 1 = a + 1 := by
  rw [letter_of _ le_rfl (by omega)]
  have : (⟨1 - 1, by omega⟩ : Fin (n + 1)) = 0 := rfl
  rw [this, ins_self]

theorem letter_ins_last (a : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) {i : ℕ} (h1 : 1 ≤ i)
    (h2 : i ≤ n) :
    letter (ins (Fin.last n) a σ) i =
      if letter σ i ≤ a then letter σ i else letter σ i + 1 := by
  have h : ins (Fin.last n) a σ (Fin.castSucc ⟨i - 1, by omega⟩) =
      a.succAbove (σ ⟨i - 1, by omega⟩) := by
    rw [← ins_succAbove (Fin.last n) a σ, Fin.succAbove_last]
  have e : (⟨i - 1, by omega⟩ : Fin (n + 1)) = Fin.castSucc ⟨i - 1, by omega⟩ := rfl
  rw [letter_of _ (by omega) (by omega), letter_of σ h1 h2, e, h, Fin.succAbove]
  simp only [Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp <;> omega

theorem letter_ins_last_last (a : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    letter (ins (Fin.last n) a σ) (n + 1) = a + 1 := by
  rw [letter_of _ (by omega) le_rfl]
  have : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := rfl
  rw [this, ins_self]

theorem mem_peakSet_ins_zero (a : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) {i : ℕ} (hi : 2 ≤ i) :
    i + 1 ∈ peakSet (ins 0 a σ) ↔ i ∈ peakSet σ := by
  rw [mem_peakSet, mem_peakSet]
  by_cases hn : i < n
  · have e : i + 1 - 1 = (i - 1) + 1 := by omega
    rw [e, letter_ins_zero a σ (by omega) (by omega), letter_ins_zero a σ (by omega) (by omega),
      letter_ins_zero a σ (i := i + 1) (by omega) (by omega)]
    split_ifs <;> omega
  · constructor <;> intro h <;> omega

theorem mem_peakSet_ins_last (a : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n) :
    i ∈ peakSet (ins (Fin.last n) a σ) ↔ i ∈ peakSet σ := by
  rw [mem_peakSet, mem_peakSet]
  by_cases h2 : 2 ≤ i
  · rw [letter_ins_last a σ (by omega) (by omega), letter_ins_last a σ (by omega) (by omega),
      letter_ins_last a σ (i := i + 1) (by omega) (by omega)]
    split_ifs <;> omega
  · constructor <;> intro h <;> omega

theorem qInt_eq_fin (n : ℕ) : qInt n = ∑ a : Fin n, X ^ (a : ℕ) :=
  (Fin.sum_univ_eq_sum_range (fun i => (X : ℕ[X]) ^ i) n).symm

theorem qInt_eq_fin_rev (n : ℕ) : qInt (n + 1) = ∑ a : Fin (n + 1), X ^ (n - (a : ℕ)) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (X : ℕ[X]) ^ (n - i)) (n + 1), qInt,
    ← sum_range_reflect]
  rfl

/-- Free first letter: the permutations of `n + 1` letters whose last `n` letters have peak set
`S` are those with peak set `S + 1` and those with 2 added to it. -/
theorem peakRow_first_letter {S : Finset ℕ} (h1 : 1 ∉ S) :
    peakRow (n + 1) (shiftSet S) + peakRow (n + 1) (insert 2 (shiftSet S)) =
      qInt (n + 1) * peakRow n S := by
  have key : ∀ (a : Fin (n + 1)) (σ : Equiv.Perm (Fin n)),
      ((if peakSet (ins 0 a σ) = shiftSet S then (X : ℕ[X]) ^ permLength (ins 0 a σ) else 0) +
        if peakSet (ins 0 a σ) = insert 2 (shiftSet S) then X ^ permLength (ins 0 a σ) else 0) =
      X ^ (a : ℕ) * if peakSet σ = S then X ^ permLength σ else 0 := by
    intro a σ
    have hmem : ∀ i, i + 1 ∈ shiftSet S ↔ i ∈ S := fun i => by simp [shiftSet]
    have h0 : 0 ∉ shiftSet S := by simp [shiftSet]
    have hb : ∀ i, 2 ≤ i → (i + 1 ∈ peakSet (ins 0 a σ) ↔ i ∈ peakSet σ) := fun i hi =>
      mem_peakSet_ins_zero a σ hi
    have hs : ∀ (m : ℕ) (w : Equiv.Perm (Fin m)) i, i ∈ peakSet w → 2 ≤ i := fun m w i hi =>
      (mem_peakSet.1 hi).2.1
    have h2 : 2 ∉ shiftSet S := fun h => h1 ((hmem 1).1 h)
    by_cases hσ : peakSet σ = S
    · by_cases hp : 2 ∈ peakSet (ins 0 a σ)
      · have e : peakSet (ins 0 a σ) = insert 2 (shiftSet S) := by
          ext i
          rcases i with _ | _ | _ | i
          · simp only [mem_insert, h0, or_false]
            exact ⟨fun h => absurd (hs _ _ _ h) (by omega), fun h => absurd h (by omega)⟩
          · simp only [mem_insert, zero_add]
            refine ⟨fun h => absurd (hs _ _ _ h) (by omega), fun h => ?_⟩
            rcases h with h | h
            · omega
            · have := hs _ σ 0 (hσ ▸ (hmem 0).1 h); omega
          · simp [hp]
          · rw [hb (i + 2) (by omega), mem_insert, hmem, hσ]
            simp
        have ne : peakSet (ins 0 a σ) ≠ shiftSet S := fun h => h2 (h ▸ hp)
        rw [ite_eq_right ne, ite_eq_left e, ite_eq_left hσ, zero_add, permLength_ins_zero, pow_add]
      · have e : peakSet (ins 0 a σ) = shiftSet S := by
          ext i
          rcases i with _ | _ | _ | i
          · exact ⟨fun h => absurd (hs _ _ _ h) (by omega), fun h => absurd h h0⟩
          · refine ⟨fun h => absurd (hs _ _ _ h) (by omega), fun h => ?_⟩
            have := hs _ σ 0 (hσ ▸ (hmem 0).1 h); omega
          · exact ⟨fun h => absurd h hp, fun h => absurd h h2⟩
          · rw [hb (i + 2) (by omega), hmem, hσ]
        have ne : peakSet (ins 0 a σ) ≠ insert 2 (shiftSet S) := fun h =>
          hp (h ▸ mem_insert_self _ _)
        rw [ite_eq_left e, ite_eq_right ne, ite_eq_left hσ, add_zero, permLength_ins_zero, pow_add]
    · have back : ∀ T, (∀ i, 2 ≤ i → (i + 1 ∈ T ↔ i ∈ S)) → (0 ∈ S → 1 ∈ T) →
          peakSet (ins 0 a σ) ≠ T := fun T hT hT0 h => hσ <| by
        ext i
        rcases i with _ | _ | i
        · refine ⟨fun h' => absurd (hs _ _ _ h') (by omega), fun h' => ?_⟩
          have := hs _ (ins 0 a σ) 1 (h ▸ hT0 h'); omega
        · exact ⟨fun h' => absurd (hs _ _ _ h') (by omega), fun h' => absurd h' h1⟩
        · rw [← hb (i + 2) (by omega), h, hT (i + 2) (by omega)]
      rw [ite_eq_right (back _ (fun i _ => hmem i) (hmem 0).2), ite_eq_right (back _ (fun i hi => by
        rw [mem_insert, hmem]; constructor
        · rintro (h | h)
          · omega
          · exact h
        · exact Or.inr) fun h => mem_insert_of_mem ((hmem 0).2 h)), ite_eq_right hσ]
      simp
  rw [peakRow, peakRow, ← sum_add_distrib, sum_ins_value 0, qInt_eq_fin, sum_mul, peakRow]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun σ _ => key a σ

/-- Free last letter: the permutations of `n + 1` letters whose first `n` letters have peak set
`S` are those with peak set `S` and those with `n` added to it. -/
theorem peakRow_last_letter {S : Finset ℕ} (hS : n ∉ S) :
    peakRow (n + 1) S + peakRow (n + 1) (insert n S) = qInt (n + 1) * peakRow n S := by
  have key : ∀ (a : Fin (n + 1)) (σ : Equiv.Perm (Fin n)),
      ((if peakSet (ins (Fin.last n) a σ) = S then
          (X : ℕ[X]) ^ permLength (ins (Fin.last n) a σ) else 0) +
        if peakSet (ins (Fin.last n) a σ) = insert n S then
          X ^ permLength (ins (Fin.last n) a σ) else 0) =
      X ^ (n - (a : ℕ)) * if peakSet σ = S then X ^ permLength σ else 0 := by
    intro a σ
    set w := ins (Fin.last n) a σ with hw
    have hb : ∀ i, i < n → (i ∈ peakSet w ↔ i ∈ peakSet σ) := fun i hi =>
      mem_peakSet_ins_last a σ hi
    have hs : ∀ (m : ℕ) (w : Equiv.Perm (Fin m)) i, i ∈ peakSet w → i < m := fun m w i hi =>
      (mem_peakSet.1 hi).1
    have hl : permLength w = (n - a) + permLength σ := permLength_ins_last a σ
    by_cases hσ : peakSet σ = S
    · by_cases hp : n ∈ peakSet w
      · have e : peakSet w = insert n S := by
          ext i
          rcases lt_trichotomy i n with h | rfl | h
          · rw [hb i h, hσ, mem_insert]; simp [h.ne]
          · simp [hp]
          · refine ⟨fun h' => absurd (hs _ _ _ h') (by omega), fun h' => ?_⟩
            rcases mem_insert.1 h' with h' | h'
            · omega
            · have := hs _ σ i (hσ ▸ h'); omega
        have ne : peakSet w ≠ S := fun h => hS (h ▸ hp)
        rw [ite_eq_right ne, ite_eq_left e, ite_eq_left hσ, zero_add, hl, pow_add]
      · have e : peakSet w = S := by
          ext i
          rcases lt_trichotomy i n with h | rfl | h
          · rw [hb i h, hσ]
          · exact ⟨fun h => absurd h hp, fun h => absurd h hS⟩
          · refine ⟨fun h' => absurd (hs _ _ _ h') (by omega), fun h' => ?_⟩
            have := hs _ σ i (hσ ▸ h'); omega
        have ne : peakSet w ≠ insert n S := fun h => hp (h ▸ mem_insert_self _ _)
        rw [ite_eq_left e, ite_eq_right ne, ite_eq_left hσ, add_zero, hl, pow_add]
    · have back : ∀ T, (∀ i, i ≠ n → (i ∈ T ↔ i ∈ S)) → peakSet w ≠ T := fun T hT h => hσ <| by
        ext i
        rcases lt_trichotomy i n with h' | rfl | h'
        · rw [← hb i h', h, hT i h'.ne]
        · exact ⟨fun h' => absurd (hs _ _ _ h') (by omega), fun h' => absurd h' hS⟩
        · refine ⟨fun h'' => absurd (hs _ _ _ h'') (by omega), fun h'' => ?_⟩
          have := hs _ w i (h ▸ (hT i h'.ne').2 h''); omega
      rw [ite_eq_right (back _ fun i _ => Iff.rfl), ite_eq_right (back _ fun i hi => by simp [hi]),
        ite_eq_right hσ]
      simp
  rw [peakRow, peakRow, ← sum_add_distrib, sum_ins_value (Fin.last n), qInt_eq_fin_rev, sum_mul,
    peakRow]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun σ _ => key a σ

theorem peakRow_adjacent {S : Finset ℕ} {i : ℕ} (h : i ∈ S) (h' : i + 1 ∈ S) :
    peakRow n S = 0 :=
  peakRow_eq_zero fun ⟨_, hw⟩ => not_adjacent_peaks (hw ▸ h) (hw ▸ h')

/-! ### Proposition 2 -/

/-- Proposition 2(a), with `n + 1` for the `n` of `docs/DETAILS.md`: if 2 is in `S` then
`K_(n+1)(S + 1) = [n+1] K_n(S)`. -/
theorem prop_2a {S : Finset ℕ} (h2 : 2 ∈ S) :
    peakRow (n + 1) (shiftSet S) = qInt (n + 1) * peakRow n S := by
  have h3 : 3 ∈ shiftSet S := mem_image.2 ⟨2, h2, rfl⟩
  by_cases h1 : 1 ∈ S
  · have h2' : 2 ∈ shiftSet S := mem_image.2 ⟨1, h1, rfl⟩
    rw [peakRow_adjacent h2' h3,
      peakRow_adjacent h1 h2, mul_zero]
  · rw [← peakRow_first_letter h1,
      peakRow_adjacent (mem_insert_self 2 _) (mem_insert_of_mem h3), add_zero]

/-- Proposition 2(b), with `n + 1` for the `n` of `docs/DETAILS.md`: if every element of `S` is at most
`n - 2` (in particular if `S` is empty) then
`K_(n+1)(S) + K_(n+1)(S with n added) = [n+1] K_n(S)`. -/
theorem prop_2b {S : Finset ℕ} (hS : ∀ s ∈ S, s + 2 ≤ n) :
    peakRow (n + 1) S + peakRow (n + 1) (insert n S) = qInt (n + 1) * peakRow n S :=
  peakRow_last_letter fun h => by have := hS n h; omega

/-- Proposition 2(c), with `n + 1` for the `n` of `docs/DETAILS.md`: the sum relation. -/
theorem prop_2c {S : Finset ℕ} (h2 : 2 ∈ S) (hS : ∀ s ∈ S, s + 2 ≤ n) :
    peakRow (n + 1) S + peakRow (n + 1) (insert n S) = peakRow (n + 1) (shiftSet S) := by
  rw [prop_2b hS, prop_2a h2]

/-- The sum relation at `n = 6`: the rows for `{2}` and `{2, 5}` add to the row for `{3}`. -/
theorem sum_relation_six : peakRow 6 {2} + peakRow 6 {2, 5} = peakRow 6 {3} := by
  have h := prop_2c (n := 5) (S := {2}) (by simp) (by simp)
  have e : (insert 5 {2} : Finset ℕ) = {2, 5} := by decide
  have e' : shiftSet {2} = {3} := by decide
  rwa [e, e'] at h

/-- The example under Proposition 2: `K_5({2}) + K_5({2, 4}) = K_5({3})`. -/
theorem sum_relation_five : peakRow 5 {2} + peakRow 5 {2, 4} = peakRow 5 {3} := by
  have h := prop_2c (n := 4) (S := {2}) (by simp) (by simp)
  have e : (insert 4 {2} : Finset ℕ) = {2, 4} := by decide
  have e' : shiftSet {2} = {3} := by decide
  rwa [e, e'] at h

/-! ### Proposition 5 -/

theorem letter_le_last (σ : Equiv.Perm (Fin n)) (i : ℕ) : letter σ i ≤ (Fin.last n : ℕ) := by
  simpa using letter_le σ i

theorem pinnacleSet_ins_zero_last (σ : Equiv.Perm (Fin n)) :
    pinnacleSet (ins 0 (Fin.last n) σ) = pinnacleSet σ := by
  have hl : ∀ i, 1 ≤ i → i ≤ n → letter (ins 0 (Fin.last n) σ) (i + 1) = letter σ i :=
    fun i h1 h2 => by rw [letter_ins_zero _ _ h1 h2, ite_eq_left (letter_le_last σ i)]
  have h1 := letter_ins_zero_one (Fin.last n) σ
  have hp : peakSet (ins 0 (Fin.last n) σ) = shiftSet (peakSet σ) := by
    ext i
    rcases i with _ | _ | _ | i
    · simp [mem_peakSet, shiftSet]
    · simp [mem_peakSet, shiftSet]
    · have hn : 2 ∉ peakSet (ins 0 (Fin.last n) σ) := fun h => by
        have h' := (mem_peakSet.1 h).2.2.1
        have hlt := (mem_peakSet.1 h).1
        rw [hl 1 le_rfl (by omega)] at h'
        have := letter_le σ 1
        simp only [Nat.add_one_sub_one, h1, Fin.val_last] at h'
        omega
      simp only [zero_add, Nat.reduceAdd, hn, false_iff]
      simp [shiftSet, mem_peakSet]
    · rw [mem_peakSet_ins_zero _ _ (by omega)]; simp [shiftSet]
  rw [pinnacleSet, hp, shiftSet, image_image, pinnacleSet]
  refine image_congr fun i hi => ?_
  have := mem_peakSet.1 hi
  exact hl i (by omega) (by omega)

theorem pinnacleSet_ins_last_last (σ : Equiv.Perm (Fin n)) :
    pinnacleSet (ins (Fin.last n) (Fin.last n) σ) = pinnacleSet σ := by
  have hl : ∀ i, 1 ≤ i → i ≤ n → letter (ins (Fin.last n) (Fin.last n) σ) i = letter σ i :=
    fun i h1 h2 => by rw [letter_ins_last _ _ h1 h2, ite_eq_left (letter_le_last σ i)]
  have hp : peakSet (ins (Fin.last n) (Fin.last n) σ) = peakSet σ := by
    ext i
    rcases lt_trichotomy i n with h | rfl | h
    · exact mem_peakSet_ins_last _ _ h
    · constructor <;> intro h
      · have h' := (mem_peakSet.1 h).2.2.2
        have h2 := (mem_peakSet.1 h).2.1
        rw [letter_ins_last_last, hl i (by omega) le_rfl] at h'
        have := letter_le σ i
        simp only [Fin.val_last] at h'
        omega
      · exact absurd (mem_peakSet.1 h).1 (by omega)
    · constructor <;> intro h' <;> have := (mem_peakSet.1 h').1 <;> omega
  rw [pinnacleSet, hp, pinnacleSet]
  refine image_congr fun i hi => ?_
  have := mem_peakSet.1 hi
  exact hl i (by omega) (by omega)

/-- The largest letter is a pinnacle whenever it is at an interior position. -/
theorem last_mem_pinnacleSet {p : Fin (n + 1)} (h0 : p ≠ 0) (h1 : p ≠ Fin.last n)
    (σ : Equiv.Perm (Fin n)) : n + 1 ∈ pinnacleSet (ins p (Fin.last n) σ) := by
  set w := ins p (Fin.last n) σ with hw
  have hp0 : (p : ℕ) ≠ 0 := fun h => h0 (Fin.ext h)
  have hp1 : (p : ℕ) ≠ n := fun h => h1 (Fin.ext h)
  have hlt := p.isLt
  have hp : letter w (p + 1) = n + 1 := by rw [letter_succ, hw, ins_self]; rfl
  have other : ∀ q : Fin (n + 1), q ≠ p → letter w (q + 1) < n + 1 := fun q hq => by
    rw [letter_succ]
    have : w q ≠ Fin.last n := fun h => hq (w.injective (by rw [h, hw, ins_self]))
    have : (w q : ℕ) ≠ n := fun h => this (Fin.ext h)
    omega
  refine mem_image.2 ⟨p + 1, mem_peakSet.2 ⟨by omega, by omega, ?_, ?_⟩, hp⟩
  · have := other ⟨p - 1, by omega⟩ (fun h => by have := congrArg Fin.val h; simp at this; omega)
    rw [hp]
    have e : (p : ℕ) + 1 - 1 = p - 1 + 1 := by omega
    rw [e]; exact this
  · have := other ⟨p + 1, by omega⟩ (fun h => by have := congrArg Fin.val h; simp at this)
    rw [hp]; exact this

/-- Proposition 5, with `n + 1` for the `n` of `docs/DETAILS.md`. The condition `1 ≤ n` is needed: for a
single letter the two places for the largest letter coincide. -/
theorem prop_5 {P : Finset ℕ} (hn : 1 ≤ n) (hP : n + 1 ∉ P) :
    pinnacleRow (n + 1) P = (1 + X ^ n) * pinnacleRow n P := by
  have hne : (0 : Fin (n + 1)) ≠ Fin.last n := fun h => by
    have := congrArg Fin.val h; simp at this; omega
  rw [pinnacleRow, sum_ins_position (Fin.last n),
    Finset.sum_eq_add (0 : Fin (n + 1)) (Fin.last n) hne ?_ (by simp) (by simp)]
  · simp only [pinnacleSet_ins_zero_last, pinnacleSet_ins_last_last, permLength_ins_zero,
      permLength_ins_last, Fin.val_last, Nat.sub_self, zero_add]
    rw [pinnacleRow, add_mul, one_mul, add_comm, mul_sum]
    congr 1
    refine sum_congr rfl fun σ _ => ?_
    split_ifs <;> simp [pow_add]
  · rintro p - ⟨h0, h1⟩
    refine sum_eq_zero fun σ _ => ite_eq_right fun h => hP ?_
    rw [← h]; exact last_mem_pinnacleSet h0 h1 σ

/-- Proposition 5, second part: if every element of `P` is at most `m`, and `1 ≤ m ≤ n`, then
`Q_n(P)` is `Q_m(P)` times the product of `1 + q^k` for `k = m, ..., n - 1`. -/
theorem prop_5_product {P : Finset ℕ} {m : ℕ} (hm : 1 ≤ m) (hP : ∀ p ∈ P, p ≤ m) (hn : m ≤ n) :
    pinnacleRow n P = pinnacleRow m P * ∏ k ∈ Ico m n, (1 + X ^ k) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [prop_5 (by omega) (fun h => by have := hP _ h; omega), ih, prod_Ico_succ_top hmn]
    ring

/-- The number of permutations with pinnacle set `P`. -/
theorem eval_pinnacleRow (n : ℕ) (P : Finset ℕ) :
    (pinnacleRow n P).eval 1 = #{w : Equiv.Perm (Fin n) | pinnacleSet w = P} := by
  rw [pinnacleRow, eval_finsetSum, card_filter]
  exact sum_congr rfl fun w _ => by split_ifs <;> simp

/-- The case `q = 1`: `|Pin(P; n)| = 2^(n-m) |Pin(P; m)|`. -/
theorem prop_5_count {P : Finset ℕ} {m : ℕ} (hm : 1 ≤ m) (hP : ∀ p ∈ P, p ≤ m) (hn : m ≤ n) :
    #{w : Equiv.Perm (Fin n) | pinnacleSet w = P} =
      2 ^ (n - m) * #{w : Equiv.Perm (Fin m) | pinnacleSet w = P} := by
  rw [← eval_pinnacleRow, ← eval_pinnacleRow, prop_5_product hm hP hn, eval_mul, eval_prod,
    mul_comm]
  simp [one_add_one_eq_two]

/-! ### Proposition 4 -/

theorem peakRow_empty_eq (n : ℕ) : peakRow n ∅ = pinnacleRow n ∅ := by
  simp only [peakRow, pinnacleRow, pinnacleSet, image_eq_empty]

theorem permLength_one_letter (w : Equiv.Perm (Fin 1)) : permLength w = 0 := by
  rw [Subsingleton.elim w 1]; decide

theorem pinnacleRow_one : pinnacleRow 1 ∅ = 1 := by
  have h : ∀ w : Equiv.Perm (Fin 1), pinnacleSet w = ∅ := by decide
  simp [pinnacleRow, h, permLength_one_letter]

/-- Proposition 4, second bullet: `K_n(empty set)` is the product of `1 + q^k` for
`k = 1, ..., n - 1`. -/
theorem prop_4_empty (hn : 1 ≤ n) : peakRow n ∅ = ∏ k ∈ Ico 1 n, (1 + X ^ k) := by
  rw [peakRow_empty_eq, prop_5_product le_rfl (by simp) hn, pinnacleRow_one, one_mul]

theorem qInt_succ (n : ℕ) : qInt (n + 1) = 1 + X * qInt n := by
  rw [qInt, sum_range_succ', qInt, mul_sum, add_comm]
  simp [pow_succ']

/-- Proposition 4, third bullet, with `n + 3` for the `n` of `docs/DETAILS.md`:
`K_(n+3)({2}) = q [n+1]` times the product of `1 + q^k` for `k = 1, ..., n + 1`. The proof does not
use palindromicity. -/
theorem prop_4_two (n : ℕ) :
    peakRow (n + 3) {2} = X * qInt (n + 1) * ∏ k ∈ Ico 1 (n + 2), (1 + X ^ k) := by
  have h := peakRow_first_letter (n := n + 2) (S := ∅) (by simp)
  have e : shiftSet ∅ = ∅ := rfl
  have e' : (insert 2 ∅ : Finset ℕ) = {2} := rfl
  rw [e, e', prop_4_empty (by omega), prop_4_empty (by omega),
    prod_Ico_succ_top (by omega : 1 ≤ n + 2)] at h
  have q : qInt (n + 2 + 1) = 1 + X * qInt (n + 1) + X ^ (n + 2) := by
    rw [qInt, sum_range_succ]
    congr 1
    exact qInt_succ (n + 1)
  rw [q] at h
  refine add_left_cancel (h.trans ?_)
  ring

/-- Proposition 4, last bullet, with `n + 3` for the `n` of `docs/DETAILS.md` and without subtraction:
`K_(n+3)({2}) = K_(n+2)({2}) + q^(n+1) [n+2]` times the product of `1 + q^k`, `k = 1, ..., n`. -/
theorem prop_4_two_difference (n : ℕ) :
    peakRow (n + 3) {2} =
      peakRow (n + 2) {2} + X ^ (n + 1) * qInt (n + 2) * ∏ k ∈ Ico 1 (n + 1), (1 + X ^ k) := by
  rw [prop_4_two]
  rcases n with _ | n
  · have : peakRow 2 {2} = 0 := peakRow_eq_zero fun ⟨w, hw⟩ => by
      have := (mem_peakSet.1 (hw ▸ mem_singleton_self 2 : 2 ∈ peakSet w)).1
      omega
    simp only [zero_add, this, qInt_succ, prod_Ico_succ_top (le_refl 1), Ico_self, prod_empty]
    simp [qInt]
  · rw [prop_4_two, prod_Ico_succ_top (by omega : 1 ≤ n + 1 + 1)]
    have h1 : qInt (n + 1 + 1) = qInt (n + 1) + X ^ (n + 1) := by rw [qInt, sum_range_succ]; rfl
    rw [qInt_succ (n + 1 + 1), h1]
    ring

/-- Proposition 4, first bullet, with `n + 1` for the `n` of `docs/DETAILS.md`: if the largest element of
`S` is `n - 1` then `K_(n+1)(S) = [n+1] K_n(S)`. The proof does not use palindromicity. -/
theorem prop_4_top {S : Finset ℕ} (h : n - 1 ∈ S) (hS : ∀ s ∈ S, s < n) :
    peakRow (n + 1) S = qInt (n + 1) * peakRow n S := by
  have hn := hS _ h
  rw [← peakRow_last_letter (fun h' => (hS n h').false),
    peakRow_adjacent (mem_insert_of_mem h) (i := n - 1), add_zero]
  rw [Nat.sub_add_cancel (by omega)]
  exact mem_insert_self _ _

/-- Proposition 4, first bullet: the difference is `K_n(S)` times `[n]`, moved one place. -/
theorem prop_4_top_difference {S : Finset ℕ} (h : n - 1 ∈ S) (hS : ∀ s ∈ S, s < n) :
    peakRow (n + 1) S = peakRow n S + X * (qInt n * peakRow n S) := by
  rw [prop_4_top h hS, qInt_succ]; ring

end SymmetricGroups
