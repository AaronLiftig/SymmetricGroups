import Mathlib.Data.Fin.Tuple.Sort
import SymmetricGroups.Symmetry

/-!
# Proposition 6: a sum relation for every peak set

Cut a permutation after its first `k` letters. Rearranging those letters does not change what comes
behind, and the inversions add up. So the row of a front condition on the first `k` letters together
with "no peak behind position `k + 1`" is proportional to the row of the front condition on `k`
letters (`cut`). When `k - 1` is a peak of the front, the letter after it is free, and comparing the
cuts at `k` and `k + 1` gives `prop_6`, of which `prop_6_two` is the case `R = {2}`.
-/

namespace SymmetricGroups

open Polynomial Finset

variable {n k m : ℕ}

/-! ### Rearranging the first `k` letters -/

/-- `τ` acting on the first `k` positions, the others fixed. -/
def frontPerm (m : ℕ) (τ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + m)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr τ (Equiv.refl (Fin m)))

@[simp] theorem frontPerm_castAdd (τ : Equiv.Perm (Fin k)) (i : Fin k) :
    frontPerm m τ (Fin.castAdd m i) = Fin.castAdd m (τ i) := by
  simp [frontPerm, Equiv.permCongr_apply]

@[simp] theorem frontPerm_natAdd (τ : Equiv.Perm (Fin k)) (j : Fin m) :
    frontPerm m τ (Fin.natAdd k j) = Fin.natAdd k j := by
  simp [frontPerm, Equiv.permCongr_apply]

/-- The first `k` letters are in increasing order. -/
def FrontSorted (w : Equiv.Perm (Fin (k + m))) : Prop :=
  StrictMono fun i : Fin k => w (Fin.castAdd m i)

noncomputable instance : DecidablePred (FrontSorted (k := k) (m := m)) := fun _ =>
  Classical.propDecidable _

/-- Every permutation arises once by sorting its first `k` letters and rearranging them. -/
theorem front_bijective : Function.Bijective
    fun x : {w : Equiv.Perm (Fin (k + m)) // FrontSorted w} × Equiv.Perm (Fin k) =>
      (frontPerm m x.2).trans x.1.1 := by
  constructor
  · rintro ⟨⟨w, hw⟩, τ⟩ ⟨⟨w', hw'⟩, τ'⟩ h
    have hf : ∀ i, w (Fin.castAdd m (τ i)) = w' (Fin.castAdd m (τ' i)) := fun i => by
      simpa using congrArg (· (Fin.castAdd m i)) h
    have hb : ∀ j, w (Fin.natAdd k j) = w' (Fin.natAdd k j) := fun j => by
      simpa using congrArg (· (Fin.natAdd k j)) h
    have hr : (fun i : Fin k => w (Fin.castAdd m i)) = fun i => w' (Fin.castAdd m i) := by
      refine (StrictMono.range_inj_of_wellFoundedLT hw hw').1 ?_
      rw [← τ.surjective.range_comp fun i : Fin k => w (Fin.castAdd m i),
        ← τ'.surjective.range_comp fun i : Fin k => w' (Fin.castAdd m i)]
      exact congrArg Set.range (_root_.funext hf)
    have e : w = w' := by
      ext i
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · exact congrArg Fin.val (congrFun hr i)
      · exact congrArg Fin.val (hb j)
    subst e
    have e' : τ = τ' := Equiv.ext fun i => hw.injective (hf i)
    subst e'
    rfl
  · intro w
    set f : Fin k → Fin (k + m) := fun i => w (Fin.castAdd m i) with hf
    have hinj : Function.Injective f := fun a b h => Fin.castAdd_injective k m (w.injective h)
    refine ⟨⟨⟨(frontPerm m (Tuple.sort f)).trans w, ?_⟩, (Tuple.sort f).symm⟩, ?_⟩
    · have h := (Tuple.monotone_sort f).strictMono_of_injective
        (hinj.comp (Tuple.sort f).injective)
      intro a b hab
      simpa [hf] using h hab
    · refine Equiv.ext fun i => ?_
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp

/-- Rearranging sorted front letters by `τ` adds the inversions of `τ`. -/
theorem permLength_front {w : Equiv.Perm (Fin (k + m))} (hw : FrontSorted w)
    (τ : Equiv.Perm (Fin k)) :
    permLength ((frontPerm m τ).trans w) = permLength w + permLength τ := by
  have hlt : ∀ a b : Fin k, w (Fin.castAdd m a) < w (Fin.castAdd m b) ↔ a < b :=
    fun a b => hw.lt_iff_lt
  have h1 : ∀ (i : Fin k) (j : Fin m), Fin.castAdd m i < Fin.natAdd k j := fun i j => by
    rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
  have h2 : ∀ a b : Fin k, Fin.castAdd m a < Fin.castAdd m b ↔ a < b := fun a b => Iff.rfl
  have h3 : ∀ a b : Fin k, ¬ (a < b ∧ b < a) := fun a b h => h.1.not_gt h.2
  rw [permLength_eq_sum, permLength_eq_sum, permLength_eq_sum]
  simp only [Fin.sum_univ_add, Equiv.trans_apply, frontPerm_castAdd, frontPerm_natAdd, hlt, h1, h2,
    h3, (h1 _ _).not_gt, true_and, false_and, ite_false, sum_const_zero, zero_add, sum_add_distrib]
  rw [Equiv.sum_comp τ fun i => ∑ j : Fin m,
    if w (Fin.natAdd k j) < w (Fin.castAdd m i) then 1 else 0]
  ring

theorem letter_front (w : Equiv.Perm (Fin (k + m))) (τ : Equiv.Perm (Fin k)) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ k) : letter ((frontPerm m τ).trans w) i =
      (w (Fin.castAdd m (τ ⟨i - 1, by omega⟩)) : ℕ) + 1 := by
  rw [letter_of _ h1 (by omega)]
  have e : (⟨i - 1, by omega⟩ : Fin (k + m)) = Fin.castAdd m ⟨i - 1, by omega⟩ := rfl
  rw [e, Equiv.trans_apply, frontPerm_castAdd]

theorem letter_behind (w : Equiv.Perm (Fin (k + m))) (τ : Equiv.Perm (Fin k)) {i : ℕ}
    (h1 : k < i) : letter ((frontPerm m τ).trans w) i = letter w i := by
  by_cases h2 : i ≤ k + m
  · rw [letter_of _ (by omega) h2, letter_of _ (by omega) h2]
    have e : (⟨i - 1, by omega⟩ : Fin (k + m)) = Fin.natAdd k ⟨i - 1 - k, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [e, Equiv.trans_apply, frontPerm_natAdd]
  · rw [letter, letter, dite_eq_right (by omega), dite_eq_right (by omega)]

/-- Peaks inside the front are the peaks of `τ`. -/
theorem mem_peakSet_front {w : Equiv.Perm (Fin (k + m))} (hw : FrontSorted w)
    (τ : Equiv.Perm (Fin k)) {i : ℕ} (hi : i < k) :
    i ∈ peakSet ((frontPerm m τ).trans w) ↔ i ∈ peakSet τ := by
  rw [mem_peakSet, mem_peakSet]
  by_cases h2 : 2 ≤ i
  · have key : ∀ a b, 1 ≤ a → a ≤ k → 1 ≤ b → b ≤ k →
        (letter ((frontPerm m τ).trans w) a < letter ((frontPerm m τ).trans w) b ↔
          letter τ a < letter τ b) := fun a b ha ha' hb hb' => by
      rw [letter_front w τ ha ha', letter_front w τ hb hb', letter_of τ ha ha',
        letter_of τ hb hb', Nat.add_lt_add_iff_right, Nat.add_lt_add_iff_right, ← Fin.lt_def,
        ← Fin.lt_def]
      exact hw.lt_iff_lt
    rw [key _ _ (by omega) (by omega) (by omega) (by omega),
      key _ _ (by omega) (by omega) (by omega) (by omega)]
    constructor <;> rintro ⟨-, h⟩ <;> exact ⟨by omega, h⟩
  · constructor <;> intro h <;> omega

/-- No peak behind position `k + 1`: the letters behind position `k` rise and fall without a peak
of their own. -/
def NoPeakBehind (k : ℕ) (w : Equiv.Perm (Fin n)) : Prop := ∀ i ∈ peakSet w, i ≤ k + 1

instance (k : ℕ) (w : Equiv.Perm (Fin n)) : Decidable (NoPeakBehind k w) :=
  inferInstanceAs (Decidable (∀ i ∈ peakSet w, i ≤ k + 1))

theorem noPeakBehind_front (w : Equiv.Perm (Fin (k + m))) (τ : Equiv.Perm (Fin k)) :
    NoPeakBehind k ((frontPerm m τ).trans w) ↔ NoPeakBehind k w := by
  refine forall_congr' fun i => ?_
  by_cases hi : i ≤ k + 1
  · simp [hi]
  · rw [mem_peakSet, mem_peakSet, letter_behind w τ (by omega), letter_behind w τ (by omega),
      letter_behind w τ (by omega)]

/-! ### The cut -/

/-- The row of all permutations with no peak behind position `k + 1`. -/
noncomputable def behindRow (n k : ℕ) : ℕ[X] :=
  ∑ w : Equiv.Perm (Fin n), if NoPeakBehind k w then X ^ permLength w else 0

/-- The same with the peaks at positions below `k` prescribed: they are the elements of `R`. -/
noncomputable def cutRow (n k : ℕ) (R : Finset ℕ) : ℕ[X] :=
  ∑ w : Equiv.Perm (Fin n),
    if (∀ i < k, i ∈ peakSet w ↔ i ∈ R) ∧ NoPeakBehind k w then X ^ permLength w else 0

/-- The row of all permutations of `k` letters. -/
noncomputable def allRow (k : ℕ) : ℕ[X] := ∑ w : Equiv.Perm (Fin k), X ^ permLength w

/-- Sums over permutations split into a sorted front and its rearrangement. -/
theorem sum_front (f : Equiv.Perm (Fin (k + m)) → ℕ[X]) :
    ∑ w, f w = ∑ w : {w : Equiv.Perm (Fin (k + m)) // FrontSorted w}, ∑ τ : Equiv.Perm (Fin k),
      f ((frontPerm m τ).trans w.1) := by
  rw [← Fintype.sum_prod_type']
  exact (Function.Bijective.sum_comp front_bijective f).symm

/-- The cut: a prescribed front takes its proportional share of the permutations without a peak
behind. -/
theorem cut {R : Finset ℕ} (hR : ∀ r ∈ R, r < k) :
    cutRow (k + m) k R * allRow k = behindRow (k + m) k * peakRow k R := by
  set C : ℕ[X] := ∑ w : {w : Equiv.Perm (Fin (k + m)) // FrontSorted w},
    if NoPeakBehind k w.1 then X ^ permLength w.1 else 0 with hC
  have h1 : behindRow (k + m) k = C * allRow k := by
    rw [behindRow, sum_front, hC, sum_mul]
    refine sum_congr rfl fun w _ => ?_
    rw [allRow, mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    simp only [noPeakBehind_front, permLength_front w.2, pow_add, ite_mul, zero_mul]
  have h2 : cutRow (k + m) k R = C * peakRow k R := by
    rw [cutRow, sum_front, hC, sum_mul]
    refine sum_congr rfl fun w _ => ?_
    rw [peakRow, mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    have e : (∀ i < k, i ∈ peakSet ((frontPerm m τ).trans w.1) ↔ i ∈ R) ↔ peakSet τ = R := by
      constructor
      · intro h
        ext i
        by_cases hi : i < k
        · rw [← mem_peakSet_front w.2 τ hi, h i hi]
        · exact ⟨fun h' => absurd (mem_peakSet.1 h').1 hi, fun h' => absurd (hR i h') hi⟩
      · rintro rfl i hi
        exact mem_peakSet_front w.2 τ hi
    simp only [noPeakBehind_front, permLength_front w.2, pow_add, e]
    by_cases ha : peakSet τ = R <;> by_cases hb : NoPeakBehind k w.1 <;> simp [ha, hb]
  rw [h1, h2]; ring

/-- A free first letter in front of the cut. -/
theorem behindRow_succ (n k : ℕ) : behindRow (n + 1) (k + 1) = qInt (n + 1) * behindRow n k := by
  rw [behindRow, sum_ins_value 0, qInt_eq_fin, sum_mul, behindRow]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  have e : NoPeakBehind (k + 1) (ins 0 a σ) ↔ NoPeakBehind k σ := by
    constructor
    · intro h i hi
      have := h (i + 1) ((mem_peakSet_ins_zero a σ (mem_peakSet.1 hi).2.1).2 hi)
      omega
    · intro h i hi
      by_cases h3 : 3 ≤ i
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have := h j ((mem_peakSet_ins_zero a σ (by omega)).1 hi)
        omega
      · omega
  simp only [e, permLength_ins_zero, pow_add, mul_ite, mul_zero]

theorem allRow_succ (k : ℕ) : allRow (k + 1) = qInt (k + 1) * allRow k := by
  rw [allRow, sum_ins_value 0, qInt_eq_fin, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [allRow, mul_sum]
  exact sum_congr rfl fun σ _ => by rw [permLength_ins_zero, pow_add]

theorem allRow_ne_zero (k : ℕ) : allRow k ≠ 0 := fun h => by
  have h1 := congrArg (eval 1) h
  simp [allRow, eval_finsetSum, Fintype.card_perm, Nat.factorial_ne_zero] at h1

/-- The cut row is the sum of the rows of `R`, `R` with `k`, and `R` with `k + 1`. -/
theorem cutRow_eq {R : Finset ℕ} (hR : ∀ r ∈ R, r < k) :
    cutRow n k R = peakRow n R + peakRow n (insert k R) + peakRow n (insert (k + 1) R) := by
  have hk : k ∉ R := fun h => (hR k h).false
  have hk1 : k + 1 ∉ R := fun h => by have := hR _ h; omega
  rw [cutRow, peakRow, peakRow, peakRow, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  have n1 : R ≠ insert k R := fun h => hk (h ▸ mem_insert_self _ _)
  have n2 : R ≠ insert (k + 1) R := fun h => hk1 (h ▸ mem_insert_self _ _)
  have n3 : insert k R ≠ insert (k + 1) R := fun h => by
    have : k ∈ insert (k + 1) R := h ▸ mem_insert_self _ _
    simp [hk] at this
  by_cases hc : (∀ i < k, i ∈ peakSet w ↔ i ∈ R) ∧ NoPeakBehind k w
  · rw [ite_eq_left hc]
    obtain ⟨h1, h2⟩ := hc
    have ext' : ∀ T : Finset ℕ, (∀ i < k, i ∈ T ↔ i ∈ R) → (∀ i ∈ T, i ≤ k + 1) →
        (k ∈ peakSet w ↔ k ∈ T) → (k + 1 ∈ peakSet w ↔ k + 1 ∈ T) → peakSet w = T := by
      intro T a b c d
      ext i
      rcases lt_trichotomy i k with h | rfl | h
      · rw [h1 i h, a i h]
      · exact c
      · by_cases h' : i = k + 1
        · subst h'; exact d
        · exact ⟨fun x => by have := h2 i x; omega, fun x => by have := b i x; omega⟩
    by_cases p : k ∈ peakSet w
    · have p' := not_adjacent_peaks p
      have e : peakSet w = insert k R := ext' _ (fun i hi => by simp [hi.ne])
        (fun i hi => by
          rcases mem_insert.1 hi with h | h
          · omega
          · have := hR i h; omega) (by simp [p]) (by simp [p', hk1])
      rw [e, ite_eq_right n1.symm, ite_eq_left rfl, ite_eq_right n3]; simp
    · by_cases p' : k + 1 ∈ peakSet w
      · have e : peakSet w = insert (k + 1) R :=
          ext' _ (fun i hi => mem_insert.trans (or_iff_right (by omega)))
            (fun i hi => by
              rcases mem_insert.1 hi with h | h
              · omega
              · have := hR i h; omega) (by simp [p, hk]) (by simp [p'])
        rw [e, ite_eq_right n2.symm, ite_eq_right n3.symm, ite_eq_left rfl]; simp
      · have e : peakSet w = R := ext' _ (fun _ _ => Iff.rfl)
          (fun i hi => by have := hR i hi; omega) (by simp [p, hk]) (by simp [p', hk1])
        rw [e, ite_eq_left rfl, ite_eq_right n1, ite_eq_right n2]; simp
  · rw [ite_eq_right hc]
    have no : ∀ T : Finset ℕ, (∀ i < k, i ∈ T ↔ i ∈ R) → (∀ i ∈ T, i ≤ k + 1) →
        peakSet w ≠ T := fun T a b h => hc ⟨fun i hi => by rw [h, a i hi], fun i hi => b i (h ▸ hi)⟩
    rw [ite_eq_right (no R (fun _ _ => Iff.rfl) fun i hi => by have := hR i hi; omega),
      ite_eq_right (no _ (fun i hi => by simp [hi.ne]) fun i hi => by
        rcases mem_insert.1 hi with h | h
        · omega
        · have := hR i h; omega),
      ite_eq_right (no _ (fun i hi => mem_insert.trans (or_iff_right (by omega))) fun i hi => by
        rcases mem_insert.1 hi with h | h
        · omega
        · have := hR i h; omega)]
    simp

/-! ### The identity -/

/-- Moving the cut: if `k - 1` is the largest element of `R`, the letter after the front is free. -/
theorem cutRow_succ {R : Finset ℕ} (h : k - 1 ∈ R) (hR : ∀ r ∈ R, r < k) (hn : k ≤ n) :
    cutRow (n + 1) (k + 1) R = qInt (n + 1) * cutRow n k R := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 := cut (m := m) hR
  have h2 := cut (k := k + 1) (m := m) (R := R) fun r hr => (hR r hr).trans (Nat.lt_succ_self k)
  have e : k + 1 + m = k + m + 1 := by omega
  rw [e, behindRow_succ, prop_4_top h hR, allRow_succ] at h2
  refine mul_right_cancel₀ (allRow_succ k ▸ allRow_ne_zero (k + 1)) (h2.trans ?_)
  calc _ = qInt (k + m + 1) * qInt (k + 1) * (behindRow (k + m) k * peakRow k R) := by ring
    _ = _ := by rw [← h1]; ring

/-- Proposition 6: a sum relation for every peak set `R` with largest element `r`, with `n + 1` letters: if
`r + 4 ≤ n` then the rows of `R` with `n` added and of `R` with `r + 2` and `n` added add up to the
row of `R` with `r + 3` added. The case `R = {2}` is `prop_6_two`. -/
theorem prop_6 {R : Finset ℕ} {r : ℕ} (hr : r ∈ R) (hR : ∀ s ∈ R, s ≤ r)
    (hn : r + 4 ≤ n) :
    peakRow (n + 1) (insert n R) + peakRow (n + 1) (insert n (insert (r + 2) R)) =
      peakRow (n + 1) (insert (r + 3) R) := by
  have hR' : ∀ s ∈ R, s < r + 1 := fun s hs => Nat.lt_succ_of_le (hR s hs)
  have h := cutRow_succ (k := r + 1) (n := n) (by simpa using hr) hR' (by omega)
  rw [cutRow_eq hR', cutRow_eq fun s hs => (hR' s hs).trans (Nat.lt_succ_self _),
    peakRow_adjacent (S := insert (r + 1) R) (mem_insert_of_mem hr) (mem_insert_self _ _),
    add_zero] at h
  have b1 := prop_2b (n := n) (S := R) fun s hs => by have := hR s hs; omega
  have b2 := prop_2b (n := n) (S := insert (r + 2) R) fun s hs => by
    rcases mem_insert.1 hs with h | h
    · omega
    · have := hR s h; omega
  have h' : peakRow (n + 1) R + peakRow (n + 1) (insert (r + 2) R) +
      peakRow (n + 1) (insert (r + 3) R) =
      qInt (n + 1) * (peakRow n R + peakRow n (insert (r + 2) R)) := h
  rw [mul_add, ← b1, ← b2] at h'
  refine (add_left_cancel (a := peakRow (n + 1) R + peakRow (n + 1) (insert (r + 2) R))
    (h'.trans ?_)).symm
  ring

/-- Proposition 6 for `R = {2}`, for every `n ≥ 7`. -/
theorem prop_6_two (n : ℕ) (hn : 7 ≤ n) :
    peakRow n {2, n - 1} + peakRow n {2, 4, n - 1} = peakRow n {2, 5} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := prop_6 (n := m + 6) (R := {2}) (r := 2) (by simp) (by simp) (by omega)
  have e : 7 + m = m + 6 + 1 := by omega
  have e1 : ({2, m + 6} : Finset ℕ) = insert (m + 6) {2} := pair_comm _ _
  have e2 : ({2, 4, m + 6} : Finset ℕ) = insert (m + 6) (insert (2 + 2) {2}) := by
    ext i; simp only [mem_insert, mem_singleton]; omega
  have e3 : ({2, 5} : Finset ℕ) = insert (2 + 3) {2} := pair_comm _ _
  rw [e, Nat.add_sub_cancel, e1, e2, e3]
  exact h

/-- The third remaining colored triple as it comes from Proposition 2(a), before reversal:
`K_8({3, 7}) + K_8({3, 5, 7}) = K_8({3, 6})`. -/
theorem shifted_triple_eight : peakRow 8 {3, 7} + peakRow 8 {3, 5, 7} = peakRow 8 {3, 6} := by
  have a : ({3, 7} : Finset ℕ) = shiftSet {2, 6} := by decide
  have b : ({3, 5, 7} : Finset ℕ) = shiftSet {2, 4, 6} := by decide
  have c : ({3, 6} : Finset ℕ) = shiftSet {2, 5} := by decide
  rw [a, b, c, prop_2a (n := 7) (by simp), prop_2a (n := 7) (by simp), prop_2a (n := 7) (by simp),
    ← mul_add]
  exact congrArg _ (prop_6_two 7 le_rfl)

/-- The third remaining colored triple as `docs/DETAILS.md` writes it, from the theorem of Gaetz
and Gao, which is used to reverse two of the sets. -/
theorem third_triple (hG : GaetzGao) :
    peakRow 8 {2, 6} + peakRow 8 {2, 4, 6} = peakRow 8 {3, 6} := by
  have a : ({2, 6} : Finset ℕ) = mirrorSet 8 {3, 7} := by decide
  have b : ({2, 4, 6} : Finset ℕ) = mirrorSet 8 {3, 5, 7} := by decide
  rw [a, b, peakRow_mirror hG (by decide), peakRow_mirror hG (by decide), shifted_triple_eight]

end SymmetricGroups
