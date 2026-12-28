import Basis.Asm.AssignSpec
import Basis.Patch

/-! # Final assembly, part 1 (b1): chunks, the point set, coverage of demanded sums. -/

namespace Basis
open Classical

namespace CovSys
variable (S : CovSys)

/-- chunk structure as recorded in `Asg.Desc` -/
structure Chunked : Prop where
  nch_pos : ∀ x, 0 < S.nch x
  first : ∀ x (i : Fin (S.nch x)), (i : ℕ) = 0 → S.chlo x i = S.lo x
  last : ∀ x (i : Fin (S.nch x)), (i : ℕ) + 1 = S.nch x → S.chhi x i = S.hi x
  next : ∀ x (i j : Fin (S.nch x)), (j : ℕ) = i + 1 → S.chhi x i = S.chlo x j
  lt : ∀ x (i : Fin (S.nch x)), S.chlo x i < S.chhi x i

variable {S}

lemma Chunked.lo_le (h : S.Chunked) (x : ℕ) : ∀ (m : ℕ) (hm : m < S.nch x),
    S.lo x ≤ S.chlo x ⟨m, hm⟩ := by
  intro m
  induction m with
  | zero => intro hm; rw [h.first x ⟨0, hm⟩ rfl]
  | succ m ih =>
    intro hm
    have h1 := ih (by omega)
    have h2 := h.lt x ⟨m, by omega⟩
    rw [← h.next x ⟨m, by omega⟩ ⟨m + 1, hm⟩ rfl]
    linarith

lemma Chunked.hi_le (h : S.Chunked) (x : ℕ) : ∀ (m : ℕ) (hm : m < S.nch x),
    S.chhi x ⟨S.nch x - 1 - m, by omega⟩ ≤ S.hi x := by
  intro m
  induction m with
  | zero => intro hm; rw [h.last x _ (by simp; omega)]
  | succ m ih =>
    intro hm
    have h1 := ih (by omega)
    have h2 := h.lt x ⟨S.nch x - 1 - m, by omega⟩
    rw [h.next x ⟨S.nch x - 1 - (m + 1), by omega⟩ ⟨S.nch x - 1 - m, by omega⟩ (by simp; omega)]
    linarith

lemma Chunked.chhi_le (h : S.Chunked) (x : ℕ) (i : Fin (S.nch x)) : S.chhi x i ≤ S.hi x := by
  have := h.hi_le x (S.nch x - 1 - i) (by omega)
  have e : (⟨S.nch x - 1 - (S.nch x - 1 - i), by omega⟩ : Fin (S.nch x)) = i := by
    ext; simp; omega
  rwa [e] at this

lemma Chunked.lo_le_chlo (h : S.Chunked) (x : ℕ) (i : Fin (S.nch x)) : S.lo x ≤ S.chlo x i :=
  h.lo_le x i i.2

end CovSys

/-- The point set produced from a covering system and progressions. -/
def ptSet (S : CovSys) (a : ℕ → ℕ) (c : (x : ℕ) → Fin (S.nch x) → ℤ) (F : ℕ → Prop) : Set ℕ :=
  {X | 1 ≤ X ∧ ∃ x, F x ∧ ∃ i : Fin (S.nch x), (X : ℤ) ≡ c x i [ZMOD (a x)] ∧
    S.chlo x i - S.ext x ≤ X ∧ (X : ℝ) ≤ S.chhi x i + S.ext x}

/-- Coverage: a demanded sum is a sum of two points, provided extended chunks of the
vertices involved stay positive. -/
lemma cover_of_demand (S : CovSys) (a : ℕ → ℕ) (c : (x : ℕ) → Fin (S.nch x) → ℤ) (F : ℕ → Prop)
    (hpos : ∀ x, F x → ∀ i, 1 ≤ S.chlo x i - S.ext x)
    (s : ℤ) (x y : ℕ) (hx : F x) (hy : F y) (X : ℤ) (i : Fin (S.nch x)) (j : Fin (S.nch y))
    (h1 : X ≡ c x i [ZMOD (a x)]) (h2 : S.chlo x i - S.ext x ≤ X) (h3 : (X : ℝ) ≤ S.chhi x i + S.ext x)
    (h4 : s - X ≡ c y j [ZMOD (a y)]) (h5 : S.chlo y j - S.ext y ≤ ((s - X : ℤ) : ℝ))
    (h6 : ((s - X : ℤ) : ℝ) ≤ S.chhi y j + S.ext y) :
    ∃ u ∈ ptSet S a c F, ∃ v ∈ ptSet S a c F, (u : ℤ) + v = s := by
  have p1 := hpos x hx i
  have p2 := hpos y hy j
  have hX : (1:ℤ) ≤ X := by
    have : (1:ℝ) ≤ X := p1.trans h2
    exact_mod_cast this
  have hY : (1:ℤ) ≤ s - X := by
    have : (1:ℝ) ≤ ((s - X : ℤ) : ℝ) := p2.trans h5
    exact_mod_cast this
  refine ⟨X.toNat, ⟨by omega, x, hx, i, ?_, ?_, ?_⟩, (s - X).toNat, ⟨by omega, y, hy, j, ?_, ?_, ?_⟩, ?_⟩
  · rw [Int.toNat_of_nonneg (by omega)]; exact h1
  · have : ((X.toNat : ℕ) : ℝ) = (X : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [this]; exact h2
  · have : ((X.toNat : ℕ) : ℝ) = (X : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [this]; exact h3
  · rw [Int.toNat_of_nonneg (by omega)]; exact h4
  · have : (((s - X).toNat : ℕ) : ℝ) = ((s - X : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [this]; exact h5
  · have : (((s - X).toNat : ℕ) : ℝ) = ((s - X : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [this]; exact h6
  · rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; ring

lemma tile_sum (e : ℕ → ℝ) (he : ∀ i, e i ≤ e (i + 1)) (z : ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range m, max 0 (min (e (i + 1)) z - e i) = max 0 (min (e m) z - e 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hm : e 0 ≤ e m := by
      clear ih; induction m with
      | zero => exact le_rfl
      | succ m ih2 => exact ih2.trans (he m)
    have h1 := he m
    simp only [min_def, max_def]
    split_ifs <;> linarith

namespace CovSys
variable {S : CovSys}

/-- chunk endpoints as a monotone sequence -/
noncomputable def Chunked.ept (S : CovSys) (x : ℕ) (m : ℕ) : ℝ :=
  if h : m < S.nch x then S.chlo x ⟨m, h⟩ else S.hi x

lemma Chunked.chunk_sum (h : S.Chunked) (x : ℕ) (z : ℝ) :
    ∑ i : Fin (S.nch x), max 0 (min (S.chhi x i) z - S.chlo x i) = max 0 (min (S.hi x) z - S.lo x) := by
  have hept_lo : ∀ i : Fin (S.nch x), Chunked.ept S x i = S.chlo x i := by
    intro i; unfold Chunked.ept; rw [dif_pos i.2]
  have hept_hi : ∀ i : Fin (S.nch x), Chunked.ept S x (i + 1) = S.chhi x i := by
    intro i; unfold Chunked.ept
    split_ifs with hh
    · exact (h.next x i ⟨i + 1, hh⟩ rfl).symm
    · exact (h.last x i (by omega)).symm
  have hmono : ∀ m, Chunked.ept S x m ≤ Chunked.ept S x (m + 1) := by
    intro m
    by_cases hm : m < S.nch x
    · have := hept_hi ⟨m, hm⟩; have := hept_lo ⟨m, hm⟩
      have := h.lt x ⟨m, hm⟩; simp only at *; linarith
    · unfold Chunked.ept; rw [dif_neg hm, dif_neg (by omega)]
  have e0 : Chunked.ept S x 0 = S.lo x := by
    unfold Chunked.ept; rw [dif_pos (h.nch_pos x)]; exact h.first x _ rfl
  have eN : Chunked.ept S x (S.nch x) = S.hi x := by
    unfold Chunked.ept; rw [dif_neg (lt_irrefl _)]
  rw [← e0, ← eN, ← tile_sum _ hmono z, ← Fin.sum_univ_eq_sum_range
    (fun i => max 0 (min (Chunked.ept S x (i + 1)) z - Chunked.ept S x i))]
  apply Finset.sum_congr rfl; intro i _
  rw [hept_lo i, hept_hi i]

end CovSys

end Basis
