import Mathlib

/-! # Piece count (basis.md (6), proof.md Lemma 4.3) — b2

`I = [a,b]` cut from the left into full pieces `[a+rh, a+(r+1)h]`, `r < ⌊(b-a)/h⌋`.
The number of full pieces contained in `s - [c,d] = [s-d, s-c]` is at least
`|I ∩ (s - W)|/h - 2 = (min b (s-c) - max a (s-d))/h - 2`. -/

namespace Basis

/-- Indices of full pieces of `[a,b]` (length `h`) contained in `[lo, hi]`. -/
noncomputable def goodPieces (a b h lo hi : ℝ) : Finset ℕ :=
  (Finset.range ⌊(b - a) / h⌋₊).filter (fun r => lo ≤ a + r * h ∧ a + (r + 1) * h ≤ hi)

theorem piece_count (a b h lo hi : ℝ) (hh : 0 < h) :
    (min b hi - max a lo) / h - 2 ≤ ((goodPieces a b h lo hi).card : ℝ) := by
  set α := max a lo
  set β := min b hi
  by_cases hβα : β < α + 2 * h
  · have : (β - α) / h - 2 < 0 := by
      rw [sub_neg, div_lt_iff₀ hh]; linarith
    exact le_trans this.le (Nat.cast_nonneg _)
  push Not at hβα
  set L := ⌈(α - a) / h⌉₊
  set U := ⌊(β - a) / h⌋₊
  have hαa : 0 ≤ (α - a) / h := div_nonneg (by simp [α]) hh.le
  have hsub : Finset.Ico L U ⊆ goodPieces a b h lo hi := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    have hrU : ((r : ℝ) + 1) ≤ (β - a) / h := by
      have : r + 1 ≤ U := hr.2
      have h2 : ((r + 1 : ℕ) : ℝ) ≤ (β - a) / h :=
        le_trans (Nat.cast_le.2 this) (Nat.floor_le (by
          have : α - a ≤ β - a := by linarith
          exact le_trans hαa (div_le_div_of_nonneg_right this hh.le)))
      simpa using h2
    have hrL : (α - a) / h ≤ r := le_trans (Nat.le_ceil _) (Nat.cast_le.2 hr.1)
    simp only [goodPieces, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_, ?_⟩
    · have hb : (β - a) / h ≤ (b - a) / h :=
        div_le_div_of_nonneg_right (by simp [β]) hh.le
      have : ((r + 1 : ℕ) : ℝ) ≤ (b - a) / h := by push_cast; linarith
      have := Nat.le_floor this
      omega
    · have := (div_le_iff₀ hh).1 hrL
      have : lo ≤ α := le_max_right _ _
      nlinarith
    · have := (le_div_iff₀ hh).1 hrU
      have : β ≤ hi := min_le_right _ _
      nlinarith
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hcard
  have hU : (β - a) / h - 1 < U := Nat.sub_one_lt_floor _
  have hL : (L : ℝ) < (α - a) / h + 1 := Nat.ceil_lt_add_one hαa
  have h1 : ((U - L : ℕ) : ℝ) ≥ (U : ℝ) - L := by
    rcases le_total L U with h | h
    · rw [Nat.cast_sub h]
    · rw [Nat.sub_eq_zero_of_le h]; simp; exact_mod_cast h
  have h2 : (β - α) / h = (β - a) / h - (α - a) / h := by ring
  calc (β - α) / h - 2 = ((β - a) / h - 1) - ((α - a) / h + 1) := by rw [h2]; ring
    _ ≤ (U : ℝ) - L := by linarith
    _ ≤ ((U - L : ℕ) : ℝ) := h1
    _ ≤ _ := by exact_mod_cast hcard

end Basis
