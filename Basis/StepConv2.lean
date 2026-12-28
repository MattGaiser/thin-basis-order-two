import Basis.StepConv

/-! # More step facts: splitting, cells, cdf (b1). -/

namespace Basis
namespace Step

lemma len_split (lo c hi x y : ℝ) (h1 : lo ≤ c) (h2 : c ≤ hi) :
    max 0 (min c y - max lo x) + max 0 (min hi y - max c x) = max 0 (min hi y - max lo x) := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem conv_split (lo c hi ht : ℝ) (b : Step) (s : ℝ) (h1 : lo ≤ c) (h2 : c ≤ hi) :
    (⟨lo, hi, ht⟩ : Step).conv b s = (⟨lo, c, ht⟩ : Step).conv b s + (⟨c, hi, ht⟩ : Step).conv b s := by
  unfold conv
  dsimp only
  rw [← len_split lo c hi (s - b.hi) (s - b.lo) h1 h2]
  ring

theorem conv_ht (lo hi r h : ℝ) (b : Step) (s : ℝ) :
    (⟨lo, hi, r * h⟩ : Step).conv b s = r * (⟨lo, hi, h⟩ : Step).conv b s := by
  unfold conv; dsimp only; ring

/-- A step equals the sum of its `N` equal cells (as convolution densities). -/
theorem conv_cells (u w h : ℝ) (hw : 0 ≤ w) (b : Step) (s : ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range N, (⟨u + i * w, u + i * w + w, h⟩ : Step).conv b s =
      (⟨u, u + N * w, h⟩ : Step).conv b s := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, CharP.cast_eq_zero, zero_mul, add_zero]
    unfold conv; dsimp only
    have : min u (s - b.lo) - max u (s - b.hi) ≤ 0 := by
      have := min_le_left u (s - b.lo); have := le_max_left u (s - b.hi); linarith
    rw [max_eq_left this, mul_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, conv_split u (u + N * w) (u + (N + 1 : ℕ) * w) h b s
      (by have : 0 ≤ (N:ℝ) * w := by positivity
          linarith) (by push_cast; nlinarith)]
    congr 2; push_cast; ring

lemma cdf_split (lo c hi ht x : ℝ) (h1 : lo ≤ c) (h2 : c ≤ hi) :
    (⟨lo, hi, ht⟩ : Step).cdf x = (⟨lo, c, ht⟩ : Step).cdf x + (⟨c, hi, ht⟩ : Step).cdf x := by
  unfold cdf; dsimp only
  rw [← mul_add]; congr 1
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem cdf_cells (u w h : ℝ) (hw : 0 ≤ w) (x : ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range N, (⟨u + i * w, u + i * w + w, h⟩ : Step).cdf x =
      (⟨u, u + N * w, h⟩ : Step).cdf x := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, CharP.cast_eq_zero, zero_mul, add_zero]
    unfold cdf; dsimp only
    have : min u x - u ≤ 0 := by have := min_le_left u x; linarith
    rw [max_eq_left this, mul_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, cdf_split u (u + N * w) (u + (N + 1 : ℕ) * w) h x
      (by have : 0 ≤ (N:ℝ) * w := by positivity
          linarith) (by push_cast; nlinarith)]
    congr 2; push_cast; ring

lemma cdf_nonneg (a : Step) (ha : 0 ≤ a.ht) (x : ℝ) : 0 ≤ a.cdf x :=
  mul_nonneg ha (le_max_left _ _)

lemma cdf_le_mass (a : Step) (ha : 0 ≤ a.ht) (hlh : a.lo ≤ a.hi) (x : ℝ) : a.cdf x ≤ a.mass := by
  unfold cdf mass
  apply mul_le_mul_of_nonneg_left _ ha
  apply max_le (by linarith)
  have := min_le_left a.hi x; linarith

lemma cdf_eq_zero (a : Step) {x : ℝ} (hx : x ≤ a.lo) : a.cdf x = 0 := by
  unfold cdf
  have : min a.hi x - a.lo ≤ 0 := by have := min_le_right a.hi x; linarith
  rw [max_eq_left this, mul_zero]

lemma cdf_eq_mass (a : Step) (hlh : a.lo ≤ a.hi) {x : ℝ} (hx : a.hi ≤ x) : a.cdf x = a.mass := by
  unfold cdf mass
  rw [min_eq_left hx, max_eq_right (by linarith)]

lemma mass_nonneg (a : Step) (ha : 0 ≤ a.ht) (hlh : a.lo ≤ a.hi) : 0 ≤ a.mass :=
  mul_nonneg ha (by linarith)

/-- `L¹` bound for a function supported in `[A,B]` and bounded by `M`. -/
lemma integral_abs_le_of_support {f : ℝ → ℝ} {A B M : ℝ} (hAB : A ≤ B)
    (hf : MeasureTheory.Integrable f) (hs : ∀ s, s < A ∨ B < s → f s = 0) (hM : ∀ s, |f s| ≤ M) :
    ∫ s, |f s| ≤ (B - A) * M := by
  have h1 : ∫ s, |f s| = ∫ s in Set.Icc A B, |f s| := by
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro s hs'
    simp only [Set.mem_Icc, not_and_or, not_le] at hs'
    rw [hs s hs', abs_zero]
  rw [h1]
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM A)
  calc ∫ s in Set.Icc A B, |f s| ≤ ∫ _ in Set.Icc A B, M := by
        apply MeasureTheory.setIntegral_mono_on hf.abs.integrableOn
          (MeasureTheory.integrableOn_const (by simp [Real.volume_Icc]))
          measurableSet_Icc (fun s _ => hM s)
    _ = (B - A) * M := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hAB]

end Step
end Basis
