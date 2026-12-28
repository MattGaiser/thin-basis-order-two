import Basis.Interfaces

/-! # Basic analytic facts about `Basis.Step` (convolution density and cdf). -/

namespace Basis

open MeasureTheory

namespace Step

/-- The core length function `|[alo,ahi] ∩ [s-bhi, s-blo]|` is symmetric. -/
lemma len_comm (alo ahi blo bhi s : ℝ) :
    max 0 (min ahi (s - blo) - max alo (s - bhi)) =
      max 0 (min bhi (s - alo) - max blo (s - ahi)) := by
  congr 1
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem conv_comm (a b : Step) (s : ℝ) : a.conv b s = b.conv a s := by
  unfold conv
  rw [len_comm a.lo a.hi b.lo b.hi s]
  ring

theorem conv_nonneg {a b : Step} (ha : 0 ≤ a.ht) (hb : 0 ≤ b.ht) (s : ℝ) :
    0 ≤ a.conv b s := by
  unfold conv
  exact mul_nonneg (mul_nonneg ha hb) (le_max_left _ _)

theorem conv_continuous (a b : Step) : Continuous (a.conv b) := by
  unfold conv
  fun_prop

theorem conv_eq_zero_of_not_mem (a b : Step) {s : ℝ}
    (hs : s ≤ a.lo + b.lo ∨ a.hi + b.hi ≤ s) : a.conv b s = 0 := by
  unfold conv
  have : min a.hi (s - b.lo) - max a.lo (s - b.hi) ≤ 0 := by
    rcases hs with hs | hs
    · have h1 := min_le_right a.hi (s - b.lo)
      have h2 := le_max_left a.lo (s - b.hi)
      linarith
    · have h1 := min_le_left a.hi (s - b.lo)
      have h2 := le_max_right a.lo (s - b.hi)
      linarith
  rw [max_eq_left this, mul_zero]

theorem conv_le (a b : Step) (ha : a.lo ≤ a.hi) (hb : b.lo ≤ b.hi) (s : ℝ) :
    |a.conv b s| ≤ |a.ht * b.ht| * min (a.hi - a.lo) (b.hi - b.lo) := by
  unfold conv
  rw [abs_mul, abs_of_nonneg (le_max_left (0:ℝ) _)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply max_le (le_min (by linarith) (by linarith))
  apply le_min
  · have h1 := min_le_left a.hi (s - b.lo)
    have h2 := le_max_left a.lo (s - b.hi)
    linarith
  · have h1 := min_le_right a.hi (s - b.lo)
    have h2 := le_max_right a.lo (s - b.hi)
    linarith

theorem conv_hasCompactSupport (a b : Step) : HasCompactSupport (a.conv b) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := a.lo + b.lo) (b := a.hi + b.hi))
  intro x hx
  apply conv_eq_zero_of_not_mem
  simp only [Set.mem_Icc, not_and_or, not_le] at hx
  rcases hx with hx | hx
  · exact Or.inl hx.le
  · exact Or.inr hx.le

theorem conv_integrable (a b : Step) : Integrable (a.conv b) :=
  (conv_continuous a b).integrable_of_hasCompactSupport (conv_hasCompactSupport a b)

/-- density function of a step -/
noncomputable def dens (a : Step) : ℝ → ℝ := (Set.Icc a.lo a.hi).indicator (fun _ => a.ht)

lemma dens_integrable (a : Step) : Integrable a.dens := by
  unfold dens
  exact (integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc

lemma integral_dens (a : Step) (ha : a.lo ≤ a.hi) : ∫ x, a.dens x = a.mass := by
  unfold dens mass
  rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le ha, smul_eq_mul]
  ring

lemma conv_eq_convolution (a b : Step) (s : ℝ) :
    a.conv b s = convolution a.dens b.dens (ContinuousLinearMap.mul ℝ ℝ) volume s := by
  rw [convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  have : (fun t => a.dens t * b.dens (s - t)) =
      (Set.Icc (max a.lo (s - b.hi)) (min a.hi (s - b.lo))).indicator (fun _ => a.ht * b.ht) := by
    funext t
    unfold dens
    by_cases h1 : t ∈ Set.Icc a.lo a.hi <;> by_cases h2 : s - t ∈ Set.Icc b.lo b.hi <;>
      simp only [Set.indicator, h1, h2, if_true, if_false, mul_zero, zero_mul] <;>
      simp only [Set.mem_Icc, max_le_iff, le_min_iff] at h1 h2 ⊢
    · rw [if_pos]; constructor <;> constructor <;> linarith
    · rw [if_neg]; intro h; exact h2 ⟨by linarith, by linarith⟩
    · rw [if_neg]; intro h; exact h1 ⟨by linarith, by linarith⟩
    · rw [if_neg]; intro h; exact h1 ⟨by linarith, by linarith⟩
  rw [this, integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc, smul_eq_mul]
  unfold conv
  rw [max_comm]; ring

theorem integral_conv (a b : Step) (ha : a.lo ≤ a.hi) (hb : b.lo ≤ b.hi) :
    ∫ s, a.conv b s = a.mass * b.mass := by
  simp_rw [conv_eq_convolution]
  rw [integral_convolution (L := ContinuousLinearMap.mul ℝ ℝ) (dens_integrable a)
    (dens_integrable b), integral_dens a ha, integral_dens b hb]
  simp

end Step
end Basis
