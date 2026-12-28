import Mathlib

namespace Basis

open MeasureTheory Set

noncomputable def ψ (x : ℝ) : ℝ := if 0 < x then Real.sqrt (2 / Real.pi) / Real.sqrt x else 0

lemma psi_nonneg (x : ℝ) : 0 ≤ ψ x := by
  unfold ψ; split_ifs <;> positivity

/-- antiderivative of `ψ x * ψ (s - x)` -/
noncomputable def Gc (s x : ℝ) : ℝ := (2 / Real.pi) * Real.arcsin ((2 * x - s) / s)

lemma Gc_cont (s : ℝ) : Continuous (Gc s) := by
  unfold Gc; fun_prop

lemma Gc_deriv (s : ℝ) (hs : 0 < s) (x : ℝ) (hx : x ∈ Ioo 0 s) :
    HasDerivAt (Gc s) (ψ x * ψ (s - x)) x := by
  obtain ⟨h0, h1⟩ := hx
  have hsx : 0 < s - x := by linarith
  set y := (2 * x - s) / s with hy
  have hy1 : y ≠ 1 := by
    rw [hy]; intro h; rw [div_eq_one_iff_eq hs.ne'] at h; linarith
  have hy2 : y ≠ -1 := by
    rw [hy]; intro h; rw [div_eq_iff hs.ne'] at h; linarith
  have hlin : HasDerivAt (fun x : ℝ => (2 * x - s) / s) (2 / s) x := by
    have := ((hasDerivAt_id x).const_mul 2).sub_const s |>.div_const s
    simpa using this
  have h := ((Real.hasDerivAt_arcsin hy2 hy1).comp x hlin).const_mul (2 / Real.pi)
  refine h.congr_deriv ?_
  have h1y : 1 - y ^ 2 = (2 / s) ^ 2 * (x * (s - x)) := by
    rw [hy]; field_simp; ring
  have hsq : Real.sqrt (1 - y ^ 2) = 2 / s * (Real.sqrt x * Real.sqrt (s - x)) := by
    rw [h1y, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
      Real.sqrt_mul h0.le]
  simp only [ψ, if_pos h0, if_pos hsx]
  rw [hsq]
  have hp : 0 < Real.pi := Real.pi_pos
  have e : Real.sqrt (2 / Real.pi) ^ 2 = 2 / Real.pi := Real.sq_sqrt (by positivity)
  have hxs : 0 < Real.sqrt x := Real.sqrt_pos.2 h0
  have hsxs : 0 < Real.sqrt (s - x) := Real.sqrt_pos.2 hsx
  field_simp
  rw [e]; field_simp

theorem psi_conv_intervalIntegrable (s : ℝ) (hs : 0 < s) :
    IntervalIntegrable (fun x => ψ x * ψ (s - x)) volume 0 s := by
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := Gc s) (Gc_cont s).continuousOn
  · intro x hx
    rw [min_eq_left hs.le, max_eq_right hs.le] at hx
    exact Gc_deriv s hs x hx
  · intro x _
    exact mul_nonneg (psi_nonneg _) (psi_nonneg _)

theorem psi_conv (s : ℝ) (hs : 0 < s) : ∫ x in (0:ℝ)..s, ψ x * ψ (s - x) = 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.le (Gc_cont s).continuousOn
    (Gc_deriv s hs) (psi_conv_intervalIntegrable s hs)]
  simp only [Gc]
  have e1 : (2 * s - s) / s = 1 := by field_simp; ring
  have e2 : (2 * 0 - s) / s = -1 := by field_simp; ring
  rw [e1, e2, Real.arcsin_one, Real.arcsin_neg_one]
  have hp : 0 < Real.pi := Real.pi_pos
  field_simp; ring

lemma Gm_deriv (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun x => 2 * Real.sqrt (2 / Real.pi) * Real.sqrt x) (ψ x) x := by
  have h := (Real.hasDerivAt_sqrt hx.ne').const_mul (2 * Real.sqrt (2 / Real.pi))
  refine h.congr_deriv ?_
  simp only [ψ, if_pos hx]
  have hxs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  field_simp

theorem psi_intervalIntegrable (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable ψ volume a b := by
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
    (g := fun x => 2 * Real.sqrt (2 / Real.pi) * Real.sqrt x) (by fun_prop)
  · intro x hx
    rw [min_eq_left hab, max_eq_right hab] at hx
    exact Gm_deriv x (ha.trans hx.1)
  · intro x _; exact psi_nonneg x

theorem psi_mass (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, ψ x = 2 * Real.sqrt (2 / Real.pi) * (Real.sqrt b - Real.sqrt a) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (by fun_prop)
    (fun x hx => Gm_deriv x (ha.trans hx.1)) (psi_intervalIntegrable a b ha hab)]
  ring

end Basis
