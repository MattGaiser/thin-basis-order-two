import Basis.Asm.Density8
import Basis.Count

/-! # Lemma 3.6: the final vertices follow `ψ` in cdf (b1). -/

namespace Basis
namespace Dens
open MeasureTheory Set Classical

lemma step_cdf_eq_int (a : Step) (h : a.lo ≤ a.hi) (c : ℝ) :
    a.cdf c = ∫ x in Iic c, a.dens x := by
  unfold Step.dens
  rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    setIntegral_const, smul_eq_mul]
  rw [show Icc a.lo a.hi ∩ Iic c = Icc a.lo (min a.hi c) by
    ext x; simp only [mem_inter_iff, mem_Icc, mem_Iic, le_min_iff]; tauto]
  unfold Step.cdf
  rcases le_total a.lo (min a.hi c) with h1 | h1
  · rw [Real.volume_real_Icc_of_le h1, max_eq_right (by linarith)]; ring
  · rw [Measure.real, Real.volume_Icc, ENNReal.ofReal_eq_zero.2 (by linarith),
      max_eq_left (by linarith)]; simp

lemma psik_int_Iic (k : ℕ) (c : ℝ) : ∫ x in Iic c, ψk k x = Ψk k c := by
  have h0 : (0:ℝ) < 3 ^ k := by positivity
  have h01 : (3:ℝ) ^ k ≤ 3 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  unfold ψk Ψk
  rw [integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico]
  have e8 : √(8 / Real.pi) = 2 * √(2 / Real.pi) := by
    rw [show (8:ℝ) / Real.pi = 2 ^ 2 * (2 / Real.pi) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  rcases lt_or_ge c (3 ^ k) with hc | hc
  · have : Ico ((3:ℝ) ^ k) (3 ^ (k + 1)) ∩ Iic c = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Ico, mem_Iic, mem_empty_iff_false, iff_false]
      intro h; linarith [h.1.1, h.2]
    rw [this, Measure.restrict_empty, integral_zero_measure,
      max_eq_left ((min_le_left _ _).trans hc.le)]; ring
  rcases lt_or_ge c (3 ^ (k + 1)) with hc2 | hc2
  · have : Ico ((3:ℝ) ^ k) (3 ^ (k + 1)) ∩ Iic c = Icc ((3:ℝ) ^ k) c := by
      ext x; simp only [mem_inter_iff, mem_Ico, mem_Iic, mem_Icc]
      constructor
      · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, h2⟩
    rw [this, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hc,
      psi_mass _ _ h0 hc, min_eq_left hc2.le, max_eq_right hc, e8]
  · have : Ico ((3:ℝ) ^ k) (3 ^ (k + 1)) ∩ Iic c = Ico ((3:ℝ) ^ k) (3 ^ (k + 1)) := by
      ext x; simp only [mem_inter_iff, mem_Ico, mem_Iic]
      constructor
      · exact fun h => h.1
      · intro h; exact ⟨h, by linarith [h.2]⟩
    rw [this, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le h01,
      psi_mass _ _ h0 h01, min_eq_right hc2, max_eq_right h01, e8]

lemma fresh_cdf {F : Fresh} {ξ : ℝ} (hG : Grid F ξ) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1) (k : ℕ) (c : ℝ) :
    |∑ m, ((F.st m).toAnn k).cdf c - Ψk k c| ≤ 2 * ξ * √3 ^ k := by
  have hle : ∀ m, ((F.st m).toAnn k).lo ≤ ((F.st m).toAnn k).hi := by
    intro m
    have := grid_cell hG m
    unfold Step.toAnn; dsimp only
    have : (0:ℝ) < 3 ^ k := by positivity
    nlinarith
  have e1 : ∑ m, ((F.st m).toAnn k).cdf c = ∫ x in Iic c, H F k x := by
    unfold H
    rw [integral_finset_sum _ fun m _ => (dens_nice _).1.integrableOn]
    exact Finset.sum_congr rfl fun m _ => step_cdf_eq_int _ (hle m) c
  rw [e1, ← psik_int_Iic k c, ← integral_sub (H_nice F k).1.integrableOn (psik_nice k).1.integrableOn]
  refine (abs_integral_le_integral_abs).trans ?_
  refine le_trans ?_ (grid_L1 hG hξ0 hξ k)
  exact setIntegral_le_integral ((H_nice F k).sub (psik_nice k)).1.abs
    (Filter.Eventually.of_forall fun x => abs_nonneg _)

variable {hRL : RLProp} {p : Par} {b : ℕ → ℕ}

lemma fresh_layer_cdf (hD : DensHyp hRL p b) (j k : ℕ) (hk : inΛ p b j k)
    (hn : ∀ j', j = j' + 1 → ¬ inB p b j' k) (c : ℝ) :
    |∑ X, ((lay hRL p b j).o.out k X).cdf c - Ψk k c| ≤ 3 * p.ξ j * √3 ^ k := by
  obtain ⟨τ, hτ⟩ := inp_fresh (hRL := hRL) j k hk hn
  have hS := (layOK hD j).spec
  have h1 := spec_cdf_total hS k c
  rw [Fintype.sum_equiv τ (fun a => ((lay hRL p b j).inp k a).cdf c)
    (fun m => (((p.φ j).st m).toAnn k).cdf c) (fun a => by rw [hτ a])] at h1
  have h2 := fresh_cdf (grid_of hD j) (hD.ξpos j).le (hD.ξsmall j) k c
  calc _ ≤ |∑ X, ((lay hRL p b j).o.out k X).cdf c - ∑ m, (((p.φ j).st m).toAnn k).cdf c| +
        |∑ m, (((p.φ j).st m).toAnn k).cdf c - Ψk k c| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

/-- **Lemma 3.6**: the final vertices of an annulus follow `ψ` in cdf. -/
theorem final_cdf (hD : DensHyp hRL p b) (j k : ℕ) (hk : inΛ p b j k) (c : ℝ) :
    |∑ X, ((lay hRL p b j).o.out k X).cdf c - Ψk k c| ≤
      3 * (p.ξ j + p.ξ (j - 1)) * √3 ^ k := by
  have hξ1 := (hD.ξpos (j - 1)).le
  have hs := sqrt3_pos k
  by_cases hB : ∃ j', j = j' + 1 ∧ inB p b j' k
  · obtain ⟨j', rfl, hj'⟩ := hB
    obtain ⟨hkΛ, hkn⟩ := B_fresh_prev hD j' k hj'
    obtain ⟨σ, hσ⟩ := inp_B (hRL := hRL) j' k hj'
    have hS := (layOK hD (j' + 1)).spec
    have h1 := spec_cdf_total hS k c
    have hsum : ∑ a, ((lay hRL p b (j'+1)).inp k a).cdf c =
        ∑ X, ((lay hRL p b j').o.out k X).cdf c := by
      rw [Fintype.sum_equiv σ (fun a => ((lay hRL p b (j'+1)).inp k a).cdf c)
        (fun q => (((lay hRL p b j').o.out k q.1).piece (p.Kc j') q.2).cdf c)
        (fun a => by rw [(hσ a).2]), Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun X _ => piece_cdf_sum _ (hD.Kc j')
        (out_ok hD j' k X).2.1.le c
    rw [hsum] at h1
    have h2 := fresh_layer_cdf hD j' k hkΛ hkn c
    simp only [Nat.add_sub_cancel] at *
    have hξ := (hD.ξpos (j' + 1)).le
    calc _ ≤ |∑ X, ((lay hRL p b (j'+1)).o.out k X).cdf c - ∑ X, ((lay hRL p b j').o.out k X).cdf c| +
          |∑ X, ((lay hRL p b j').o.out k X).cdf c - Ψk k c| := abs_sub_le _ _ _
      _ ≤ p.ξ (j'+1) * √3 ^ k + 3 * p.ξ j' * √3 ^ k := add_le_add h1 h2
      _ ≤ _ := by nlinarith
  · push_neg at hB
    have := fresh_layer_cdf hD j k hk (fun j' h => hB j' h) c
    refine this.trans ?_
    have : 0 ≤ 3 * p.ξ (j - 1) * √3 ^ k := by positivity
    nlinarith

end Dens
end Basis
