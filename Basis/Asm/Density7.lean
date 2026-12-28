import Basis.Asm.Density6

/-! # Density, part 7 (b2 helper): the three per-pair `L¹(D_n)` error bounds
(eligible vs all outputs, outputs vs inputs, inputs vs `ψk * ψk`). -/

namespace Basis
namespace Dens
open MeasureTheory Set Classical

variable {hRL : RLProp} {p : Par} {b : ℕ → ℕ}

lemma int_D_le (n : ℕ) {h : ℝ → ℝ} (hi : Integrable h) {M : ℝ} (hM : ∀ s, |h s| ≤ M) :
    ∫ s in Ico ((3:ℝ) ^ n) (3 ^ (n + 1)), |h s| ≤ 2 * 3 ^ n * M := by
  have h3n : (3:ℝ) ^ n ≤ 3 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  calc ∫ s in Ico ((3:ℝ) ^ n) (3 ^ (n + 1)), |h s| ≤ ∫ _s in Ico ((3:ℝ) ^ n) (3 ^ (n + 1)), M :=
        setIntegral_mono_on hi.abs.integrableOn (integrableOn_const (by simp [Real.volume_Ico]))
          measurableSet_Ico (fun s _ => hM s)
    _ = 2 * 3 ^ n * M := by
        rw [setIntegral_const, Real.volume_real_Ico_of_le h3n, smul_eq_mul, pow_succ]; ring

lemma int_D_le_int (n : ℕ) {h : ℝ → ℝ} (hi : Integrable h) :
    ∫ s in Ico ((3:ℝ) ^ n) (3 ^ (n + 1)), |h s| ≤ ∫ s, |h s| :=
  setIntegral_le_integral hi.abs (ae_of_all _ fun s => abs_nonneg _)

lemma ratio_le {k l I : ℕ} (h : k ≤ l + I) : √3 ^ k / √3 ^ l ≤ √3 ^ I := by
  rw [div_le_iff₀ (sqrt3_pos l), ← pow_add]
  exact pow_le_pow_right₀ (Real.one_le_sqrt.2 (by norm_num)) (by omega)

lemma sqrt_kl_le {k l n : ℕ} (hk : k ≤ n) (hl : l ≤ n) : √3 ^ (k + l) ≤ 3 ^ n := by
  calc √3 ^ (k + l) ≤ √3 ^ (n + n) := pow_le_pow_right₀ (Real.one_le_sqrt.2 (by norm_num)) (by omega)
    _ = 3 ^ n := by rw [pow_add, ← three_pow_eq]

lemma one_le_sqrt3_pow (I : ℕ) : 1 ≤ √3 ^ I := one_le_pow₀ (Real.one_le_sqrt.2 (by norm_num))

/-! ## (1) eligible vs all outputs -/

theorem e1_bound (hD : DensHyp hRL p b) (i n k l : ℕ) (hkl : (k : ℤ) - l ≤ p.I i)
    (hlk : (l : ℤ) - k ≤ p.I i) :
    ∫ s in Ico ((3:ℝ) ^ n) (3 ^ (n + 1)), |As hRL p b i n k l s - Bs hRL p b i k l s| ≤
      (p.ξ i + p.ξ (i - 1)) * √3 ^ (k + l) := by
  have hS := (layOK hD i).spec
  set o := (lay hRL p b i).o with ho
  have cn : ∀ x y s, 0 ≤ (o.out k x).conv (o.out l y) s := fun x y s =>
    Step.conv_nonneg (out_ok hD i k x).2.2.2.le (out_ok hD i l y).2.2.2.le s
  have ite_int : ∀ (c : Prop) x y, Integrable (fun s =>
      if c then (0:ℝ) else (o.out k x).conv (o.out l y) s) := by
    intro c x y
    by_cases h : c
    · simp only [if_pos h]; exact integrable_zero _ _ _
    · simp only [if_neg h]; exact Step.conv_integrable _ _
  set N1 : ℝ → ℝ := fun s => ∑ x, ∑ y,
    if o.adj ⟨k, x⟩ ⟨l, y⟩ then 0 else (o.out k x).conv (o.out l y) s with hN1
  set N2 : ℝ → ℝ := fun s => ∑ x, ∑ y,
    if ParentOK hRL p b i ⟨k, x⟩ ⟨l, y⟩ then 0 else (o.out k x).conv (o.out l y) s with hN2
  have iN1 : Integrable N1 := integrable_finset_sum _ fun x _ => integrable_finset_sum _
    fun y _ => ite_int _ x y
  have iN2 : Integrable N2 := integrable_finset_sum _ fun x _ => integrable_finset_sum _
    fun y _ => ite_int _ x y
  have ite_nn : ∀ (c : Prop) x y s, 0 ≤ (if c then (0:ℝ) else (o.out k x).conv (o.out l y) s) := by
    intro c x y s; split_ifs; exacts [le_rfl, cn x y s]
  have ptw : ∀ s ∈ Ico ((3:ℝ) ^ n) (3 ^ (n + 1)),
      |As hRL p b i n k l s - Bs hRL p b i k l s| ≤ N1 s + N2 s := by
    intro s hs
    have e : As hRL p b i n k l s - Bs hRL p b i k l s = ∑ x, ∑ y,
        ((if Elig hRL p b i n ⟨k, x⟩ ⟨l, y⟩ then (o.out k x).conv (o.out l y) s else 0) -
          (o.out k x).conv (o.out l y) s) := by
      unfold As Bs; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_sub_distrib]
    rw [e, hN1, hN2]
    simp only
    rw [← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    have n1 := ite_nn (o.adj ⟨k, x⟩ ⟨l, y⟩) x y s
    have n2 := ite_nn (ParentOK hRL p b i ⟨k, x⟩ ⟨l, y⟩) x y s
    by_cases hE : Elig hRL p b i n ⟨k, x⟩ ⟨l, y⟩
    · rw [if_pos hE, sub_self, abs_zero]; linarith
    · rw [if_neg hE, zero_sub, abs_neg, abs_of_nonneg (cn x y s)]
      by_cases ha : o.adj ⟨k, x⟩ ⟨l, y⟩
      · by_cases hp : ParentOK hRL p b i ⟨k, x⟩ ⟨l, y⟩
        · have hE1 : ¬ ((3:ℝ) ^ n ≤ (o.st ⟨k, x⟩).lo + (o.st ⟨l, y⟩).lo ∧
              (o.st ⟨k, x⟩).hi + (o.st ⟨l, y⟩).hi < 3 ^ (n + 1)) := fun h =>
            hE ⟨ha, h.1, h.2, hkl, hlk, hp⟩
          have ox := out_ok hD i k x
          have oy := out_ok hD i l y
          have z := conv_zero_of_not_E1 hS ha
            (le_trans (one_le_pow₀ (by norm_num)) ox.1)
            (le_trans (one_le_pow₀ (by norm_num)) oy.1) ox.2.1.le oy.2.1.le hE1 hs
          change (o.out k x).conv (o.out l y) s = 0 at z
          linarith
        · rw [if_neg hp]; linarith
      · rw [if_neg ha]; linarith
  have hR1 : (k : ℤ) - l ≤ ((i + p.i0 + 5 : ℕ) : ℤ) := by
    simp only [Par.I] at hkl; push_cast at hkl ⊢; omega
  have hR2 : (l : ℤ) - k ≤ ((i + p.i0 + 5 : ℕ) : ℤ) := by
    simp only [Par.I] at hlk; push_cast at hlk ⊢; omega
  calc ∫ s in Ico ((3:ℝ) ^ n) (3 ^ (n + 1)), |As hRL p b i n k l s - Bs hRL p b i k l s|
      ≤ ∫ s in Ico ((3:ℝ) ^ n) (3 ^ (n + 1)), (N1 s + N2 s) :=
        setIntegral_mono_on ((As_int i n k l).sub (Bs_int i k l)).abs.integrableOn
          (iN1.add iN2).integrableOn measurableSet_Ico ptw
    _ ≤ ∫ s, (N1 s + N2 s) := setIntegral_le_integral (iN1.add iN2) (ae_of_all _ fun s =>
          add_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ite_nn _ x y s)
            (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ite_nn _ x y s))
    _ = (∫ s, N1 s) + ∫ s, N2 s := integral_add iN1 iN2
    _ ≤ p.ξ i * √3 ^ (k + l) + p.ξ (i - 1) * √3 ^ (k + l) := by
        gcongr
        · rw [hN1]; simp only
          rw [integral_finsetSum _ fun x _ => integrable_finset_sum _ fun y _ => ite_int _ x y]
          simp_rw [fun x => integral_finsetSum (μ := volume) (Finset.univ : Finset
            (Fin (o.nOut l))) (fun y _ => ite_int (o.adj ⟨k, x⟩ ⟨l, y⟩) x y)]
          exact spec_nonedge_int hS k l hR1 hR2 (fun k x => (out_ok hD i k x).2.1.le)
        · rw [hN2]; simp only
          rw [integral_finsetSum _ fun x _ => integrable_finset_sum _ fun y _ => ite_int _ x y]
          refine le_trans (le_of_eq ?_) (parent_nonedge hD i k l hkl hlk)
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [integral_finsetSum _ fun y _ => ite_int _ x y]
          refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs
          · simp
          · exact Step.integral_conv _ _ (out_ok hD i k x).2.1.le (out_ok hD i l y).2.1.le
    _ = (p.ξ i + p.ξ (i - 1)) * √3 ^ (k + l) := by ring

/-! ## (2) all outputs vs all inputs -/

theorem e2_bound (hD : DensHyp hRL p b) (i n k l : ℕ) (hkl : (k : ℤ) - l ≤ p.I i)
    (hlk : (l : ℤ) - k ≤ p.I i) :
    ∫ s in Ico ((3:ℝ) ^ n) (3 ^ (n + 1)), |Bs hRL p b i k l s - Cs hRL p b i k l s| ≤
      p.ξ i * √3 ^ (k + l) := by
  have hS := (layOK hD i).spec
  have hR1 : (k : ℤ) - l ≤ ((i + p.i0 + 5 : ℕ) : ℤ) := by
    simp only [Par.I] at hkl; push_cast at hkl ⊢; omega
  have hR2 : (l : ℤ) - k ≤ ((i + p.i0 + 5 : ℕ) : ℤ) := by
    simp only [Par.I] at hlk; push_cast at hlk ⊢; omega
  refine (int_D_le_int n (h := fun s => Bs hRL p b i k l s - Cs hRL p b i k l s)
    ((Bs_int i k l).sub (Cs_int i k l))).trans ?_
  simp_rw [abs_sub_comm (Bs hRL p b i k l _) _]
  exact spec_conv_L1 hS k l hR1 hR2

end Dens
end Basis
