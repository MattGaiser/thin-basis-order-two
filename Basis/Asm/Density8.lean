import Basis.Asm.Density7

/-! # Density, part 8 (b2 helper): inputs vs `ψk * ψk` on `D_n` (fresh/fresh, cut/fresh,
cut/cut). -/

namespace Basis
namespace Dens
open MeasureTheory Set Classical

variable {hRL : RLProp} {p : Par} {b : ℕ → ℕ}

lemma B_fresh_prev (hD : DensHyp hRL p b) (j k : ℕ) (h : inB p b j k) :
    inΛ p b j k ∧ ∀ j', j = j' + 1 → ¬ inB p b j' k := by
  have g := hD.gap j
  simp only [Par.I] at g
  unfold inB at h
  refine ⟨by unfold inΛ; omega, fun j' hj hb' => ?_⟩
  subst hj
  unfold inB at hb'
  omega

lemma ff_int (hD : DensHyp hRL p b) (i' n k l I : ℕ) (hk : inΛ p b i' k)
    (hkn : ∀ j, i' = j + 1 → ¬ inB p b j k) (hl : inΛ p b i' l)
    (hln : ∀ j, i' = j + 1 → ¬ inB p b j l) (hkl : k ≤ l + I) :
    ∫ s in Ico ((3:ℝ) ^ n) (3 ^ (n + 1)), |Cs hRL p b i' k l s - cv (ψk k) (ψk l) s| ≤
      12 * p.ξ i' * √3 ^ I * 3 ^ n := by
  have hG := grid_of hD i'
  have hΨ := cv_continuous_int (psik_nice k).1 (psik_nice l).1
  have hξ := hD.ξpos i'
  refine (int_D_le n (h := fun s => Cs hRL p b i' k l s - cv (ψk k) (ψk l) s)
    ((Cs_int i' k l).sub hΨ) (M := 6 * p.ξ i' * √3 ^ I) (fun s => ?_)).trans (le_of_eq (by ring))
  rw [C_ff i' k l hk hkn hl hln s]
  refine (ff_bound hG hξ.le (hD.ξsmall i') k l s).trans ?_
  have := ratio_le hkl
  calc 6 * p.ξ i' * √3 ^ k / √3 ^ l = 6 * p.ξ i' * (√3 ^ k / √3 ^ l) := by ring
    _ ≤ 6 * p.ξ i' * √3 ^ I := by gcongr

lemma bf_ptw (hD : DensHyp hRL p b) (j k l : ℕ) (hk : inB p b j k) (hl : inΛ p b (j+1) l)
    (hln : ¬ inB p b j l) (s : ℝ) :
    |Cs hRL p b (j+1) k l s - cv (ψk k) (ψk l) s| ≤
      (4 * p.ξ (j+1) + 4 * p.ξ j) * (√3 ^ k / √3 ^ l) := by
  rw [C_bf hD j k l hk hl hln s]
  obtain ⟨hkΛ, hkn⟩ := B_fresh_prev hD j k hk
  obtain ⟨τ, hτ⟩ := inp_fresh (hRL := hRL) j k hkΛ hkn
  have hS := (layOK hD j).spec
  have hcdf : ∀ c, |∑ X, ((lay hRL p b j).o.out k X).cdf c -
      ∑ m, (((p.φ j).st m).toAnn k).cdf c| ≤ p.ξ j * √3 ^ k := by
    intro c
    have := spec_cdf_total hS k c
    rwa [Fintype.sum_equiv τ (fun a => ((lay hRL p b j).inp k a).cdf c)
      (fun m => (((p.φ j).st m).toAnn k).cdf c) (fun a => by rw [hτ a])] at this
  have hM : ∑ X, ((lay hRL p b j).o.out k X).mass ≤ 4 * √3 ^ k := by
    refine (spec_mass_total hS k).trans ?_
    rw [Fintype.sum_equiv τ _ (fun m => (((p.φ j).st m).toAnn k).mass) (fun a => by rw [hτ a])]
    exact fresh_mass (grid_of hD j) (hD.ξsmall j) k
  have := mix_bound (fun X => (lay hRL p b j).o.out k X) (fun X => (out_ok hD j k X).2.2.2.le)
    (fun X => (out_ok hD j k X).2.1) (grid_of hD j) (grid_of hD (j+1)) (hD.ξpos j).le
    (hD.ξsmall j) (hD.ξpos (j+1)).le (hD.ξsmall (j+1)) k l hcdf hM s
  refine this.trans (le_of_eq ?_)
  ring

theorem e3_bound (hD : DensHyp hRL p b) (i n k l : ℕ) (hkΛ : inΛ p b i k) (hlΛ : inΛ p b i l)
    (hkl : k ≤ l + p.I i) (hlk : l ≤ k + p.I i) (hkn : k ≤ n) (hln : l ≤ n) :
    ∫ s in Ico ((3:ℝ) ^ n) (3 ^ (n + 1)), |Cs hRL p b i k l s - cv (ψk k) (ψk l) s| ≤
      13 * (p.ξ i + p.ξ (i - 1)) * √3 ^ (p.I i) * 3 ^ n := by
  have hξi := hD.ξpos i
  have hξj := hD.ξpos (i - 1)
  have hI1 := one_le_sqrt3_pow (p.I i)
  have h3n : (0:ℝ) < 3 ^ n := by positivity
  have hΨ := cv_continuous_int (psik_nice k).1 (psik_nice l).1
  have key : ∀ ξ' : ℝ, 0 ≤ ξ' → ξ' ≤ p.ξ i + p.ξ (i - 1) →
      12 * ξ' * √3 ^ (p.I i) * 3 ^ n ≤ 13 * (p.ξ i + p.ξ (i - 1)) * √3 ^ (p.I i) * 3 ^ n := by
    intro ξ' h0 h1
    have : 0 ≤ √3 ^ (p.I i) * 3 ^ n := by positivity
    nlinarith
  cases i with
  | zero =>
    exact (ff_int hD 0 n k l (p.I 0) hkΛ (fun j h => by omega) hlΛ (fun j h => by omega)
      hkl).trans (key _ hξi.le (by linarith))
  | succ j =>
    have hsub : j + 1 - 1 = j := rfl
    rw [hsub] at hξj key ⊢
    by_cases hk : inB p b j k <;> by_cases hl : inB p b j l
    · -- cut / cut
      obtain ⟨hkΛ', hkn'⟩ := B_fresh_prev hD j k hk
      obtain ⟨hlΛ', hln'⟩ := B_fresh_prev hD j l hl
      have hS := (layOK hD j).spec
      have hR1 : (k : ℤ) - l ≤ ((j + p.i0 + 5 : ℕ) : ℤ) := by
        simp only [Par.I] at hkl; push_cast; omega
      have hR2 : (l : ℤ) - k ≤ ((j + p.i0 + 5 : ℕ) : ℤ) := by
        simp only [Par.I] at hlk; push_cast; omega
      have L1 : ∫ s, |Cs hRL p b j k l s - Bs hRL p b j k l s| ≤ p.ξ j * √3 ^ (k + l) :=
        spec_conv_L1 hS k l hR1 hR2
      have F := ff_int hD j n k l (p.I (j+1)) hkΛ' hkn' hlΛ' hln' hkl
      have i1 : Integrable (fun s => Cs hRL p b j k l s - Bs hRL p b j k l s) :=
        (Cs_int j k l).sub (Bs_int j k l)
      have i2 : Integrable (fun s => Cs hRL p b j k l s - cv (ψk k) (ψk l) s) :=
        (Cs_int j k l).sub hΨ
      have ptw : ∀ s, |Cs hRL p b (j+1) k l s - cv (ψk k) (ψk l) s| ≤
          |Cs hRL p b j k l s - Bs hRL p b j k l s| + |Cs hRL p b j k l s - cv (ψk k) (ψk l) s| := by
        intro s
        rw [C_bb hD j k l hk hl s]
        have h := abs_sub (Cs hRL p b j k l s - cv (ψk k) (ψk l) s)
          (Cs hRL p b j k l s - Bs hRL p b j k l s)
        rw [show Cs hRL p b j k l s - cv (ψk k) (ψk l) s - (Cs hRL p b j k l s - Bs hRL p b j k l s)
          = Bs hRL p b j k l s - cv (ψk k) (ψk l) s by ring] at h
        linarith
      have hkl' := sqrt_kl_le hkn hln
      calc ∫ s in Ico ((3:ℝ) ^ n) (3 ^ (n + 1)), |Cs hRL p b (j+1) k l s - cv (ψk k) (ψk l) s|
          ≤ ∫ s in Ico ((3:ℝ) ^ n) (3 ^ (n + 1)), (|Cs hRL p b j k l s - Bs hRL p b j k l s| +
              |Cs hRL p b j k l s - cv (ψk k) (ψk l) s|) :=
            setIntegral_mono_on ((Cs_int (j+1) k l).sub hΨ).abs.integrableOn
              (i1.abs.add i2.abs).integrableOn measurableSet_Ico fun s _ => ptw s
        _ = (∫ s in Ico ((3:ℝ) ^ n) (3 ^ (n + 1)), |Cs hRL p b j k l s - Bs hRL p b j k l s|) +
              ∫ s in Ico ((3:ℝ) ^ n) (3 ^ (n + 1)), |Cs hRL p b j k l s - cv (ψk k) (ψk l) s| :=
            integral_add i1.abs.integrableOn i2.abs.integrableOn
        _ ≤ p.ξ j * √3 ^ (k + l) + 12 * p.ξ j * √3 ^ (p.I (j+1)) * 3 ^ n :=
            add_le_add ((int_D_le_int n i1).trans L1) F
        _ ≤ 13 * (p.ξ (j+1) + p.ξ j) * √3 ^ (p.I (j+1)) * 3 ^ n := by
            have a : p.ξ j * √3 ^ (k + l) ≤ p.ξ j * (√3 ^ (p.I (j+1)) * 3 ^ n) := by
              gcongr; nlinarith
            have b' := hD.ξpos (j+1)
            have : 0 ≤ √3 ^ (p.I (j+1)) * 3 ^ n := by positivity
            nlinarith
    · -- cut / fresh
      have hlΛ' : inΛ p b (j+1) l := hlΛ
      refine (int_D_le n (h := fun s => Cs hRL p b (j+1) k l s - cv (ψk k) (ψk l) s)
        ((Cs_int (j+1) k l).sub hΨ) (M := (4 * p.ξ (j+1) + 4 * p.ξ j) * √3 ^ (p.I (j+1)))
        (fun s => ?_)).trans ?_
      · refine (bf_ptw hD j k l hk hlΛ' hl s).trans ?_
        gcongr
        exact ratio_le hkl
      · have : 0 ≤ √3 ^ (p.I (j+1)) * 3 ^ n := by positivity
        have := hD.ξpos (j+1)
        nlinarith
    · -- fresh / cut (symmetric)
      refine (int_D_le n (h := fun s => Cs hRL p b (j+1) k l s - cv (ψk k) (ψk l) s)
        ((Cs_int (j+1) k l).sub hΨ) (M := (4 * p.ξ (j+1) + 4 * p.ξ j) * √3 ^ (p.I (j+1)))
        (fun s => ?_)).trans ?_
      · rw [Cs_comm, cv_comm]
        refine (bf_ptw hD j l k hl hkΛ hk s).trans ?_
        gcongr
        exact ratio_le hlk
      · have : 0 ≤ √3 ^ (p.I (j+1)) * 3 ^ n := by positivity
        have := hD.ξpos (j+1)
        nlinarith
    · -- fresh / fresh
      have F := ff_int hD (j+1) n k l (p.I (j+1)) hkΛ
        (fun j' h => by obtain rfl : j' = j := by omega
                        exact hk) hlΛ
        (fun j' h => by obtain rfl : j' = j := by omega
                        exact hl) hkl
      exact F.trans (key _ (hD.ξpos (j+1)).le (by linarith))

end Dens
end Basis
