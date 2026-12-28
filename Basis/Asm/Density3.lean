import Basis.Asm.Density2

/-! # Density, part 3 (b2 helper): the window identity. For `s ∈ D_n`,
`|½ Σ_{(k,l) ∈ pairs n I} (ψk k * ψk l)(s) - 1| ≤ 3·3^{-I/2}` (from `psi_conv`). -/

namespace Basis
namespace Dens
open MeasureTheory Set

/-- ordered annulus pairs `(k,l)` with `max(k,l) ∈ {n-1,n}`, `|k-l| ≤ I` -/
def pairs (n I : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
    (fun q => n ≤ max q.1 q.2 + 1 ∧ q.1 ≤ q.2 + I ∧ q.2 ≤ q.1 + I)

lemma mem_pairs {n I : ℕ} {q : ℕ × ℕ} : q ∈ pairs n I ↔
    q.1 ≤ n ∧ q.2 ≤ n ∧ n ≤ max q.1 q.2 + 1 ∧ q.1 ≤ q.2 + I ∧ q.2 ≤ q.1 + I := by
  simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega

lemma pairs_card (n I : ℕ) : (pairs n I).card ≤ 4 * I + 8 := by
  have hsub : pairs n I ⊆ ((Finset.Icc (n - 1) n) ×ˢ (Finset.Icc (n - 1 - I) n)) ∪
      ((Finset.Icc (n - 1 - I) n) ×ˢ (Finset.Icc (n - 1) n)) := by
    intro q hq
    rw [mem_pairs] at hq
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_Icc]
    rcases le_total q.2 q.1 with h | h
    · left; rw [max_eq_left h] at hq; omega
    · right; rw [max_eq_right h] at hq; omega
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  simp only [Finset.card_product, Nat.card_Icc]
  have h1 : n + 1 - (n - 1) ≤ 2 := by omega
  have h2 : n + 1 - (n - 1 - I) ≤ I + 2 := by omega
  have := Nat.mul_le_mul h1 h2
  have := Nat.mul_le_mul h2 h1
  omega

lemma ann_unique {x : ℝ} {k k' : ℕ} (h1 : (3:ℝ) ^ k ≤ x) (h2 : x < 3 ^ (k + 1))
    (h1' : (3:ℝ) ^ k' ≤ x) (h2' : x < 3 ^ (k' + 1)) : k = k' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : (3:ℝ) ^ (k + 1) ≤ 3 ^ k' := pow_le_pow_right₀ (by norm_num) h
    linarith
  · have : (3:ℝ) ^ (k' + 1) ≤ 3 ^ k := pow_le_pow_right₀ (by norm_num) h
    linarith

lemma psi_ii0 {δ : ℝ} (hδ : 0 ≤ δ) : IntervalIntegrable ψ volume 0 δ := by
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
    (g := fun x => 2 * Real.sqrt (2 / Real.pi) * Real.sqrt x)
    (by fun_prop : Continuous fun x : ℝ => 2 * Real.sqrt (2 / Real.pi) * Real.sqrt x).continuousOn
  · intro x hx; rw [min_eq_left hδ, max_eq_right hδ] at hx; exact Gm_deriv x hx.1
  · intro x _; exact psi_nonneg x

lemma psi_mass0 {δ : ℝ} (hδ : 0 ≤ δ) : ∫ x in (0:ℝ)..δ, ψ x ≤ 2 * √δ := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδ
    (by fun_prop : Continuous fun x : ℝ => 2 * Real.sqrt (2 / Real.pi) * Real.sqrt x).continuousOn
    (fun x hx => Gm_deriv x hx.1) (psi_ii0 hδ)]
  simp only [Real.sqrt_zero, mul_zero, sub_zero]
  have := c_le_one; have := Real.sqrt_nonneg δ
  nlinarith

/-- indicator weight of the pair `q` at `x` -/
noncomputable def wt (s : ℝ) (q : ℕ × ℕ) : ℝ → ℝ :=
  ((Ico ((3:ℝ) ^ q.1) (3 ^ (q.1 + 1))) ∩ ((fun x => s - x) ⁻¹' Ico ((3:ℝ) ^ q.2) (3 ^ (q.2 + 1)))).indicator
    (fun _ => 1)

lemma wt_meas (s : ℝ) (q : ℕ × ℕ) : MeasurableSet ((Ico ((3:ℝ) ^ q.1) (3 ^ (q.1 + 1))) ∩
    ((fun x => s - x) ⁻¹' Ico ((3:ℝ) ^ q.2) (3 ^ (q.2 + 1)))) :=
  measurableSet_Ico.inter (measurableSet_Ico.preimage (measurable_const.sub measurable_id))

lemma wt_nonneg (s : ℝ) (q : ℕ × ℕ) (x : ℝ) : 0 ≤ wt s q x := by
  unfold wt; by_cases h : x ∈ (Ico ((3:ℝ) ^ q.1) (3 ^ (q.1 + 1))) ∩
    ((fun x => s - x) ⁻¹' Ico ((3:ℝ) ^ q.2) (3 ^ (q.2 + 1)))
  · rw [indicator_of_mem h]; norm_num
  · rw [indicator_of_notMem h]

lemma wt_eq (s : ℝ) (q : ℕ × ℕ) (x : ℝ) : wt s q x =
    if x ∈ Ico ((3:ℝ) ^ q.1) (3 ^ (q.1 + 1)) ∧ s - x ∈ Ico ((3:ℝ) ^ q.2) (3 ^ (q.2 + 1))
    then 1 else 0 := by
  unfold wt; simp only [indicator, mem_inter_iff, mem_preimage]

/-- `ψ x ψ (s - x)` -/
noncomputable def Fs (s x : ℝ) : ℝ := ψ x * ψ (s - x)

theorem psi_window {n I : ℕ} (hI : 1 ≤ I) (hIn : I ≤ n) {s : ℝ} (hs1 : (3:ℝ) ^ n ≤ s)
    (hs2 : s < 3 ^ (n + 1)) :
    |(∑ q ∈ pairs n I, cv (ψk q.1) (ψk q.2) s) / 2 - 1| ≤ 3 * (√3)⁻¹ ^ I := by
  classical
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs1
  obtain ⟨F, hF⟩ : ∃ F, F = Fs s := ⟨_, rfl⟩
  have hFs : F = fun x => ψ x * ψ (s - x) := by rw [hF]; rfl
  clear hF
  have Fs0 : ∀ x, 0 ≤ F x := fun x => by rw [hFs]; exact mul_nonneg (psi_nonneg _) (psi_nonneg _)
  have Fsind : F = (Ioc 0 s).indicator F := by
    funext x
    by_cases hx : x ∈ Ioc 0 s
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
      simp only [hFs, ψ]
      rcases hx with hx | hx
      · rw [if_neg (not_lt.2 hx), zero_mul]
      · rw [if_neg (by linarith : ¬ (0 < s - x)), mul_zero]
  have hii : IntervalIntegrable F volume 0 s := by
    rw [hFs]; exact psi_conv_intervalIntegrable s hs0
  have Fsint : Integrable F := by
    rw [Fsind, integrable_indicator_iff measurableSet_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hs0.le).1 hii
  have Fs2 : ∫ x, F x = 2 := by
    rw [Fsind, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hs0.le,
      hFs]
    exact psi_conv s hs0
  -- pair terms
  have hwint : ∀ q, Integrable (fun x => wt s q x * F x) := fun q =>
    Fsint.bdd_mul ((measurable_const.indicator (wt_meas s q)).aestronglyMeasurable)
      (c := 1) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (wt_nonneg s q x)]
        unfold wt; by_cases h : x ∈ (Ico ((3:ℝ) ^ q.1) (3 ^ (q.1 + 1))) ∩
          ((fun x => s - x) ⁻¹' Ico ((3:ℝ) ^ q.2) (3 ^ (q.2 + 1)))
        · rw [indicator_of_mem h]
        · rw [indicator_of_notMem h]; norm_num)
  have hcv : ∀ q, cv (ψk q.1) (ψk q.2) s = ∫ x, wt s q x * F x := by
    intro q; unfold cv; congr 1; funext x
    rw [wt_eq, hFs]; simp only [ψk, indicator]
    by_cases h1 : x ∈ Ico ((3:ℝ) ^ q.1) (3 ^ (q.1 + 1)) <;>
      by_cases h2 : s - x ∈ Ico ((3:ℝ) ^ q.2) (3 ^ (q.2 + 1)) <;> simp [h1, h2]
  have hW : ∀ x, (fun x => ∑ q ∈ pairs n I, wt s q x) x = ∑ q ∈ pairs n I, wt s q x :=
    fun x => rfl
  have hsum : ∑ q ∈ pairs n I, cv (ψk q.1) (ψk q.2) s =
      ∫ x, (∑ q ∈ pairs n I, wt s q x) * F x := by
    simp_rw [hcv, Finset.sum_mul]
    rw [integral_finsetSum _ (fun q _ => hwint q)]
  have hWint : Integrable (fun x => (∑ q ∈ pairs n I, wt s q x) * F x) := by
    simp_rw [Finset.sum_mul]; exact integrable_finset_sum _ (fun q _ => hwint q)
  have W0 : ∀ x, 0 ≤ ∑ q ∈ pairs n I, wt s q x :=
    fun x => Finset.sum_nonneg fun q _ => wt_nonneg s q x
  have W1 : ∀ x, ∑ q ∈ pairs n I, wt s q x ≤ 1 := by
    intro x
    by_cases hex : ∃ q ∈ pairs n I, x ∈ Ico ((3:ℝ) ^ q.1) (3 ^ (q.1 + 1)) ∧
        s - x ∈ Ico ((3:ℝ) ^ q.2) (3 ^ (q.2 + 1))
    · obtain ⟨q0, hq0, hx0⟩ := hex
      rw [Finset.sum_eq_single q0]
      · rw [wt_eq, if_pos hx0]
      · intro q _ hq
        rw [wt_eq, if_neg]
        rintro ⟨h1, h2⟩
        exact hq (Prod.ext (ann_unique h1.1 h1.2 hx0.1.1 hx0.1.2)
          (ann_unique h2.1 h2.2 hx0.2.1 hx0.2.2))
      · intro h; exact absurd hq0 h
    · push_neg at hex
      rw [Finset.sum_eq_zero fun q hq => by
        rw [wt_eq, if_neg]; rintro ⟨h1, h2⟩; exact hex q hq h1 h2]
      norm_num
  -- the cut-off `δ = s 3^{-I}`
  set t : ℝ := (√3)⁻¹ ^ I with ht
  have t0 : 0 < t := by positivity
  have t2I : t ^ 2 * 3 ^ I = 1 := by
    have h2 : ((√3)⁻¹) ^ 2 = 1 / 3 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [ht, ← pow_mul, mul_comm I 2, pow_mul, h2, ← mul_pow]; norm_num
  have h3I : (3:ℝ) ≤ 3 ^ I := by
    calc (3:ℝ) = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ I := pow_le_pow_right₀ (by norm_num) hI
  have t2 : t ^ 2 ≤ 1 / 3 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 3)]; nlinarith
  set δ := s * t ^ 2 with hδ
  have δs : δ * 3 ^ I = s := by rw [hδ, mul_assoc, t2I, mul_one]
  have δ1 : 1 ≤ δ := by
    have : (3:ℝ) ^ I ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) hIn
    nlinarith
  have δs3 : δ ≤ s / 3 := by rw [hδ]; rw [le_div_iff₀ (by norm_num : (0:ℝ) < 3)]; nlinarith
  -- in the middle, some pair is active
  have mid : ∀ x, δ ≤ x → x ≤ s - δ → 1 ≤ ∑ q ∈ pairs n I, wt s q x := by
    intro x hx1 hx2
    have hxs : 1 ≤ s - x := by linarith
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (δ1.trans hx1) (by norm_num : (1:ℝ) < 3)
    obtain ⟨l, hl1, hl2⟩ := exists_nat_pow_near hxs (by norm_num : (1:ℝ) < 3)
    have hq : (k, l) ∈ pairs n I := by
      rw [mem_pairs]
      have hkn : k ≤ n := by
        have : (3:ℝ) ^ k < 3 ^ (n + 1) := by linarith
        have := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 3)).1 this; omega
      have hln : l ≤ n := by
        have : (3:ℝ) ^ l < 3 ^ (n + 1) := by linarith
        have := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 3)).1 this; omega
      refine ⟨hkn, hln, ?_, ?_, ?_⟩
      · by_contra hc
        push_neg at hc
        have a1 : (3:ℝ) ^ (k + 1) ≤ 3 ^ (max k l + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have a2 : (3:ℝ) ^ (l + 1) ≤ 3 ^ (max k l + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have a3 : (3:ℝ) ^ (max k l + 1 + 1) ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [pow_succ _ (max k l + 1)] at a3
        linarith
      · by_contra hc
        push_neg at hc
        have a1 : (3:ℝ) ^ (l + 1) * 3 ^ I ≤ 3 ^ k := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        have a2 : (s - x) * 3 ^ I < 3 ^ (l + 1) * 3 ^ I :=
          mul_lt_mul_of_pos_right hl2 (by positivity)
        have a3 : δ * 3 ^ I ≤ (s - x) * 3 ^ I :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      · by_contra hc
        push_neg at hc
        have a1 : (3:ℝ) ^ (k + 1) * 3 ^ I ≤ 3 ^ l := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        have a2 : x * 3 ^ I < 3 ^ (k + 1) * 3 ^ I :=
          mul_lt_mul_of_pos_right hk2 (by positivity)
        have a3 : δ * 3 ^ I ≤ x * 3 ^ I := mul_le_mul_of_nonneg_right hx1 (by positivity)
        have : 0 < x := by linarith
        linarith
    have hw : wt s (k, l) x = 1 := by
      unfold wt; rw [indicator_of_mem]
      exact ⟨⟨hk1, hk2⟩, ⟨hl1, hl2⟩⟩
    rw [← hw]
    exact Finset.single_le_sum (f := fun q => wt s q x) (fun q _ => wt_nonneg s q x) hq
  -- the two tails
  set L : ℝ → ℝ := (Iio δ).indicator F with hL
  set L' : ℝ → ℝ := (Ioi (s - δ)).indicator F with hL'
  have Lint : Integrable L := Fsint.indicator measurableSet_Iio
  have L'int : Integrable L' := Fsint.indicator measurableSet_Ioi
  have LL' : ∫ x, L' x = ∫ x, L x := by
    rw [← integral_sub_left_eq_self L' (μ := volume) s]
    congr 1; funext x
    simp only [hL, hL', indicator, mem_Ioi, mem_Iio, hFs, sub_sub_cancel]
    by_cases h : x < δ
    · rw [if_pos (by linarith), if_pos h, mul_comm]
    · rw [if_neg (by linarith), if_neg h]
  have hpt : ∀ x, F x - (∑ q ∈ pairs n I, wt s q x) * F x ≤ L x + L' x := by
    intro x
    have hLn : 0 ≤ L x := by simp only [hL, indicator]; split_ifs; exacts [Fs0 x, le_rfl]
    have hL'n : 0 ≤ L' x := by simp only [hL', indicator]; split_ifs; exacts [Fs0 x, le_rfl]
    have hWF : 0 ≤ (∑ q ∈ pairs n I, wt s q x) * F x := mul_nonneg (W0 x) (Fs0 x)
    by_cases h1 : x < δ
    · have : L x = F x := by simp only [hL, indicator, mem_Iio, if_pos h1]
      linarith
    · by_cases h2 : s - δ < x
      · have : L' x = F x := by simp only [hL', indicator, mem_Ioi, if_pos h2]
        linarith
      · have := mid x (not_lt.1 h1) (not_lt.1 h2)
        nlinarith [Fs0 x]
  have hlow : 2 - ∑ q ∈ pairs n I, cv (ψk q.1) (ψk q.2) s ≤ 2 * ∫ x, L x := by
    have e1 : 2 - ∑ q ∈ pairs n I, cv (ψk q.1) (ψk q.2) s =
        ∫ x, (F x - (∑ q ∈ pairs n I, wt s q x) * F x) := by
      rw [hsum, ← Fs2, integral_sub Fsint hWint]
    have e2 : ∫ x, (L x + L' x) = 2 * ∫ x, L x := by rw [integral_add Lint L'int, LL']; ring
    rw [e1, ← e2]
    exact integral_mono (Fsint.sub hWint) (Lint.add L'int) hpt
  have hup : ∑ q ∈ pairs n I, cv (ψk q.1) (ψk q.2) s ≤ 2 := by
    rw [hsum, ← Fs2]
    exact integral_mono hWint Fsint fun x => by nlinarith [W1 x, Fs0 x, W0 x]
  -- bound on the tail
  have hLb : ∫ x, L x ≤ ψ (s - δ) * (2 * √δ) := by
    have hδ0 : 0 ≤ δ := by linarith
    have hind : Integrable ((Ioc 0 δ).indicator ψ) := by
      rw [integrable_indicator_iff measurableSet_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ0).1 (psi_ii0 hδ0)
    calc ∫ x, L x ≤ ∫ x, ψ (s - δ) * (Ioc 0 δ).indicator ψ x := by
          refine integral_mono Lint (hind.const_mul _) fun x => ?_
          simp only [hL, indicator, mem_Iio, mem_Ioc, hFs]
          by_cases h1 : x < δ
          · rw [if_pos h1]
            by_cases h0 : 0 < x
            · rw [if_pos ⟨h0, h1.le⟩, mul_comm (ψ (s - δ))]
              exact mul_le_mul_of_nonneg_left (psi_anti (by linarith) (by linarith))
                (psi_nonneg x)
            · rw [if_neg (fun h => h0 h.1)]
              simp only [ψ, if_neg h0, zero_mul, mul_zero, le_refl]
          · rw [if_neg h1]
            split_ifs
            · exact mul_nonneg (psi_nonneg _) (psi_nonneg _)
            · simp
      _ = ψ (s - δ) * ∫ x in (0:ℝ)..δ, ψ x := by
          rw [integral_const_mul, integral_indicator measurableSet_Ioc,
            intervalIntegral.integral_of_le hδ0]
      _ ≤ ψ (s - δ) * (2 * √δ) := mul_le_mul_of_nonneg_left (psi_mass0 hδ0) (psi_nonneg _)
  have hfin : ψ (s - δ) * (2 * √δ) ≤ 3 * t := by
    have hsd : 0 < s - δ := by linarith
    have hsq : √δ = √s * t := by
      rw [hδ, Real.sqrt_mul hs0.le, Real.sqrt_sq t0.le]
    have a := Real.sqrt_pos.2 hs0
    have b := Real.sqrt_pos.2 hsd
    have a2 := Real.sq_sqrt hs0.le
    have b2 := Real.sq_sqrt hsd.le
    have hab : 2 * √s ≤ 3 * √(s - δ) := by nlinarith
    calc ψ (s - δ) * (2 * √δ) ≤ 1 / √(s - δ) * (2 * √δ) :=
          mul_le_mul_of_nonneg_right (psi_le hsd) (by positivity)
      _ = (2 * √s) / √(s - δ) * t := by rw [hsq]; field_simp
      _ ≤ 3 * t := by
          gcongr
          rw [div_le_iff₀ b]; linarith
  rw [abs_le]; constructor <;> linarith

end Dens
end Basis
