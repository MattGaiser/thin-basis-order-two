import Basis.Asm.Assign17

/-! # Stage D, part 18: sup bound of the star deficit; `∫_{D_n} Φ ≤ DC ξ_{i+1} 3^n` -/

namespace Basis
open Classical MeasureTheory

namespace Asg
namespace ACtx
variable (C : ACtx)

lemma d_win (H : C.Hyp) {c i n : ℕ} {W : ℕ × ℕ} (hW : C.vld c W) (h : n ≤ W.1 + C.I i + 1) :
    C.d c W ≤ |(C.cs c).H| * √3 ^ (C.I i + 1) / √3 ^ n := by
  have hd := C.d_le H hW
  have h1' : (1:ℝ) ≤ √3 := by rw [Real.one_le_sqrt]; norm_num
  have key : √3 ^ n ≤ √3 ^ W.1 * √3 ^ (C.I i + 1) := by
    rw [← pow_add]; exact pow_le_pow_right₀ h1' (by omega)
  have s1 : (0:ℝ) < √3 ^ W.1 := by positivity
  rw [le_div_iff₀ (by positivity)]
  calc C.d c W * √3 ^ n ≤ ((C.cs c).H / √3 ^ W.1) * (√3 ^ W.1 * √3 ^ (C.I i + 1)) :=
        mul_le_mul hd key (by positivity) (le_trans (C.d_pos H hW).le hd)
    _ = (C.cs c).H * √3 ^ (C.I i + 1) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

/-- sup bound of the star part -/
lemma Ast_le (H : C.Hyp) {i n : ℕ} (s : ℝ) :
    C.Ast i n s ≤ 4 * spMax C.hRL C.p C.sp i * (|(C.cs i).H| * √3 ^ (C.I i + 1)) *
      (((C.I i + 2) * (C.cs i).V : ℕ) : ℝ) * ((C.I i : ℝ) + 2) * C.p.ξ (i+1) := by
  have hsp : (0:ℝ) ≤ spMax C.hRL C.p C.sp i := Nat.cast_nonneg _
  have hξ := (H.dh.ξpos (i+1)).le
  set E : ℕ × ℕ → ℝ := fun U => if C.inB i U.1 then
    ∑ σ ∈ Finset.range (C.p.Kc i), C.eps H i U.1 U.2 σ else 0
  have hE0 : ∀ U ∈ C.win i n, 0 ≤ E U := by
    intro U hU
    simp only [E]; split_ifs
    · refine Finset.sum_nonneg (fun σ hσ => C.eps_nonneg H ?_ (Finset.mem_range.1 hσ))
      simp only [win, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hU
      obtain ⟨k, -, a, ha, rfl⟩ := hU; exact ha
    · exact le_rfl
  set D := |(C.cs i).H| * √3 ^ (C.I i + 1) / √3 ^ n
  have hD : 0 ≤ D := by positivity
  -- termwise
  have hterm : ∀ e ∈ C.Eref i n, ∑ r ∈ Finset.range (C.R1 i n e.1 e.2),
      max 0 (C.Tf i n e.1 e.2 r s - C.mb i n e.1 e.2 * C.Fst i n e.1 e.2 r s) ≤
      4 * spMax C.hRL C.p C.sp i * D * E e.1 := by
    intro e he
    have he' := he
    simp only [Eref, Finset.mem_filter] at he'
    obtain ⟨-, hp, hBU, hBW⟩ := he'
    obtain ⟨hU, hW⟩ := C.ad_vld hp.2.1.1
    obtain ⟨a1, a2, a3, a4⟩ := C.el_ann H hp.2.1
    have hdW := C.d_win H hW a4
    refine le_trans (Finset.sum_le_sum (fun r hr => C.star_pt H he (Finset.mem_range.1 hr) s)) ?_
    rw [← Finset.mul_sum]
    have hL := C.L1_pos H hp.2.1
    have e1 : ∑ r ∈ Finset.range (C.R1 i n e.1 e.2), ∑ j ∈ Finset.range (C.L1 i n e.1 e.2),
        C.eps H i e.1.1 e.1.2 (r * C.L1 i n e.1 e.2 + j) =
        ∑ m ∈ Finset.range (C.R1 i n e.1 e.2 * C.L1 i n e.1 e.2), C.eps H i e.1.1 e.1.2 m :=
      (sum_range_mul _ _ _).symm
    rw [e1]
    have e2 : ∑ m ∈ Finset.range (C.R1 i n e.1 e.2 * C.L1 i n e.1 e.2), C.eps H i e.1.1 e.1.2 m ≤
        E e.1 := by
      simp only [E, if_pos hBU]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.range_mono (C.R1L_le H hp.2.1)
      · intro m hm _; exact C.eps_nonneg H hU (Finset.mem_range.1 hm)
    have e3 : 0 ≤ ∑ m ∈ Finset.range (C.R1 i n e.1 e.2 * C.L1 i n e.1 e.2), C.eps H i e.1.1 e.1.2 m :=
      Finset.sum_nonneg (fun m hm => C.eps_nonneg H hU
        (lt_of_lt_of_le (Finset.mem_range.1 hm) (C.R1L_le H hp.2.1)))
    have hdW0 := (C.d_pos H hW).le
    calc 4 * spMax C.hRL C.p C.sp i * C.d i e.2 *
          ∑ m ∈ Finset.range (C.R1 i n e.1 e.2 * C.L1 i n e.1 e.2), C.eps H i e.1.1 e.1.2 m
        ≤ 4 * spMax C.hRL C.p C.sp i * D *
          ∑ m ∈ Finset.range (C.R1 i n e.1 e.2 * C.L1 i n e.1 e.2), C.eps H i e.1.1 e.1.2 m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdW (by positivity)) e3
      _ ≤ 4 * spMax C.hRL C.p C.sp i * D * E e.1 :=
          mul_le_mul_of_nonneg_left e2 (by positivity)
  unfold Ast
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.mul_sum]
  -- sum over star edges ≤ |win| · ∑_U E U
  have hsub : ∑ e ∈ C.Eref i n, E e.1 ≤ ∑ e ∈ C.win i n ×ˢ C.win i n, E e.1 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun e he _ => hE0 e.1 (Finset.mem_product.1 he).1)
  rw [Finset.sum_product] at hsub
  simp only [Finset.sum_const, nsmul_eq_mul] at hsub
  have hwin : ((C.win i n).card : ℝ) ≤ (((C.I i + 2) * (C.cs i).V : ℕ) : ℝ) := by
    exact_mod_cast C.card_win H i n
  have hsumE : ∑ U ∈ C.win i n, E U ≤ ((C.I i : ℝ) + 2) * (C.p.ξ (i+1) * √3 ^ n) := by
    rw [C.win_dec]
    have hk : ∀ k ∈ C.Wk i n, ∑ a ∈ Finset.range (C.nO i k), E (k, a) ≤ C.p.ξ (i+1) * √3 ^ n := by
      intro k hk
      have hkn : k ≤ n := (Finset.mem_Icc.1 hk).2
      have h1' : (1:ℝ) ≤ √3 := by rw [Real.one_le_sqrt]; norm_num
      have hpow : √3 ^ k ≤ √3 ^ n := pow_le_pow_right₀ h1' hkn
      by_cases hB : C.inB i k
      · simp only [E, if_pos hB]
        exact le_trans (C.eps_spec H hB).1 (mul_le_mul_of_nonneg_left hpow hξ)
      · simp only [E, if_neg hB, Finset.sum_const_zero]; positivity
    refine le_trans (Finset.sum_le_sum hk) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : (C.Wk i n).card ≤ C.I i + 2 := by unfold Wk; rw [Nat.card_Icc]; omega
    exact_mod_cast this
  have hE1 : ∑ e ∈ C.Eref i n, E e.1 ≤ (((C.I i + 2) * (C.cs i).V : ℕ) : ℝ) *
      (((C.I i : ℝ) + 2) * (C.p.ξ (i+1) * √3 ^ n)) := by
    refine hsub.trans ?_
    have h0 : 0 ≤ ∑ U ∈ C.win i n, E U := Finset.sum_nonneg hE0
    calc ∑ U ∈ C.win i n, ((C.win i n).card : ℝ) * E U = ((C.win i n).card : ℝ) *
          ∑ U ∈ C.win i n, E U := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul hwin hsumE h0 (by positivity)
  have hs : (0:ℝ) < √3 ^ n := by positivity
  calc 4 * spMax C.hRL C.p C.sp i * D * ∑ e ∈ C.Eref i n, E e.1
      ≤ 4 * spMax C.hRL C.p C.sp i * D * ((((C.I i + 2) * (C.cs i).V : ℕ) : ℝ) *
        (((C.I i : ℝ) + 2) * (C.p.ξ (i+1) * √3 ^ n))) :=
        mul_le_mul_of_nonneg_left hE1 (by positivity)
    _ = _ := by simp only [D]; field_simp

lemma ovl_cont (a b : Step) : Continuous (fun s => ovl a b s) := by
  have : (fun s => ovl a b s) = (⟨a.lo, a.hi, 1⟩ : Step).conv ⟨b.lo, b.hi, 1⟩ := by
    funext s; exact ovl_eq_conv a b s
  rw [this]; exact Step.conv_continuous _ _

lemma Ast_cont (i n : ℕ) : Continuous (C.Ast i n) := by
  unfold Ast
  refine continuous_finset_sum _ (fun e _ => continuous_finset_sum _ (fun r _ => ?_))
  refine continuous_const.max ?_
  refine Continuous.sub ?_ (continuous_const.mul ?_)
  · unfold Tf; exact continuous_const.mul (Step.conv_continuous _ _)
  · unfold Fst; exact continuous_finset_sum _ (fun x _ => continuous_const.mul (ovl_cont _ _))

lemma A2_cont (i n : ℕ) : Continuous (C.A2 i n) := by
  unfold A2
  refine continuous_finset_sum _ (fun k _ => continuous_finset_sum _ (fun l _ => ?_))
  split_ifs
  · refine continuous_finset_sum _ (fun a _ => continuous_finset_sum _ (fun σ _ =>
      continuous_finset_sum _ (fun b _ => continuous_finset_sum _ (fun τ _ => ?_))))
    refine Continuous.add ((Step.conv_continuous _ _).sub (continuous_finset_sum _ (fun x _ =>
      continuous_finset_sum _ (fun y _ => Step.conv_continuous _ _)))).abs ?_
    exact continuous_finset_sum _ (fun x _ => continuous_finset_sum _ (fun y _ => by
      split_ifs
      · exact continuous_const
      · exact Step.conv_continuous _ _))
  · exact continuous_const

lemma Phi_cont (i n : ℕ) : Continuous (C.Phi i n) :=
  (continuous_const.mul (C.A2_cont i n)).add (C.Ast_cont i n)

lemma Phi_nonneg (H : C.Hyp) (i n : ℕ) (s : ℝ) : 0 ≤ C.Phi i n s := by
  unfold Phi
  have := C.A2_nonneg H i n s; have := C.Ast_nonneg i n s
  have : (0:ℝ) ≤ spMax C.hRL C.p C.sp i := Nat.cast_nonneg _
  positivity

/-- **Lemma 6.2** (integral form): `∫_{D_n} Φ ≤ DC · ξ_{i+1} · 3^n` -/
lemma integral_Phi (H : C.Hyp) {i n : ℕ} :
    ∫ s in Set.Ico ((3:ℝ) ^ n) ((3:ℝ) ^ (n+1)), C.Phi i n s ≤
      DC C.hRL C.p C.sp i * C.p.ξ (i+1) * 3 ^ n := by
  have hsp : (0:ℝ) ≤ spMax C.hRL C.p C.sp i := Nat.cast_nonneg _
  have hξ := (H.dh.ξpos (i+1)).le
  have hIo : ∀ f : ℝ → ℝ, Continuous f → IntegrableOn f (Set.Ico ((3:ℝ) ^ n) ((3:ℝ) ^ (n+1))) :=
    fun f hf => (hf.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
  unfold Phi
  rw [integral_add, integral_const_mul]
  rotate_left
  · exact hIo _ (continuous_const.mul (C.A2_cont i n))
  · exact hIo _ (C.Ast_cont i n)
  have h1 : ∫ s in Set.Ico ((3:ℝ) ^ n) ((3:ℝ) ^ (n+1)), C.A2 i n s ≤
      2 * ((C.I i : ℝ) + 2) ^ 2 * C.p.ξ (i+1) * 3 ^ n :=
    le_trans (setIntegral_le_integral (C.int_A2 i n)
      (Filter.Eventually.of_forall (C.A2_nonneg H i n))) (C.integral_A2 H)
  set K := 4 * spMax C.hRL C.p C.sp i * (|(C.cs i).H| * √3 ^ (C.I i + 1)) *
      (((C.I i + 2) * (C.cs i).V : ℕ) : ℝ) * ((C.I i : ℝ) + 2) * C.p.ξ (i+1)
  have h2 : ∫ s in Set.Ico ((3:ℝ) ^ n) ((3:ℝ) ^ (n+1)), C.Ast i n s ≤ K * (2 * 3 ^ n) := by
    have hv : volume.real (Set.Ico ((3:ℝ) ^ n) ((3:ℝ) ^ (n+1))) = 2 * 3 ^ n := by
      have hp3 : (0:ℝ) < 3 ^ n := by positivity
      have hle : (0:ℝ) ≤ 3 ^ (n+1) - 3 ^ n := by rw [pow_succ]; nlinarith
      rw [Real.volume_real_Ico, max_eq_left hle]
      ring
    calc _ ≤ ∫ s in Set.Ico ((3:ℝ) ^ n) ((3:ℝ) ^ (n+1)), K :=
          setIntegral_mono_on (hIo _ (C.Ast_cont i n)) (integrableOn_const (by
            simp [Real.volume_Ico])) measurableSet_Ico (fun s _ => C.Ast_le H s)
      _ = K * (2 * 3 ^ n) := by rw [setIntegral_const, smul_eq_mul, hv, mul_comm]
  -- constants
  set S : ℝ := (((C.I i + 3) * ((cst C.hRL C.p i).V + 1) : ℕ) : ℝ)
  set Hm := |(cst C.hRL C.p i).H| + 1
  have hS1 : ((C.I i : ℝ) + 2) ≤ S := by
    simp only [S]; push_cast
    have := (Nat.cast_nonneg (α := ℝ) (cst C.hRL C.p i).V)
    nlinarith
  have hS2 : (((C.I i + 2) * (C.cs i).V : ℕ) : ℝ) ≤ S := by
    simp only [S, ACtx.cs]; push_cast
    have := (Nat.cast_nonneg (α := ℝ) (cst C.hRL C.p i).V)
    nlinarith
  have hHm : |(C.cs i).H| ≤ Hm := by
    simp only [Hm, ACtx.cs]; linarith
  have hHm1 : 1 ≤ Hm := by
    simp only [Hm]; have := abs_nonneg (cst C.hRL C.p i).H; linarith
  have h3 : √3 ^ (C.I i + 1) ≤ (3:ℝ) ^ (C.I i + 1) :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (by rw [Real.sqrt_le_left (by norm_num)]; norm_num) _
  have h31 : (1:ℝ) ≤ 3 ^ (C.I i + 1) := one_le_pow₀ (by norm_num)
  have hSn : 0 ≤ S := by positivity
  have hpn : (0:ℝ) < 3 ^ n := by positivity
  have hDC : DC C.hRL C.p C.sp i * C.p.ξ (i+1) * 3 ^ n =
      100 * spMax C.hRL C.p C.sp i * S ^ 2 * Hm * 3 ^ (C.I i + 1) * C.p.ξ (i+1) * 3 ^ n := by
    unfold DC; simp only [S, Hm, ACtx.I]
  rw [hDC]
  have hA : 2 * spMax C.hRL C.p C.sp i * (2 * ((C.I i : ℝ) + 2) ^ 2 * C.p.ξ (i+1) * 3 ^ n) ≤
      4 * spMax C.hRL C.p C.sp i * (S ^ 2 * Hm * 3 ^ (C.I i + 1)) * C.p.ξ (i+1) * 3 ^ n := by
    have : ((C.I i : ℝ) + 2) ^ 2 ≤ S ^ 2 * Hm * 3 ^ (C.I i + 1) := by
      have h0 : (0:ℝ) ≤ (C.I i : ℝ) + 2 := by positivity
      calc ((C.I i : ℝ) + 2) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ h0 hS1 2
        _ = S ^ 2 * 1 * 1 := by ring
        _ ≤ S ^ 2 * Hm * 3 ^ (C.I i + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hHm1 (by positivity)) h31 (by norm_num)
              (by positivity)
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 4 * spMax C.hRL C.p C.sp i * C.p.ξ (i+1) *
      3 ^ n by positivity)
    nlinarith
  have hB : K * (2 * 3 ^ n) ≤ 8 * spMax C.hRL C.p C.sp i * (S ^ 2 * Hm * 3 ^ (C.I i + 1)) *
      C.p.ξ (i+1) * 3 ^ n := by
    have hx : |(C.cs i).H| * √3 ^ (C.I i + 1) * ((((C.I i + 2) * (C.cs i).V : ℕ) : ℝ) *
        ((C.I i : ℝ) + 2)) ≤ Hm * 3 ^ (C.I i + 1) * (S * S) :=
      mul_le_mul (mul_le_mul hHm h3 (by positivity) (by positivity))
        (mul_le_mul hS2 hS1 (by positivity) hSn) (by positivity) (by positivity)
    have := mul_le_mul_of_nonneg_left hx (show 0 ≤ 8 * spMax C.hRL C.p C.sp i * C.p.ξ (i+1) *
      3 ^ n by positivity)
    simp only [K]; nlinarith
  have hC : 4 * spMax C.hRL C.p C.sp i * (S ^ 2 * Hm * 3 ^ (C.I i + 1)) * C.p.ξ (i+1) * 3 ^ n +
      8 * spMax C.hRL C.p C.sp i * (S ^ 2 * Hm * 3 ^ (C.I i + 1)) * C.p.ξ (i+1) * 3 ^ n ≤
      100 * spMax C.hRL C.p C.sp i * S ^ 2 * Hm * 3 ^ (C.I i + 1) * C.p.ξ (i+1) * 3 ^ n := by
    have : 0 ≤ spMax C.hRL C.p C.sp i * (S ^ 2 * Hm * 3 ^ (C.I i + 1)) * C.p.ξ (i+1) * 3 ^ n := by
      positivity
    nlinarith
  have h2sp : (0:ℝ) ≤ 2 * (spMax C.hRL C.p C.sp i : ℝ) := mul_nonneg (by norm_num) hsp
  have hX := mul_le_mul_of_nonneg_left h1 h2sp
  linarith [hX, h2, hA, hB, hC]

end ACtx
end Asg
end Basis
