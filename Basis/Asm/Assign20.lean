import Basis.Asm.Assign19

/-! # Stage D, part 20: Lipschitz bound of the star part; `Φ` is `LipDc/3^n`-Lipschitz -/

namespace Basis
open Classical MeasureTheory

namespace Asg
namespace ACtx
variable (C : ACtx)

lemma lip_ovl (a b : Step) : LipB (fun s => ovl a b s) 2 := by
  have e : (fun s => ovl a b s) = (⟨a.lo, a.hi, 1⟩ : Step).conv ⟨b.lo, b.hi, 1⟩ := by
    funext s; exact ovl_eq_conv a b s
  rw [e]
  have := LipB.conv_le (⟨a.lo, a.hi, 1⟩ : Step) ⟨b.lo, b.hi, 1⟩ (κ := 1) (by simp)
  simpa using this

lemma lip_Ast (H : C.Hyp) (i n : ℕ) :
    LipB (C.Ast i n) ((((C.I i + 2) * (C.cs i).V : ℕ) : ℝ) ^ 2 * C.p.Kc i *
      (spMax C.hRL C.p C.sp i * C.kap i n * (4 + 8 * ((C.cs (i+1)).V : ℝ)))) := by
  have hκ := C.kap_nonneg i n
  have hsp : (0:ℝ) ≤ spMax C.hRL C.p C.sp i := Nat.cast_nonneg _
  set V' : ℝ := ((C.cs (i+1)).V : ℝ)
  have hV' : 0 ≤ V' := Nat.cast_nonneg _
  set M := spMax C.hRL C.p C.sp i * C.kap i n * (4 + 8 * V')
  have hM : 0 ≤ M := by positivity
  have hI : (100:ℝ) ≤ C.I i := by exact_mod_cast C.I_ge H i
  have hq : (1 + 4 / (C.I i : ℝ)) ^ 2 ≤ 2 := by
    have : 4 / (C.I i : ℝ) ≤ 1 / 25 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith [show 0 ≤ 4 / (C.I i : ℝ) by positivity]
  have hterm : ∀ e ∈ C.Eref i n, ∀ r ∈ Finset.range (C.R1 i n e.1 e.2),
      LipB (fun s => max 0 (C.Tf i n e.1 e.2 r s - C.mb i n e.1 e.2 * C.Fst i n e.1 e.2 r s)) M := by
    intro e he r _
    have he' := he
    simp only [Eref, Finset.mem_filter] at he'
    obtain ⟨-, hp, hBU, hBW⟩ := he'
    obtain ⟨hU, hW⟩ := C.ad_vld hp.2.1.1
    obtain ⟨a1, a2, a3, a4⟩ := C.el_ann H hp.2.1
    have hm : (0:ℝ) ≤ C.mb i n e.1 e.2 := Nat.cast_nonneg _
    have hmle : (C.mb i n e.1 e.2 : ℝ) ≤ spMax C.hRL C.p C.sp i := by
      exact_mod_cast C.prm_le H (C.bobj_OK H hp.2.1)
    have hdd := C.dd_kap H hU hW (Or.inl rfl) (Or.inl rfl) a3 a4
    have hdU := C.d_pos H hU; have hdW := C.d_pos H hW
    -- Tf
    have hTf : LipB (fun s => C.Tf i n e.1 e.2 r s) (4 * spMax C.hRL C.p C.sp i * C.kap i n) := by
      have h1 := LipB.cmul (C.mb i n e.1 e.2 * (1 + 4 / (C.I i : ℝ)) ^ 2 * C.d i e.2)
        (LipB.conv_le (C.Jst i n e.1 e.2 r) (C.W1 i e.2) (κ := C.d i e.1)
          (by simp only [Jst, W1, mul_one]; rw [abs_of_pos hdU]))
      refine h1.mono ?_
      rw [abs_of_nonneg (by positivity)]
      calc C.mb i n e.1 e.2 * (1 + 4 / (C.I i : ℝ)) ^ 2 * C.d i e.2 * (2 * C.d i e.1)
          = 2 * (C.mb i n e.1 e.2 * (1 + 4 / (C.I i : ℝ)) ^ 2) * (C.d i e.1 * C.d i e.2) := by ring
        _ ≤ 2 * (spMax C.hRL C.p C.sp i * 2) * C.kap i n := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hmle hq (by positivity) hsp)
              (by norm_num)) hdd (by positivity) (by positivity)
        _ = _ := by ring
    -- Fst
    have hF : LipB (fun s => C.Fst i n e.1 e.2 r s) (V' * (8 * C.kap i n)) := by
      unfold Fst
      have hc : ((C.grp3 i n e.1 e.2 r).card : ℝ) ≤ V' := by
        have h := C.card_children H (ℓ := i) (U := e.1) (C.grp3 i n e.1 e.2 r)
          (fun x hx => (Finset.mem_filter.1 hx).2.1)
        simp only [V']; exact_mod_cast h
      refine (LipB.sum_card _ (fun x hx => ?_)).mono (mul_le_mul_of_nonneg_right hc (by positivity))
      have hx' := (Finset.mem_filter.1 hx).2
      have vx := hx'.1.1
      have ex : x.1 = e.1.1 := by rw [← hx'.1.2.2]; rfl
      have hdx := C.dd_kap H vx hW (Or.inr rfl) (Or.inl rfl) (by rw [ex]; exact a3) a4
      have t1 := C.tt_le H vx; have t2 := C.tt_le H hW
      have := LipB.cmul (C.tt (i+1) x * C.tt i e.2) (lip_ovl (C.st (i+1) x) (C.st i e.2))
      refine this.mono ?_
      rw [abs_of_nonneg (mul_nonneg (C.tt_pos H vx).le (C.tt_pos H hW).le)]
      have : C.tt (i+1) x * C.tt i e.2 ≤ 4 * (C.d (i+1) x * C.d i e.2) := by
        have := mul_le_mul t1 t2 (C.tt_pos H hW).le (by have := C.d_pos H vx; positivity)
        linarith
      nlinarith
    have hmF := LipB.cmul (C.mb i n e.1 e.2) hF
    refine ((hTf.sub hmF).max0).mono ?_
    rw [abs_of_nonneg hm]
    have : (C.mb i n e.1 e.2 : ℝ) * (V' * (8 * C.kap i n)) ≤
        spMax C.hRL C.p C.sp i * (V' * (8 * C.kap i n)) :=
      mul_le_mul_of_nonneg_right hmle (by positivity)
    simp only [M]; nlinarith
  unfold Ast
  have hwin : ((C.Eref i n).card : ℝ) ≤ (((C.I i + 2) * (C.cs i).V : ℕ) : ℝ) ^ 2 := by
    have : (C.Eref i n).card ≤ ((C.I i + 2) * (C.cs i).V) ^ 2 := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_product, sq]
      exact Nat.mul_le_mul (C.card_win H i n) (C.card_win H i n)
    exact_mod_cast this
  refine (LipB.sum_card _ (fun e he => (LipB.sum_card _ (hterm e he)).mono
    (mul_le_mul_of_nonneg_right (show ((Finset.range (C.R1 i n e.1 e.2)).card : ℝ) ≤ C.p.Kc i by
      rw [Finset.card_range]
      exact_mod_cast C.R1_le_Kc H (Finset.mem_filter.1 he).2.1.2.1) hM))).mono ?_
  calc ((C.Eref i n).card : ℝ) * (C.p.Kc i * M) ≤
      (((C.I i + 2) * (C.cs i).V : ℕ) : ℝ) ^ 2 * (C.p.Kc i * M) :=
        mul_le_mul_of_nonneg_right hwin (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 400000 in
lemma lip_arith {I V V' Kc sp κ : ℝ} (hI : 0 ≤ I) (hV : 0 ≤ V) (hV' : 0 ≤ V') (hK : 0 ≤ Kc)
    (hsp : 0 ≤ sp) (hκ : 0 ≤ κ) :
    2 * sp * ((I + 2) ^ 2 * (V * Kc) ^ 2 * (2 * κ * (1 + 2 * V' ^ 2))) +
      ((I + 2) * V) ^ 2 * Kc * (sp * κ * (4 + 8 * V')) ≤
    100 * ((I + 3) * (V + V' + 1) * (Kc + 1)) ^ 4 * sp * κ := by
  set A := I + 3; set S := V + V' + 1; set K := Kc + 1
  have hA1 : 1 ≤ A := by simp only [A]; linarith
  have hS1 : 1 ≤ S := by simp only [S]; linarith
  have hK1 : 1 ≤ K := by simp only [K]; linarith
  have hI2 : I + 2 ≤ A := by simp only [A]; linarith
  have hVS : V ≤ S := by simp only [S]; linarith
  have hV'S : V' ≤ S := by simp only [S]; linarith
  have hKK : Kc ≤ K := by simp only [K]; linarith
  have hspk : 0 ≤ sp * κ := mul_nonneg hsp hκ
  have b1 : (I + 2) ^ 2 * (V * Kc) ^ 2 * (1 + 2 * V' ^ 2) ≤ A ^ 2 * (S * K) ^ 2 * (1 + 2 * S ^ 2) := by
    gcongr
  have b2 : ((I + 2) * V) ^ 2 * Kc * (4 + 8 * V') ≤ (A * S) ^ 2 * K * (4 + 8 * S) := by gcongr
  have c1 : A ^ 2 * (S * K) ^ 2 * (1 + 2 * S ^ 2) ≤ 3 * (A * S * K) ^ 4 := by
    have : 1 + 2 * S ^ 2 ≤ 3 * S ^ 2 := by nlinarith
    have hA2 : A ^ 2 ≤ A ^ 4 := pow_le_pow_right₀ hA1 (by norm_num)
    have hK2 : K ^ 2 ≤ K ^ 4 := pow_le_pow_right₀ hK1 (by norm_num)
    calc A ^ 2 * (S * K) ^ 2 * (1 + 2 * S ^ 2) ≤ A ^ 2 * (S * K) ^ 2 * (3 * S ^ 2) := by gcongr
      _ = 3 * (A ^ 2 * S ^ 4 * K ^ 2) := by ring
      _ ≤ 3 * (A ^ 4 * S ^ 4 * K ^ 4) := by gcongr
      _ = _ := by ring
  have c2 : (A * S) ^ 2 * K * (4 + 8 * S) ≤ 12 * (A * S * K) ^ 4 := by
    have : 4 + 8 * S ≤ 12 * S := by linarith
    have hA2 : A ^ 2 ≤ A ^ 4 := pow_le_pow_right₀ hA1 (by norm_num)
    have hK2 : K ≤ K ^ 4 := by
      calc K = K ^ 1 := (pow_one K).symm
        _ ≤ K ^ 4 := pow_le_pow_right₀ hK1 (by norm_num)
    have hS3 : S ^ 3 ≤ S ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
    calc (A * S) ^ 2 * K * (4 + 8 * S) ≤ (A * S) ^ 2 * K * (12 * S) := by gcongr
      _ = 12 * (A ^ 2 * S ^ 3 * K) := by ring
      _ ≤ 12 * (A ^ 4 * S ^ 4 * K ^ 4) := by gcongr
      _ = _ := by ring
  have e1 : 2 * sp * ((I + 2) ^ 2 * (V * Kc) ^ 2 * (2 * κ * (1 + 2 * V' ^ 2))) =
      4 * (sp * κ) * ((I + 2) ^ 2 * (V * Kc) ^ 2 * (1 + 2 * V' ^ 2)) := by ring
  have e2 : ((I + 2) * V) ^ 2 * Kc * (sp * κ * (4 + 8 * V')) =
      (sp * κ) * (((I + 2) * V) ^ 2 * Kc * (4 + 8 * V')) := by ring
  have e3 : 100 * (A * S * K) ^ 4 * sp * κ = (sp * κ) * (100 * (A * S * K) ^ 4) := by ring
  rw [e1, e2, e3]
  have f1 := mul_le_mul_of_nonneg_left (b1.trans c1) (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hspk)
  have f2 := mul_le_mul_of_nonneg_left (b2.trans c2) hspk
  have hX : 0 ≤ (sp * κ) * (A * S * K) ^ 4 := mul_nonneg hspk (by positivity)
  linarith

/-- `Φ` is `LipDc / 3^n`-Lipschitz -/
lemma lip_Phi (H : C.Hyp) (i n : ℕ) : LipB (C.Phi i n) (LipDc C.hRL C.p C.sp i / 3 ^ n) := by
  have hsp : (0:ℝ) ≤ spMax C.hRL C.p C.sp i := Nat.cast_nonneg _
  have h1 := LipB.cmul (2 * (spMax C.hRL C.p C.sp i : ℝ)) (C.lip_A2 H i n)
  have h2 := C.lip_Ast H i n
  refine (h1.add h2).mono ?_
  rw [abs_of_nonneg (mul_nonneg (by norm_num) hsp)]
  have hLD : LipDc C.hRL C.p C.sp i / 3 ^ n = 100 * (((C.I i : ℝ) + 3) *
      (((C.cs i).V : ℝ) + ((C.cs (i+1)).V : ℝ) + 1) * ((C.p.Kc i : ℝ) + 1)) ^ 4 *
      spMax C.hRL C.p C.sp i * C.kap i n := by
    unfold LipDc kap Hm; simp only [ACtx.I, ACtx.cs]; push_cast; ring
  have e2 : (((C.I i + 2) * (C.cs i).V : ℕ) : ℝ) = ((C.I i : ℝ) + 2) * (C.cs i).V := by push_cast; ring
  rw [hLD, e2]
  exact lip_arith (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hsp (C.kap_nonneg i n)

end ACtx
end Asg
end Basis
