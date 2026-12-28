import Basis.Asm.Assign20

/-! # Stage D: `theorem assign : AssignProp` -/

namespace Basis
open Classical MeasureTheory

namespace Asg
namespace ACtx
variable (C : ACtx)

/-- **Exceptional blocks** (S2 + Lemma 3.8/Corollary 3.9 + Lemma 6.2). -/
lemma blocks (H : C.Hyp) (e : ℕ → ℝ)
    (he : ∀ i n, Basis.Prim C.p C.b i n → ∫ s in Set.Ico ((3:ℝ) ^ n) ((3:ℝ) ^ (n+1)),
      |Gd C.hRL C.p C.b i n s - 1| ≤ e i * 3 ^ n) (i n : ℕ) (hP : C.Prim i n) :
    ∃ bad : Finset ℕ, (bad.card : ℝ) ≤ Cnt C.hRL C.p C.sp e i ∧
      ∀ s : ℝ, (3:ℝ) ^ n ≤ s → s < 3 ^ (n+1) →
        (∀ j ∈ bad, ¬ ((j : ℝ) * (3 ^ n / Λ C.hRL C.p C.sp i) ≤ s ∧
          s < (j + 1) * (3 ^ n / Λ C.hRL C.p C.sp i))) →
        1 - 1 / (C.I i : ℝ) ≤ Gd C.hRL C.p C.b i n s ∧ C.GoodJ i n s := by
  set Λn := Λ C.hRL C.p C.sp i with hΛn
  have hΛ : 0 < Λn := by simp only [hΛn, Λ]; omega
  have hΛ' : (0:ℝ) < Λn := by exact_mod_cast hΛ
  set lam : ℝ := (3:ℝ) ^ n / Λn with hlam
  have hpn : (0:ℝ) < 3 ^ n := by positivity
  have hl : 0 < lam := by positivity
  have hI : (0:ℝ) < C.I i := by exact_mod_cast (show 0 < C.I i by have := C.I_ge H i; omega)
  have hsp : (0:ℝ) ≤ spMax C.hRL C.p C.sp i := Nat.cast_nonneg _
  -- nonnegativity of the Lipschitz constants
  have hLG : 0 ≤ LipGc C.hRL C.p i := by
    unfold LipGc
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (pow_nonneg (by norm_num) _)
  have hLD : 0 ≤ LipDc C.hRL C.p C.sp i := by
    unfold LipDc
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (pow_nonneg (Nat.cast_nonneg _) _)) hsp) (sq_nonneg _)) (pow_nonneg (by norm_num) _)
  have hΛge : 4 * (C.I i : ℝ) * (LipGc C.hRL C.p i + LipDc C.hRL C.p C.sp i) ≤ Λn := by
    simp only [hΛn, Λ]; push_cast
    have := Nat.le_ceil (4 * (C.p.I i : ℝ) * (LipGc C.hRL C.p i + LipDc C.hRL C.p C.sp i))
    simp only [ACtx.I] at this ⊢; linarith
  set badG := (Finset.Ico Λn (3 * Λn)).filter (fun j : ℕ => ∃ s, (j : ℝ) * lam ≤ s ∧
    s < (j + 1) * lam ∧ 1 / (C.I i : ℝ) < |Gd C.hRL C.p C.b i n s - 1|)
  set badD := (Finset.Ico Λn (3 * Λn)).filter (fun j : ℕ => ∃ s, (j : ℝ) * lam ≤ s ∧
    s < (j + 1) * lam ∧ 1 / (2 * (C.I i : ℝ)) < C.Phi i n s)
  refine ⟨badG ∪ badD, ?_, ?_⟩
  · -- counting
    have hG := count_blocks (f := fun s => |Gd C.hRL C.p C.b i n s - 1|)
      ((C.Gd_cont i n).sub continuous_const).abs (fun s => abs_nonneg _) hΛ
      (L := LipGc C.hRL C.p i / 3 ^ n) (θ := 1 / (C.I i : ℝ)) (A := e i * 3 ^ n)
      (fun s t => by
        refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
        have := C.Gd_lip H (i := i) (n := n) s t
        calc |Gd C.hRL C.p C.b i n s - 1 - (Gd C.hRL C.p C.b i n t - 1)| =
            |Gd C.hRL C.p C.b i n s - Gd C.hRL C.p C.b i n t| := by ring_nf
          _ ≤ _ := this) (by positivity)
      (by
        have e0 : LipGc C.hRL C.p i / 3 ^ n * (3 ^ n / Λn) = LipGc C.hRL C.p i / Λn := by
          field_simp
        rw [e0, div_le_iff₀ hΛ']
        have h4 : 2 * (C.I i : ℝ) * LipGc C.hRL C.p i ≤ Λn := by nlinarith
        have e1 : 1 / (C.I i : ℝ) / 2 * Λn = Λn / (2 * C.I i) := by ring
        rw [e1, le_div_iff₀ (by positivity)]; linarith)
      (he i n hP)
    have hD := count_blocks (f := C.Phi i n) (C.Phi_cont i n) (C.Phi_nonneg H i n) hΛ
      (L := LipDc C.hRL C.p C.sp i / 3 ^ n) (θ := 1 / (2 * (C.I i : ℝ)))
      (A := DC C.hRL C.p C.sp i * C.p.ξ (i+1) * 3 ^ n) (C.lip_Phi H i n) (by positivity)
      (by
        have e0 : LipDc C.hRL C.p C.sp i / 3 ^ n * (3 ^ n / Λn) = LipDc C.hRL C.p C.sp i / Λn := by
          field_simp
        rw [e0, div_le_iff₀ hΛ']
        have h4 : 4 * (C.I i : ℝ) * LipDc C.hRL C.p C.sp i ≤ Λn := by nlinarith
        have e1 : 1 / (2 * (C.I i : ℝ)) / 2 * Λn = Λn / (4 * C.I i) := by ring
        rw [e1, le_div_iff₀ (by positivity)]; linarith)
      (C.integral_Phi H)
    have hcG : (badG.card : ℝ) ≤ 2 * C.I i * e i * Λn := by
      have e1 : (badG.card : ℝ) * (1 / (C.I i : ℝ) / 2) * lam =
          (badG.card : ℝ) * 3 ^ n / (2 * (C.I i : ℝ) * Λn) := by
        simp only [hlam]; field_simp
      rw [e1, div_le_iff₀ (mul_pos (mul_pos two_pos hI) hΛ')] at hG
      have : (badG.card : ℝ) * 3 ^ n ≤ (2 * C.I i * e i * Λn) * 3 ^ n := by nlinarith
      exact le_of_mul_le_mul_right this hpn
    have hcD : (badD.card : ℝ) ≤ 4 * C.I i * Λn * DC C.hRL C.p C.sp i * C.p.ξ (i+1) := by
      have e1 : (badD.card : ℝ) * (1 / (2 * (C.I i : ℝ)) / 2) * lam =
          (badD.card : ℝ) * 3 ^ n / (4 * (C.I i : ℝ) * Λn) := by
        simp only [hlam]; field_simp; ring
      rw [e1, div_le_iff₀ (mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) hI) hΛ')] at hD
      have : (badD.card : ℝ) * 3 ^ n ≤ (4 * C.I i * Λn * DC C.hRL C.p C.sp i * C.p.ξ (i+1)) *
          3 ^ n := by nlinarith
      exact le_of_mul_le_mul_right this hpn
    calc ((badG ∪ badD).card : ℝ) ≤ badG.card + badD.card := by
          exact_mod_cast Finset.card_union_le _ _
      _ ≤ 2 * C.I i * e i * Λn + 4 * C.I i * Λn * DC C.hRL C.p C.sp i * C.p.ξ (i+1) :=
          add_le_add hcG hcD
      _ = Cnt C.hRL C.p C.sp e i := by unfold Cnt; simp only [hΛn, ACtx.I]
  · -- pointwise
    intro s hs1 hs2 hout
    set j := ⌊s / lam⌋₊
    have hsl : (Λn : ℝ) ≤ s / lam := by
      rw [le_div_iff₀ hl]; simp only [hlam]; field_simp; linarith
    have hsu : s / lam < 3 * Λn := by
      rw [div_lt_iff₀ hl]; simp only [hlam]; field_simp; rw [pow_succ] at hs2; linarith
    have hs0 : 0 ≤ s / lam := div_nonneg (le_trans hpn.le hs1) hl.le
    have hj1 : Λn ≤ j := Nat.le_floor hsl
    have hj2 : j < 3 * Λn := by
      have := Nat.floor_lt hs0 |>.2 (by exact_mod_cast hsu)
      exact_mod_cast this
    have hb1 : (j : ℝ) * lam ≤ s := by
      have := Nat.floor_le hs0
      rw [le_div_iff₀ hl] at this; exact this
    have hb2 : s < (j + 1) * lam := by
      have := Nat.lt_floor_add_one (s / lam)
      rw [div_lt_iff₀ hl] at this; exact this
    have hjm : j ∈ Finset.Ico Λn (3 * Λn) := Finset.mem_Ico.2 ⟨hj1, hj2⟩
    have hnot : j ∉ badG ∪ badD := fun hj => hout j hj ⟨hb1, hb2⟩
    rw [Finset.mem_union, not_or] at hnot
    obtain ⟨hnG, hnD⟩ := hnot
    constructor
    · by_contra hc
      apply hnG
      refine Finset.mem_filter.2 ⟨hjm, s, hb1, hb2, ?_⟩
      push Not at hc
      rw [lt_abs]; right; linarith
    · by_contra hc
      apply hnD
      exact Finset.mem_filter.2 ⟨hjm, s, hb1, hb2, C.phi_big H hc⟩


end ACtx
end Asg

open Asg in
theorem assign : AssignProp := by
  intro hRL p b sp γ tD e hD hR htD he
  let C : ACtx := ⟨hRL, p, b, sp, γ, tD⟩
  have H : C.Hyp := ⟨hD, hR, htD⟩
  refine ⟨C.S, C.bounds H, C.desc H, C.nch_le H, fun i n hP => ?_⟩
  obtain ⟨bad, hc, hb⟩ := C.blocks H e he i n hP
  refine ⟨bad, hc, fun s hs1 hs2 hout => ?_⟩
  obtain ⟨hG, hJ⟩ := hb s hs1 hs2 hout
  exact C.demand_pt H hP s hs1 hs2 hG hJ

end Basis
