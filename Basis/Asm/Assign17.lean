import Basis.Asm.Assign16

/-! # Stage D, part 17: Lemma 6.2, star part; `∫_{D_n} Φ ≤ DC ξ_{i+1} 3^n` -/

namespace Basis
open Classical MeasureTheory

namespace Asg
namespace ACtx
variable (C : ACtx)

/-- the cdf errors of the sub-steps (RL2 of layer `i+1`) -/
noncomputable def eps (H : C.Hyp) (i k : ℕ) : ℕ → ℕ → ℝ :=
  if h : C.inB i k then (C.Rc H h).choose else fun _ _ => 0

lemma eps_spec (H : C.Hyp) {i k : ℕ} (hk : C.inB i k) :
    (∑ a ∈ Finset.range (C.nO i k), ∑ σ ∈ Finset.range (C.p.Kc i), C.eps H i k a σ ≤
      C.p.ξ (i+1) * √3 ^ k) ∧ ∀ a < C.nO i k, ∀ σ < C.p.Kc i, ∀ c,
        |(C.sub i (k, a) σ).cdf c - ∑ x ∈ C.chs i (k, a) σ, (C.st (i+1) x).cdf c| ≤
          C.eps H i k a σ := by
  simp only [eps, dif_pos hk]; exact (C.Rc H hk).choose_spec

lemma eps_nonneg (H : C.Hyp) {i k a σ : ℕ} (ha : a < C.nO i k) (hσ : σ < C.p.Kc i) :
    0 ≤ C.eps H i k a σ := by
  by_cases hk : C.inB i k
  · exact le_trans (abs_nonneg _) ((C.eps_spec H hk).2 a ha σ hσ 0)
  · simp only [eps, dif_neg hk]; exact le_rfl

lemma sub_le (H : C.Hyp) {i : ℕ} {U : ℕ × ℕ} (hU : C.vld i U) (σ : ℕ) :
    (C.sub i U σ).lo ≤ (C.sub i U σ).hi := by
  rw [C.sub_eq H]; have := C.gw_pos H hU; simp only; linarith

/-- injection of children of a piece into the star group -/
lemma chs_grp3 (H : C.Hyp) {i n : ℕ} {U W : ℕ × ℕ} (hp : C.pe i n U W) (hBU : C.inB i U.1)
    {r : ℕ} (hr : r < C.R1 i n U W) (g : ℕ × ℕ → ℝ) (hg : ∀ x, C.vld (i+1) x → 0 ≤ g x) :
    ∑ j ∈ Finset.range (C.L1 i n U W), ∑ x ∈ C.chs i U (r * C.L1 i n U W + j), g x ≤
      ∑ x ∈ C.grp3 i n U W r, g x := by
  obtain ⟨a1, a2, a3, a4⟩ := C.el_ann H hp.2.1
  have hL := C.L1_pos H hp.2.1
  have hdisj : Set.Pairwise ((Finset.range (C.L1 i n U W)) : Set ℕ)
      (Function.onFun Disjoint (fun j => C.chs i U (r * C.L1 i n U W + j))) := by
    intro j hj j' hj' hne
    simp only [Finset.coe_range, Set.mem_Iio] at hj hj'
    exact C.chs_disj H (C.run_lt H hp.2.1 hr hj) (C.run_lt H hp.2.1 hr hj')
      (by intro h; apply hne; simp only [Prod.mk.injEq] at h; omega)
  rw [← Finset.sum_biUnion hdisj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_range] at hx
    obtain ⟨j, hj, hx⟩ := hx
    obtain ⟨vx, ex, px, sx⟩ := C.chs_child H (C.run_lt H hp.2.1 hr hj) hx
    simp only [grp3, Finset.mem_filter]
    have hI := C.I_succ i
    refine ⟨C.mem_win H vx (by omega) (by omega), ⟨vx, by rw [ex]; exact hBU, px⟩, ?_⟩
    simp only [run, sx]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hj, Nat.zero_add]
  · intro x hx _
    exact hg x (Finset.mem_filter.1 hx).2.1.1

/-- pointwise bound of the star deficit (RL2) -/
lemma star_pt (H : C.Hyp) {i n : ℕ} {U W : ℕ × ℕ} (he : (U, W) ∈ C.Eref i n) {r : ℕ}
    (hr : r < C.R1 i n U W) (s : ℝ) :
    max 0 (C.Tf i n U W r s - C.mb i n U W * C.Fst i n U W r s) ≤
      4 * spMax C.hRL C.p C.sp i * C.d i W *
        ∑ j ∈ Finset.range (C.L1 i n U W), C.eps H i U.1 U.2 (r * C.L1 i n U W + j) := by
  simp only [Eref, Finset.mem_filter] at he
  obtain ⟨-, hp, hBU, hBW⟩ := he
  obtain ⟨hU, hW⟩ := C.ad_vld hp.2.1.1
  have hm : (0:ℝ) < C.mb i n U W := by exact_mod_cast C.mb_pos H hp.2.1
  have hmle : (C.mb i n U W : ℝ) ≤ spMax C.hRL C.p C.sp i := by
    exact_mod_cast C.prm_le H (C.bobj_OK H hp.2.1)
  have hI : (100:ℝ) ≤ C.I i := by exact_mod_cast C.I_ge H i
  have hq : (1 + 4 / (C.I i : ℝ)) ^ 2 ≤ 2 := by
    have : 4 / (C.I i : ℝ) ≤ 1 / 25 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith [show 0 ≤ 4 / (C.I i : ℝ) by positivity]
  have hq0 : 0 ≤ (1 + 4 / (C.I i : ℝ)) ^ 2 := by positivity
  have hdW := C.d_pos H hW
  set L := C.L1 i n U W
  set B := s - (C.st i W).lo
  set A := s - (C.st i W).hi
  have hwl := (C.st_good H hW).2.1.le
  have hsσ : ∀ j < L, r * L + j < C.p.Kc i := fun j hj => C.run_lt H hp.2.1 hr hj
  -- Tf as cdf differences
  have hTf : C.Tf i n U W r s = C.mb i n U W * (1 + 4 / (C.I i : ℝ)) ^ 2 * C.d i W *
      ∑ j ∈ Finset.range L, ((C.sub i U (r * L + j)).cdf B - (C.sub i U (r * L + j)).cdf A) := by
    unfold Tf; rw [C.Jst_split H hp.2.1]
    congr 1; refine Finset.sum_congr rfl (fun j _ => ?_)
    exact conv_unit_cdf _ _ _ s hwl (C.sub_le H hU _)
  -- Fst lower bound
  have hFst : (1 + 4 / (C.I i : ℝ)) ^ 2 * C.d i W * ∑ j ∈ Finset.range L,
      ∑ x ∈ C.chs i U (r * L + j), ((C.st (i+1) x).cdf B - (C.st (i+1) x).cdf A) ≤
      C.Fst i n U W r s := by
    rw [Finset.mul_sum]
    unfold Fst
    refine le_trans (Finset.sum_le_sum (fun j hj => ?_)) (C.chs_grp3 H hp hBU hr
      (fun x => C.tt (i+1) x * C.tt i W * ovl (C.st (i+1) x) (C.st i W) s)
      (fun x hx => mul_nonneg (mul_nonneg (C.tt_pos H hx).le (C.tt_pos H hW).le)
        (ovl_nonneg _ _ _)))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun x hx => ?_)
    have vx := (C.chs_child H (hsσ j (Finset.mem_range.1 hj)) hx).1
    have e1 : (C.st (i+1) x).cdf B - (C.st (i+1) x).cdf A = C.d (i+1) x *
        ovl (C.st (i+1) x) (C.st i W) s := by
      rw [← conv_unit_cdf _ _ _ s hwl (C.st_good H vx).2.1.le, conv_eq_ovl]
      simp only [ovl, d]; ring
    rw [e1]
    have t1 := C.tt_ge' H vx; have t2 := C.tt_ge H hW
    have hov := ovl_nonneg (C.st (i+1) x) (C.st i W) s
    have dx := C.d_pos H vx
    have : (0:ℝ) ≤ 4 / (C.I i : ℝ) := by positivity
    calc (1 + 4 / (C.I i : ℝ)) ^ 2 * C.d i W * (C.d (i+1) x * ovl (C.st (i+1) x) (C.st i W) s)
        = ((1 + 4 / (C.I i : ℝ)) * C.d (i+1) x) * ((1 + 4 / (C.I i : ℝ)) * C.d i W) *
          ovl (C.st (i+1) x) (C.st i W) s := by ring
      _ ≤ C.tt (i+1) x * C.tt i W * ovl (C.st (i+1) x) (C.st i W) s := by
          apply mul_le_mul_of_nonneg_right _ hov
          exact mul_le_mul t1 t2 (by positivity) (C.tt_pos H vx).le
  -- the cdf comparison
  have hcmp : ∑ j ∈ Finset.range L, ((C.sub i U (r * L + j)).cdf B - (C.sub i U (r * L + j)).cdf A) -
      ∑ j ∈ Finset.range L, ∑ x ∈ C.chs i U (r * L + j), ((C.st (i+1) x).cdf B - (C.st (i+1) x).cdf A)
      ≤ 2 * ∑ j ∈ Finset.range L, C.eps H i U.1 U.2 (r * L + j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hσ := hsσ j (Finset.mem_range.1 hj)
    obtain ⟨-, hb⟩ := C.eps_spec H hBU
    have h1 := hb U.2 hU (r * L + j) hσ B
    have h2 := hb U.2 hU (r * L + j) hσ A
    simp only [Prod.mk.eta] at h1 h2
    rw [abs_le] at h1 h2
    rw [Finset.sum_sub_distrib]
    linarith [h1.1, h1.2, h2.1, h2.2]
  have hE0 : 0 ≤ ∑ j ∈ Finset.range L, C.eps H i U.1 U.2 (r * L + j) :=
    Finset.sum_nonneg (fun j hj => C.eps_nonneg H hU (hsσ j (Finset.mem_range.1 hj)))
  have hrhs : 0 ≤ 4 * spMax C.hRL C.p C.sp i * C.d i W *
      ∑ j ∈ Finset.range L, C.eps H i U.1 U.2 (r * L + j) := by positivity
  refine max_le hrhs ?_
  rw [hTf]
  have h5 := mul_le_mul_of_nonneg_left hFst hm.le
  have h6 : C.mb i n U W * (1 + 4 / (C.I i : ℝ)) ^ 2 * C.d i W * (2 *
      ∑ j ∈ Finset.range L, C.eps H i U.1 U.2 (r * L + j)) ≤
      4 * spMax C.hRL C.p C.sp i * C.d i W * ∑ j ∈ Finset.range L,
        C.eps H i U.1 U.2 (r * L + j) := by
    have : C.mb i n U W * (1 + 4 / (C.I i : ℝ)) ^ 2 ≤ spMax C.hRL C.p C.sp i * 2 :=
      mul_le_mul hmle hq hq0 (by positivity)
    nlinarith
  have h7 := mul_le_mul_of_nonneg_left hcmp (show (0:ℝ) ≤ C.mb i n U W *
    (1 + 4 / (C.I i : ℝ)) ^ 2 * C.d i W by positivity)
  nlinarith

end ACtx
end Asg
end Basis
