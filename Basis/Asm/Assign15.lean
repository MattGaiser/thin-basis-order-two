import Basis.Asm.Assign14

/-! # Stage D, part 15: the deficit `Φ` of Lemma 6.2 and `T'_n ⊆ {Φ > 1/(2I)}` -/

namespace Basis
open Classical MeasureTheory

namespace Asg

lemma ovl_eq_conv (a b : Step) (s : ℝ) :
    ovl a b s = (⟨a.lo, a.hi, 1⟩ : Step).conv ⟨b.lo, b.hi, 1⟩ s := by
  unfold ovl Step.conv; simp

lemma conv_eq_ovl (a b : Step) (s : ℝ) : a.conv b s = a.ht * b.ht * ovl a b s := rfl

namespace ACtx
variable (C : ACtx)

/-- annuli of the window `[n - I - 1, n]` -/
noncomputable def Wk (i n : ℕ) : Finset ℕ := Finset.Icc (n - (C.I i + 1)) n

/-- the two-child part of the deficit: RL3/RL4 errors of layer `i+1` on `B i` (pointwise) -/
noncomputable def A2 (i n : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ C.Wk i n, ∑ l ∈ C.Wk i n, if C.inB i k ∧ C.inB i l then
    ∑ a ∈ Finset.range (C.nO i k), ∑ σ ∈ Finset.range (C.p.Kc i),
      ∑ b ∈ Finset.range (C.nO i l), ∑ τ ∈ Finset.range (C.p.Kc i),
        (|(C.sub i (k, a) σ).conv (C.sub i (l, b) τ) s -
          ∑ x ∈ C.chs i (k, a) σ, ∑ y ∈ C.chs i (l, b) τ, (C.st (i+1) x).conv (C.st (i+1) y) s| +
        ∑ x ∈ C.chs i (k, a) σ, ∑ y ∈ C.chs i (l, b) τ,
          (if C.ad (i+1) x y then 0 else (C.st (i+1) x).conv (C.st (i+1) y) s))
  else 0

/-- star edges -/
noncomputable def Eref (i n : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (C.win i n ×ˢ C.win i n).filter (fun e => C.pe i n e.1 e.2 ∧ C.inB i e.1.1 ∧ ¬ C.inB i e.2.1)

/-- the first piece `r` of `(U,W)` as a step of height `d_U` -/
noncomputable def Jst (i n : ℕ) (U W : ℕ × ℕ) (r : ℕ) : Step :=
  ⟨(C.st i U).lo + r * C.h1 i n U W, (C.st i U).lo + (r + 1) * C.h1 i n U W, C.d i U⟩
/-- unit-height copy of a vertex interval -/
noncomputable def W1 (c : ℕ) (W : ℕ × ℕ) : Step := ⟨(C.st c W).lo, (C.st c W).hi, 1⟩

/-- `m d'_U d'_W |J ∩ (s - I_W)|` -/
noncomputable def Tf (i n : ℕ) (U W : ℕ × ℕ) (r : ℕ) (s : ℝ) : ℝ :=
  C.mb i n U W * (1 + 4 / (C.I i : ℝ)) ^ 2 * C.d i W * (C.Jst i n U W r).conv (C.W1 i W) s

/-- the star part of the deficit -/
noncomputable def Ast (i n : ℕ) (s : ℝ) : ℝ :=
  ∑ e ∈ C.Eref i n, ∑ r ∈ Finset.range (C.R1 i n e.1 e.2),
    max 0 (C.Tf i n e.1 e.2 r s - C.mb i n e.1 e.2 * C.Fst i n e.1 e.2 r s)

/-- the deficit `Φ` -/
noncomputable def Phi (i n : ℕ) (s : ℝ) : ℝ := 2 * spMax C.hRL C.p C.sp i * C.A2 i n s + C.Ast i n s

/-! ## pieces as unions of sub-steps (S1) -/

lemma L1_pos (H : C.Hyp) {i n : ℕ} {U W : ℕ × ℕ} (h : C.el i n U W) : 0 < C.L1 i n U W :=
  Nat.ceil_pos.2 (div_pos (C.hh_pos H h) (C.gw_pos H (C.ad_vld h.1).1))

lemma R1L_le (H : C.Hyp) {i n : ℕ} {U W : ℕ × ℕ} (h : C.el i n U W) :
    C.R1 i n U W * C.L1 i n U W ≤ C.p.Kc i := by
  have hg := C.gw_pos H (C.ad_vld h.1).1
  have hL := C.L1_pos H h
  have hm := C.gw_mul H i U
  have e : ((C.st i U).hi - (C.st i U).lo) / C.h1 i n U W = (C.p.Kc i : ℝ) / C.L1 i n U W := by
    unfold h1; rw [← hm]; field_simp
  have : C.R1 i n U W ≤ C.p.Kc i / C.L1 i n U W := by
    unfold R1; rw [e, ← Nat.floor_div_eq_div (K := ℝ)]
  calc C.R1 i n U W * C.L1 i n U W ≤ (C.p.Kc i / C.L1 i n U W) * C.L1 i n U W :=
        Nat.mul_le_mul_right _ this
    _ ≤ C.p.Kc i := Nat.div_mul_le_self _ _

lemma sub_eq (H : C.Hyp) (i : ℕ) (U : ℕ × ℕ) (σ : ℕ) :
    C.sub i U σ = ⟨(C.st i U).lo + σ * C.gw i U, (C.st i U).lo + σ * C.gw i U + C.gw i U,
      C.d i U⟩ := by
  simp only [sub, Step.piece, gw, d]; congr 1 <;> ring

lemma Jst_split (H : C.Hyp) {i n : ℕ} {U W : ℕ × ℕ} (h : C.el i n U W) (r : ℕ) (b : Step)
    (s : ℝ) : (C.Jst i n U W r).conv b s =
      ∑ j ∈ Finset.range (C.L1 i n U W), (C.sub i U (r * C.L1 i n U W + j)).conv b s := by
  have hg := C.gw_pos H (C.ad_vld h.1).1
  have := Step.conv_cells ((C.st i U).lo + (r * C.L1 i n U W : ℕ) * C.gw i U) (C.gw i U) (C.d i U)
    hg.le b s (C.L1 i n U W)
  have e1 : C.Jst i n U W r = ⟨(C.st i U).lo + (r * C.L1 i n U W : ℕ) * C.gw i U,
      (C.st i U).lo + (r * C.L1 i n U W : ℕ) * C.gw i U + (C.L1 i n U W : ℕ) * C.gw i U, C.d i U⟩ := by
    simp only [Jst, h1]; push_cast; congr 1 <;> ring
  rw [e1, ← this]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [C.sub_eq H]; push_cast; congr 2 <;> ring

lemma W_split (H : C.Hyp) {i : ℕ} {W : ℕ × ℕ} (hW : C.vld i W) (a : Step) (s : ℝ) :
    a.conv (C.st i W) s = ∑ τ ∈ Finset.range (C.p.Kc i), a.conv (C.sub i W τ) s := by
  have hg := C.gw_pos H hW
  have := Step.conv_cells (C.st i W).lo (C.gw i W) (C.d i W) hg.le a s (C.p.Kc i)
  have e : C.st i W = ⟨(C.st i W).lo, (C.st i W).lo + (C.p.Kc i : ℕ) * C.gw i W, C.d i W⟩ := by
    have hm := C.gw_mul H i W
    rw [hm]; simp [d]
  rw [Step.conv_comm, e, ← this]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [Step.conv_comm, C.sub_eq H]

/-- on `K(J, I_W)` the first piece overlaps fully -/
lemma Jst_full (H : C.Hyp) {i n : ℕ} {U W : ℕ × ℕ} (h : C.el i n U W) {r : ℕ} {s : ℝ}
    (hK1 : Kl (C.st i U).lo (C.h1 i n U W) r (C.st i W) ≤ s)
    (hK2 : s ≤ Kr (C.st i U).lo (C.h1 i n U W) r (C.st i W)) (b : Step) (hb1 : b.lo = (C.st i W).lo)
    (hb2 : b.hi = (C.st i W).hi) :
    (C.Jst i n U W r).conv b s = C.d i U * b.ht * C.h1 i n U W := by
  unfold Step.conv Jst Kl Kr at *
  simp only at *
  rw [hb1, hb2]
  have hh := C.h1_pos H h
  rw [min_eq_left (show (C.st i U).lo + (r + 1) * C.h1 i n U W ≤ s - (C.st i W).lo by linarith),
    max_eq_left (show s - (C.st i W).hi ≤ (C.st i U).lo + r * C.h1 i n U W by linarith)]
  rw [max_eq_right (by nlinarith)]
  ring

/-- `T ≥ 1 + 1/I` on `K` -/
lemma T_big (H : C.Hyp) {i n : ℕ} {U W : ℕ × ℕ} (h : C.el i n U W) :
    1 + 1 / (C.I i : ℝ) ≤ C.mb i n U W * (1 + 4 / (C.I i : ℝ)) ^ 2 * (C.d i U * C.d i W) *
      C.h1 i n U W := by
  obtain ⟨hu, hv⟩ := C.ad_vld h.1
  have du := C.d_pos H hu; have dv := C.d_pos H hv
  have hI : (0:ℝ) < C.I i := by exact_mod_cast (show 0 < C.I i by have := C.I_ge H i; omega)
  have hm : (0:ℝ) < C.mb i n U W := by exact_mod_cast C.mb_pos H h
  have hK : 0 < C.mb i n U W * (1 + 4 / (C.I i : ℝ)) ^ 2 * (C.d i U * C.d i W) := by positivity
  have e : C.mb i n U W * (1 + 4 / (C.I i : ℝ)) ^ 2 * (C.d i U * C.d i W) * C.hh i n U W =
      1 + 1 / (C.I i : ℝ) := by unfold hh; field_simp
  rw [← e]
  exact mul_le_mul_of_nonneg_left (C.h1_ge H h) hK.le


/-! ## `T'_n ⊆ {Φ > 1/(2I)}` -/

lemma chs_conv_nonneg (H : C.Hyp) {i : ℕ} {U W : ℕ × ℕ} {σ τ : ℕ} (hσ : σ < C.p.Kc i)
    (hτ : τ < C.p.Kc i) {x y : ℕ × ℕ} (hx : x ∈ C.chs i U σ) (hy : y ∈ C.chs i W τ) (s : ℝ) :
    0 ≤ (C.st (i+1) x).conv (C.st (i+1) y) s :=
  Step.conv_nonneg (C.d_pos H (C.chs_child H hσ hx).1).le (C.d_pos H (C.chs_child H hτ hy).1).le s

lemma A2_term_nonneg (H : C.Hyp) {i : ℕ} {U W : ℕ × ℕ} {σ τ : ℕ} (hσ : σ < C.p.Kc i)
    (hτ : τ < C.p.Kc i) (s : ℝ) :
    0 ≤ |(C.sub i U σ).conv (C.sub i W τ) s -
          ∑ x ∈ C.chs i U σ, ∑ y ∈ C.chs i W τ, (C.st (i+1) x).conv (C.st (i+1) y) s| +
        ∑ x ∈ C.chs i U σ, ∑ y ∈ C.chs i W τ,
          (if C.ad (i+1) x y then 0 else (C.st (i+1) x).conv (C.st (i+1) y) s) := by
  refine add_nonneg (abs_nonneg _) (Finset.sum_nonneg (fun x hx => Finset.sum_nonneg
    (fun y hy => ?_)))
  split_ifs
  · exact le_rfl
  · exact C.chs_conv_nonneg H hσ hτ hx hy s

lemma A2_nonneg (H : C.Hyp) (i n : ℕ) (s : ℝ) : 0 ≤ C.A2 i n s := by
  unfold A2
  refine Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun l _ => ?_))
  split_ifs
  · exact Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun σ hσ => Finset.sum_nonneg
      (fun b _ => Finset.sum_nonneg (fun τ hτ => C.A2_term_nonneg H (Finset.mem_range.1 hσ)
        (Finset.mem_range.1 hτ) s))))
  · exact le_rfl

lemma Ast_nonneg (i n : ℕ) (s : ℝ) : 0 ≤ C.Ast i n s :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => le_max_left _ _))

lemma run_lt (H : C.Hyp) {i n : ℕ} {U W : ℕ × ℕ} (h : C.el i n U W) {r j : ℕ}
    (hr : r < C.R1 i n U W) (hj : j < C.L1 i n U W) : r * C.L1 i n U W + j < C.p.Kc i := by
  have := C.R1L_le H h
  have : (r + 1) * C.L1 i n U W ≤ C.R1 i n U W * C.L1 i n U W := Nat.mul_le_mul_right _ hr
  nlinarith

lemma A2_ge (H : C.Hyp) {i n : ℕ} {U W : ℕ × ℕ} (hp : C.pe i n U W) (hBU : C.inB i U.1)
    (hBW : C.inB i W.1) {r : ℕ} (hr : r < C.R1 i n U W) (s : ℝ) :
    ∑ j ∈ Finset.range (C.L1 i n U W), ∑ τ ∈ Finset.range (C.p.Kc i),
      (|(C.sub i U (r * C.L1 i n U W + j)).conv (C.sub i W τ) s -
          ∑ x ∈ C.chs i U (r * C.L1 i n U W + j), ∑ y ∈ C.chs i W τ,
            (C.st (i+1) x).conv (C.st (i+1) y) s| +
        ∑ x ∈ C.chs i U (r * C.L1 i n U W + j), ∑ y ∈ C.chs i W τ,
          (if C.ad (i+1) x y then 0 else (C.st (i+1) x).conv (C.st (i+1) y) s)) ≤ C.A2 i n s := by
  obtain ⟨hU, hW⟩ := C.ad_vld hp.2.1.1
  obtain ⟨a1, a2, a3, a4⟩ := C.el_ann H hp.2.1
  set F : ℕ → ℕ → ℕ → ℕ → ℝ := fun a σ b τ =>
    |(C.sub i (U.1, a) σ).conv (C.sub i (W.1, b) τ) s -
          ∑ x ∈ C.chs i (U.1, a) σ, ∑ y ∈ C.chs i (W.1, b) τ, (C.st (i+1) x).conv (C.st (i+1) y) s| +
        ∑ x ∈ C.chs i (U.1, a) σ, ∑ y ∈ C.chs i (W.1, b) τ,
          (if C.ad (i+1) x y then 0 else (C.st (i+1) x).conv (C.st (i+1) y) s)
  have hF : ∀ a σ b τ, σ < C.p.Kc i → τ < C.p.Kc i → 0 ≤ F a σ b τ :=
    fun a σ b τ h1 h2 => C.A2_term_nonneg H h1 h2 s
  have e0 : ∀ j τ, (|(C.sub i U (r * C.L1 i n U W + j)).conv (C.sub i W τ) s -
          ∑ x ∈ C.chs i U (r * C.L1 i n U W + j), ∑ y ∈ C.chs i W τ,
            (C.st (i+1) x).conv (C.st (i+1) y) s| +
        ∑ x ∈ C.chs i U (r * C.L1 i n U W + j), ∑ y ∈ C.chs i W τ,
          (if C.ad (i+1) x y then 0 else (C.st (i+1) x).conv (C.st (i+1) y) s)) =
      F U.2 (r * C.L1 i n U W + j) W.2 τ := fun j τ => by simp only [F, Prod.mk.eta]
  simp only [e0]
  have step1 : ∑ j ∈ Finset.range (C.L1 i n U W), ∑ τ ∈ Finset.range (C.p.Kc i),
      F U.2 (r * C.L1 i n U W + j) W.2 τ ≤
      ∑ σ ∈ Finset.range (C.p.Kc i), ∑ τ ∈ Finset.range (C.p.Kc i), F U.2 σ W.2 τ := by
    rw [← Finset.sum_image (s := Finset.range (C.L1 i n U W)) (g := fun j => r * C.L1 i n U W + j)
      (f := fun σ => ∑ τ ∈ Finset.range (C.p.Kc i), F U.2 σ W.2 τ)
      (fun x _ y _ h => by simpa using h)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro σ hσ
      simp only [Finset.mem_image, Finset.mem_range] at hσ ⊢
      obtain ⟨j, hj, rfl⟩ := hσ; exact C.run_lt H hp.2.1 hr hj
    · intro σ hσ _
      exact Finset.sum_nonneg (fun τ hτ => hF _ _ _ _ (Finset.mem_range.1 hσ)
        (Finset.mem_range.1 hτ))
  refine step1.trans ?_
  have step2 : ∑ σ ∈ Finset.range (C.p.Kc i), ∑ τ ∈ Finset.range (C.p.Kc i), F U.2 σ W.2 τ ≤
      ∑ a ∈ Finset.range (C.nO i U.1), ∑ σ ∈ Finset.range (C.p.Kc i),
        ∑ b ∈ Finset.range (C.nO i W.1), ∑ τ ∈ Finset.range (C.p.Kc i), F a σ b τ := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ σ ∈ Finset.range (C.p.Kc i),
        ∑ b ∈ Finset.range (C.nO i W.1), ∑ τ ∈ Finset.range (C.p.Kc i), F a σ b τ)
      (fun a _ => Finset.sum_nonneg (fun σ hσ => Finset.sum_nonneg (fun b _ =>
        Finset.sum_nonneg (fun τ hτ => hF _ _ _ _ (Finset.mem_range.1 hσ)
          (Finset.mem_range.1 hτ))))) (Finset.mem_range.2 hU))
    refine Finset.sum_le_sum (fun σ hσ => ?_)
    exact Finset.single_le_sum (f := fun b => ∑ τ ∈ Finset.range (C.p.Kc i), F U.2 σ b τ)
      (fun b _ => Finset.sum_nonneg (fun τ hτ => hF _ _ _ _ (Finset.mem_range.1 hσ)
        (Finset.mem_range.1 hτ))) (Finset.mem_range.2 hW)
  refine step2.trans ?_
  unfold A2
  have hk : U.1 ∈ C.Wk i n := Finset.mem_Icc.2 ⟨by omega, a1⟩
  have hl : W.1 ∈ C.Wk i n := Finset.mem_Icc.2 ⟨by omega, a2⟩
  have hnn : ∀ k l, 0 ≤ (if C.inB i k ∧ C.inB i l then
      ∑ a ∈ Finset.range (C.nO i k), ∑ σ ∈ Finset.range (C.p.Kc i),
        ∑ b ∈ Finset.range (C.nO i l), ∑ τ ∈ Finset.range (C.p.Kc i),
          (|(C.sub i (k, a) σ).conv (C.sub i (l, b) τ) s -
            ∑ x ∈ C.chs i (k, a) σ, ∑ y ∈ C.chs i (l, b) τ, (C.st (i+1) x).conv (C.st (i+1) y) s| +
          ∑ x ∈ C.chs i (k, a) σ, ∑ y ∈ C.chs i (l, b) τ,
            (if C.ad (i+1) x y then 0 else (C.st (i+1) x).conv (C.st (i+1) y) s))
      else 0) := by
    intro k l; split_ifs
    · exact Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun σ hσ => Finset.sum_nonneg
        (fun b _ => Finset.sum_nonneg (fun τ hτ => C.A2_term_nonneg H (Finset.mem_range.1 hσ)
          (Finset.mem_range.1 hτ) s))))
    · exact le_rfl
  refine le_trans ?_ (Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun l _ => hnn k l)) hk)
  refine le_trans ?_ (Finset.single_le_sum (fun l _ => hnn U.1 l) hl)
  rw [if_pos ⟨hBU, hBW⟩]

lemma Ftc_ge (H : C.Hyp) {i n : ℕ} {U W : ℕ × ℕ} (hp : C.pe i n U W) (hBU : C.inB i U.1)
    (hBW : C.inB i W.1) {r : ℕ} (hr : r < C.R1 i n U W) (s : ℝ) :
    (1 + 4 / (C.I i : ℝ)) ^ 2 * ∑ j ∈ Finset.range (C.L1 i n U W), ∑ τ ∈ Finset.range (C.p.Kc i),
      ∑ x ∈ C.chs i U (r * C.L1 i n U W + j), ∑ y ∈ C.chs i W τ,
        (if C.ad (i+1) x y then (C.st (i+1) x).conv (C.st (i+1) y) s else 0) ≤
      C.Ftc i n U W r s := by
  obtain ⟨hU, hW⟩ := C.ad_vld hp.2.1.1
  obtain ⟨a1, a2, a3, a4⟩ := C.el_ann H hp.2.1
  have hL := C.L1_pos H hp.2.1
  set L := C.L1 i n U W
  set P := (Finset.range L ×ˢ Finset.range (C.p.Kc i))
  set S' := P.biUnion (fun q => (C.chs i U (r * L + q.1) ×ˢ C.chs i W q.2).filter
    (fun e => C.ad (i+1) e.1 e.2))
  have hdisj : Set.Pairwise (P : Set (ℕ × ℕ)) (Function.onFun Disjoint (fun q =>
      (C.chs i U (r * L + q.1) ×ˢ C.chs i W q.2).filter (fun e => C.ad (i+1) e.1 e.2))) := by
    intro q hq q' hq' hne
    simp only [Function.onFun]
    apply Finset.disjoint_filter_filter
    rw [Finset.disjoint_product]
    simp only [P, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hq hq'
    by_cases h1 : q.1 = q'.1
    · right
      exact C.chs_disj H hq.2 hq'.2 (by intro h; apply hne; exact Prod.ext h1 (by simpa using h))
    · left
      exact C.chs_disj H (C.run_lt H hp.2.1 hr hq.1) (C.run_lt H hp.2.1 hr hq'.1)
        (by intro h; apply h1; simp only [Prod.mk.injEq] at h; omega)
  have hsum : ∀ g : (ℕ × ℕ) → (ℕ × ℕ) → ℝ, ∑ j ∈ Finset.range L, ∑ τ ∈ Finset.range (C.p.Kc i),
      ∑ x ∈ C.chs i U (r * L + j), ∑ y ∈ C.chs i W τ, (if C.ad (i+1) x y then g x y else 0) =
      ∑ e ∈ S', g e.1 e.2 := by
    intro g
    rw [Finset.sum_biUnion hdisj, Finset.sum_product]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun τ _ => ?_))
    rw [Finset.sum_filter, Finset.sum_product]
  rw [hsum, Finset.mul_sum]
  unfold Ftc
  have hsub : S' ⊆ C.grpT i n U W r := by
    intro e he
    simp only [S', Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, P,
      Finset.mem_range] at he
    obtain ⟨q, ⟨hq1, hq2⟩, ⟨hx, hy⟩, had⟩ := he
    obtain ⟨vx, ex, px, sx⟩ := C.chs_child H (C.run_lt H hp.2.1 hr hq1) hx
    obtain ⟨vy, ey, py, sy⟩ := C.chs_child H hq2 hy
    simp only [grpT, Finset.mem_filter, Finset.mem_product]
    have hI := C.I_succ i
    refine ⟨⟨C.mem_win H vx (by omega) (by omega), C.mem_win H vy (by omega) (by omega)⟩,
      ⟨vx, by rw [ex]; exact hBU, px⟩, ?_, ⟨vy, by rw [ey]; exact hBW, py⟩, had⟩
    simp only [run, sx]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hq1, Nat.zero_add]
  refine le_trans (Finset.sum_le_sum (fun e he => ?_)) (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun e he _ => ?_))
  · simp only [S', Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, P,
      Finset.mem_range] at he
    obtain ⟨q, ⟨hq1, hq2⟩, ⟨hx, hy⟩, -⟩ := he
    have vx := (C.chs_child H (C.run_lt H hp.2.1 hr hq1) hx).1
    have vy := (C.chs_child H hq2 hy).1
    rw [conv_eq_ovl]
    have t1 := C.tt_ge' H vx; have t2 := C.tt_ge' H vy
    have := ovl_nonneg (C.st (i+1) e.1) (C.st (i+1) e.2) s
    have d1 := C.d_pos H vx; have d2 := C.d_pos H vy
    have hI : (0:ℝ) ≤ 4 / (C.I i : ℝ) := by positivity
    calc (1 + 4 / (C.I i : ℝ)) ^ 2 * ((C.st (i+1) e.1).ht * (C.st (i+1) e.2).ht *
          ovl (C.st (i+1) e.1) (C.st (i+1) e.2) s)
        = ((1 + 4 / (C.I i : ℝ)) * C.d (i+1) e.1) * ((1 + 4 / (C.I i : ℝ)) * C.d (i+1) e.2) *
          ovl (C.st (i+1) e.1) (C.st (i+1) e.2) s := by simp only [d]; ring
      _ ≤ C.tt (i+1) e.1 * C.tt (i+1) e.2 * ovl (C.st (i+1) e.1) (C.st (i+1) e.2) s := by
          apply mul_le_mul_of_nonneg_right _ this
          exact mul_le_mul t1 t2 (by positivity) (C.tt_pos H vx).le
  · simp only [grpT, Finset.mem_filter] at he
    have vx := he.2.1.1; have vy := he.2.2.2.1.1
    exact mul_nonneg (mul_nonneg (C.tt_pos H vx).le (C.tt_pos H vy).le) (ovl_nonneg _ _ _)

/-- two-child case of `T'_n ⊆ {Φ > 1/(2I)}` -/
lemma claimA_tc (H : C.Hyp) {i n : ℕ} {U W : ℕ × ℕ} (hp : C.pe i n U W) (hBU : C.inB i U.1)
    (hBW : C.inB i W.1) {r : ℕ} (hr : r < C.R1 i n U W) {s : ℝ}
    (hK1 : Kl (C.st i U).lo (C.h1 i n U W) r (C.st i W) ≤ s)
    (hK2 : s ≤ Kr (C.st i U).lo (C.h1 i n U W) r (C.st i W)) :
    1 + 1 / (C.I i : ℝ) - C.mb i n U W * C.Ftc i n U W r s ≤
      2 * spMax C.hRL C.p C.sp i * C.A2 i n s := by
  obtain ⟨hU, hW⟩ := C.ad_vld hp.2.1.1
  have hT := C.T_big H hp.2.1
  have hfull := C.Jst_full H hp.2.1 hK1 hK2 (C.st i W) rfl rfl
  rw [C.Jst_split H hp.2.1] at hfull
  simp only [C.W_split H hW] at hfull
  have hFt := C.Ftc_ge H hp hBU hBW hr s
  have hA := C.A2_ge H hp hBU hBW hr s
  have hm : (0:ℝ) < C.mb i n U W := by exact_mod_cast C.mb_pos H hp.2.1
  have hmle : (C.mb i n U W : ℝ) ≤ spMax C.hRL C.p C.sp i := by
    exact_mod_cast C.prm_le H (C.bobj_OK H hp.2.1)
  have hI : (100:ℝ) ≤ C.I i := by exact_mod_cast C.I_ge H i
  have hq : (1 + 4 / (C.I i : ℝ)) ^ 2 ≤ 2 := by
    have : 4 / (C.I i : ℝ) ≤ 1 / 25 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith [show 0 ≤ 4 / (C.I i : ℝ) by positivity]
  have hq0 : 0 ≤ (1 + 4 / (C.I i : ℝ)) ^ 2 := by positivity
  set L := C.L1 i n U W
  -- the difference termwise
  have hdiff : ∑ j ∈ Finset.range L, ∑ τ ∈ Finset.range (C.p.Kc i),
      (C.sub i U (r * L + j)).conv (C.sub i W τ) s -
      ∑ j ∈ Finset.range L, ∑ τ ∈ Finset.range (C.p.Kc i),
        ∑ x ∈ C.chs i U (r * L + j), ∑ y ∈ C.chs i W τ,
          (if C.ad (i+1) x y then (C.st (i+1) x).conv (C.st (i+1) y) s else 0) ≤
      ∑ j ∈ Finset.range L, ∑ τ ∈ Finset.range (C.p.Kc i),
        (|(C.sub i U (r * L + j)).conv (C.sub i W τ) s -
          ∑ x ∈ C.chs i U (r * L + j), ∑ y ∈ C.chs i W τ, (C.st (i+1) x).conv (C.st (i+1) y) s| +
        ∑ x ∈ C.chs i U (r * L + j), ∑ y ∈ C.chs i W τ,
          (if C.ad (i+1) x y then 0 else (C.st (i+1) x).conv (C.st (i+1) y) s)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum (fun j _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum (fun τ _ => ?_)
    have e : ∑ x ∈ C.chs i U (r * L + j), ∑ y ∈ C.chs i W τ, (C.st (i+1) x).conv (C.st (i+1) y) s =
        ∑ x ∈ C.chs i U (r * L + j), ∑ y ∈ C.chs i W τ,
          (if C.ad (i+1) x y then (C.st (i+1) x).conv (C.st (i+1) y) s else 0) +
        ∑ x ∈ C.chs i U (r * L + j), ∑ y ∈ C.chs i W τ,
          (if C.ad (i+1) x y then 0 else (C.st (i+1) x).conv (C.st (i+1) y) s) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      split_ifs <;> ring
    have := le_abs_self ((C.sub i U (r * L + j)).conv (C.sub i W τ) s -
      ∑ x ∈ C.chs i U (r * L + j), ∑ y ∈ C.chs i W τ, (C.st (i+1) x).conv (C.st (i+1) y) s)
    linarith
  have hA0 := C.A2_nonneg H i n s
  have key : 1 + 1 / (C.I i : ℝ) - C.mb i n U W * C.Ftc i n U W r s ≤
      C.mb i n U W * (1 + 4 / (C.I i : ℝ)) ^ 2 * C.A2 i n s := by
    have e1 : C.mb i n U W * (1 + 4 / (C.I i : ℝ)) ^ 2 * (C.d i U * C.d i W) * C.h1 i n U W =
        C.mb i n U W * (1 + 4 / (C.I i : ℝ)) ^ 2 * ∑ j ∈ Finset.range L,
          ∑ τ ∈ Finset.range (C.p.Kc i), (C.sub i U (r * L + j)).conv (C.sub i W τ) s := by
      rw [hfull]; simp only [d]; ring
    have h2 : C.mb i n U W * ((1 + 4 / (C.I i : ℝ)) ^ 2 * ∑ j ∈ Finset.range L,
        ∑ τ ∈ Finset.range (C.p.Kc i), ∑ x ∈ C.chs i U (r * L + j), ∑ y ∈ C.chs i W τ,
          (if C.ad (i+1) x y then (C.st (i+1) x).conv (C.st (i+1) y) s else 0)) ≤
        C.mb i n U W * C.Ftc i n U W r s := mul_le_mul_of_nonneg_left hFt hm.le
    have h3 := mul_le_mul_of_nonneg_left (hdiff.trans hA) (mul_nonneg hm.le hq0)
    nlinarith
  calc _ ≤ C.mb i n U W * (1 + 4 / (C.I i : ℝ)) ^ 2 * C.A2 i n s := key
    _ ≤ spMax C.hRL C.p C.sp i * 2 * C.A2 i n s :=
        mul_le_mul_of_nonneg_right (mul_le_mul hmle hq hq0 (by positivity)) hA0
    _ = _ := by ring

/-- **`T'_n ⊆ {Φ > 1/(2I)}`** -/
lemma phi_big (H : C.Hyp) {i n : ℕ} {s : ℝ} (hJ : ¬ C.GoodJ i n s) :
    1 / (2 * (C.I i : ℝ)) < C.Phi i n s := by
  unfold GoodJ at hJ
  push Not at hJ
  obtain ⟨U, W, r, hp, hBU, hr, hK1, hK2, hlt⟩ := hJ
  have hA0 := C.A2_nonneg H i n s
  have hS0 := C.Ast_nonneg i n s
  have hsp : (0:ℝ) ≤ spMax C.hRL C.p C.sp i := Nat.cast_nonneg _
  have hI : (0:ℝ) < C.I i := by exact_mod_cast (show 0 < C.I i by have := C.I_ge H i; omega)
  have e2 : 1 + 1 / (C.I i : ℝ) - (1 + 1 / (2 * (C.I i : ℝ))) = 1 / (2 * (C.I i : ℝ)) := by
    field_simp; ring
  by_cases hBW : C.inB i W.1
  · simp only [FJ, if_pos hBW] at hlt
    have := C.claimA_tc H hp hBU hBW hr hK1 hK2
    unfold Phi; linarith
  · simp only [FJ, if_neg hBW] at hlt
    obtain ⟨hU, hW⟩ := C.ad_vld hp.2.1.1
    have hT := C.T_big H hp.2.1
    have hfull := C.Jst_full H hp.2.1 hK1 hK2 (C.W1 i W) rfl rfl
    have hTf : 1 + 1 / (C.I i : ℝ) ≤ C.Tf i n U W r s := by
      unfold Tf; rw [hfull]; simp only [W1]
      calc _ ≤ _ := hT
        _ = _ := by ring
    have hmem : (U, W) ∈ C.Eref i n := by
      obtain ⟨a1, a2, a3, a4⟩ := C.el_ann H hp.2.1
      simp only [Eref, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨C.mem_win H hU a1 a3, C.mem_win H hW a2 a4⟩, hp, hBU, hBW⟩
    have hterm : 1 / (2 * (C.I i : ℝ)) < max 0 (C.Tf i n U W r s - C.mb i n U W * C.Fst i n U W r s) :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have h1 : max 0 (C.Tf i n U W r s - C.mb i n U W * C.Fst i n U W r s) ≤
        ∑ r' ∈ Finset.range (C.R1 i n U W),
          max 0 (C.Tf i n U W r' s - C.mb i n U W * C.Fst i n U W r' s) :=
      Finset.single_le_sum (f := fun r' => max 0 (C.Tf i n U W r' s -
        C.mb i n U W * C.Fst i n U W r' s)) (fun _ _ => le_max_left _ _) (Finset.mem_range.2 hr)
    have h2 : ∑ r' ∈ Finset.range (C.R1 i n U W),
          max 0 (C.Tf i n U W r' s - C.mb i n U W * C.Fst i n U W r' s) ≤ C.Ast i n s := by
      have := Finset.single_le_sum (s := C.Eref i n) (a := (U, W))
        (f := fun e : (ℕ × ℕ) × (ℕ × ℕ) => ∑ r' ∈ Finset.range (C.R1 i n e.1 e.2),
          max 0 (C.Tf i n e.1 e.2 r' s - C.mb i n e.1 e.2 * C.Fst i n e.1 e.2 r' s))
        (fun e _ => Finset.sum_nonneg (fun _ _ => le_max_left _ _)) hmem
      exact this
    have : max 0 (C.Tf i n U W r s - C.mb i n U W * C.Fst i n U W r s) ≤ C.Ast i n s :=
      h1.trans h2
    unfold Phi
    have := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hsp) hA0
    linarith

end ACtx
end Asg
end Basis
