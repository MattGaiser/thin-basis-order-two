import Basis.Asm.Assign12

/-! # Stage D, part 13: exceptional blocks (S2) — generic counting, Lipschitz bound of `G_n` -/

namespace Basis
open Classical MeasureTheory

namespace Asg

/-- **Block counting** (S2): blocks `[jλ, (j+1)λ) ⊂ D_n` containing a point where a nonnegative
`L`-Lipschitz `f` exceeds `θ` number at most `2 ∫_{D_n} f / (θ λ)` when `L λ ≤ θ/2`. -/
lemma count_blocks {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ s, 0 ≤ f s) {n Λ : ℕ} (hΛ : 0 < Λ)
    {L θ A : ℝ} (hL : ∀ s t, |f s - f t| ≤ L * |s - t|) (hθ : 0 < θ)
    (hLl : L * ((3:ℝ) ^ n / Λ) ≤ θ / 2)
    (hint : ∫ s in Set.Ico ((3:ℝ) ^ n) ((3:ℝ) ^ (n+1)), f s ≤ A) :
    (((Finset.Ico Λ (3 * Λ)).filter (fun j : ℕ => ∃ s, (j : ℝ) * ((3:ℝ) ^ n / Λ) ≤ s ∧
      s < (j + 1) * ((3:ℝ) ^ n / Λ) ∧ θ < f s)).card : ℝ) * (θ / 2) * ((3:ℝ) ^ n / Λ) ≤ A := by
  set lam : ℝ := (3:ℝ) ^ n / Λ with hlam
  have hΛ' : (0:ℝ) < Λ := by exact_mod_cast hΛ
  have hl : 0 < lam := by positivity
  set bad := (Finset.Ico Λ (3 * Λ)).filter (fun j : ℕ => ∃ s, (j : ℝ) * lam ≤ s ∧
      s < (j + 1) * lam ∧ θ < f s)
  set blk : ℕ → Set ℝ := fun j => Set.Ico ((j : ℝ) * lam) ((j + 1) * lam)
  have hint_on : ∀ a b : ℝ, IntegrableOn f (Set.Ico a b) :=
    fun a b => (hf.integrableOn_Icc (a := a) (b := b)).mono_set Set.Ico_subset_Icc_self
  -- each bad block carries mass ≥ (θ/2) λ
  have hblk : ∀ j ∈ bad, (θ / 2) * lam ≤ ∫ s in blk j, f s := by
    intro j hj
    obtain ⟨-, s0, h1, h2, h3⟩ := Finset.mem_filter.1 hj
    have hlow : ∀ s ∈ blk j, θ / 2 ≤ f s := by
      intro s hs
      have hd : |s - s0| ≤ lam := by
        rw [abs_le]; simp only [blk, Set.mem_Ico] at hs; constructor <;> nlinarith
      have := hL s s0
      have h4 : |f s - f s0| ≤ θ / 2 := this.trans ((mul_le_mul_of_nonneg_left hd
        (le_trans (abs_nonneg _) (by
          have := hL (s0 + 1) s0; simp at this; linarith [abs_nonneg (f (s0+1) - f s0)]))).trans hLl)
      rw [abs_le] at h4; linarith
    have hvol : volume.real (blk j) = lam := by
      simp only [blk, Real.volume_real_Ico]
      rw [max_eq_left (by nlinarith)]; ring
    calc (θ / 2) * lam = ∫ s in blk j, (θ / 2) := by
          rw [setIntegral_const, smul_eq_mul, hvol, mul_comm]
      _ ≤ ∫ s in blk j, f s :=
          setIntegral_mono_on (integrableOn_const (by simp [blk, Real.volume_Ico]))
            (hint_on _ _) measurableSet_Ico hlow
  have hdisj : Set.Pairwise (bad : Set ℕ) (Function.onFun Disjoint blk) := by
    intro j _ j' _ hjj
    simp only [Function.onFun, blk]
    rw [Set.disjoint_left]
    intro s hs hs'
    simp only [Set.mem_Ico] at hs hs'
    rcases lt_or_gt_of_ne hjj with h | h
    · have : (j : ℝ) + 1 ≤ j' := by exact_mod_cast h
      nlinarith
    · have : (j' : ℝ) + 1 ≤ j := by exact_mod_cast h
      nlinarith
  have hsub : (⋃ j ∈ bad, blk j) ⊆ Set.Ico ((3:ℝ) ^ n) ((3:ℝ) ^ (n+1)) := by
    intro s hs
    simp only [Set.mem_iUnion] at hs
    obtain ⟨j, hj, hs⟩ := hs
    have hj' := (Finset.mem_Ico.1 (Finset.mem_filter.1 hj).1)
    have a1 : (Λ : ℝ) ≤ j := by exact_mod_cast hj'.1
    have a2 : (j : ℝ) + 1 ≤ 3 * Λ := by exact_mod_cast hj'.2
    simp only [blk, Set.mem_Ico] at hs
    have e1 : (Λ : ℝ) * lam = 3 ^ n := by simp only [hlam]; field_simp
    constructor
    · nlinarith
    · rw [pow_succ]; nlinarith
  have hsum : ∑ j ∈ bad, ∫ s in blk j, f s ≤ A := by
    rw [← integral_biUnion_finset bad (fun j _ => measurableSet_Ico) hdisj
      (fun j _ => hint_on _ _)]
    refine le_trans (setIntegral_mono_set (hint_on _ _) ?_ (Filter.Eventually.of_forall hsub))
      hint
    exact Filter.Eventually.of_forall (fun s => hf0 s)
  calc (bad.card : ℝ) * (θ / 2) * lam = ∑ _j ∈ bad, (θ / 2) * lam := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ j ∈ bad, ∫ s in blk j, f s := Finset.sum_le_sum hblk
    _ ≤ A := hsum

lemma abs_min_sub (a x y : ℝ) : |min a x - min a y| ≤ |x - y| := by
  have := le_abs_self (x - y); have := neg_abs_le (x - y)
  simp only [min_def]; split_ifs <;> (rw [abs_le]; constructor <;> linarith)
lemma abs_max_sub (a x y : ℝ) : |max a x - max a y| ≤ |x - y| := by
  have := le_abs_self (x - y); have := neg_abs_le (x - y)
  simp only [max_def]; split_ifs <;> (rw [abs_le]; constructor <;> linarith)

/-- convolution densities of steps are Lipschitz -/
lemma conv_lip (a b : Step) (s t : ℝ) :
    |a.conv b s - a.conv b t| ≤ 2 * |a.ht * b.ht| * |s - t| := by
  unfold Step.conv
  rw [← mul_sub, abs_mul, mul_comm 2, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_max_sub 0 _ _).trans ?_
  have h1 := abs_min_sub a.hi (s - b.lo) (t - b.lo)
  have h2 := abs_max_sub a.lo (s - b.hi) (t - b.hi)
  have e1 : s - b.lo - (t - b.lo) = s - t := by ring
  have e2 : s - b.hi - (t - b.hi) = s - t := by ring
  rw [e1] at h1; rw [e2] at h2
  calc |min a.hi (s - b.lo) - max a.lo (s - b.hi) - (min a.hi (t - b.lo) - max a.lo (t - b.hi))|
      = |(min a.hi (s - b.lo) - min a.hi (t - b.lo)) - (max a.lo (s - b.hi) -
          max a.lo (t - b.hi))| := by ring_nf
    _ ≤ |min a.hi (s - b.lo) - min a.hi (t - b.lo)| + |max a.lo (s - b.hi) -
          max a.lo (t - b.hi)| := abs_sub _ _
    _ ≤ 2 * |s - t| := by linarith

namespace ACtx
variable (C : ACtx)

lemma card_win (H : C.Hyp) (i n : ℕ) : (C.win i n).card ≤ (C.I i + 2) * (C.cs i).V := by
  unfold win
  calc _ ≤ ∑ k ∈ Finset.Icc (n - (C.I i + 1)) n,
        ((Finset.range (C.nO i k)).image (fun a => (k, a))).card := Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.Icc (n - (C.I i + 1)) n, (C.cs i).V :=
        Finset.sum_le_sum (fun k _ => Finset.card_image_le.trans (by simpa using C.nO_le H i k))
    _ = (Finset.Icc (n - (C.I i + 1)) n).card * (C.cs i).V := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (C.I i + 2) * (C.cs i).V := Nat.mul_le_mul_right _ (by rw [Nat.card_Icc]; omega)

/-- heights of a pair whose annuli lie in `[n-1-I, n]` -/
lemma dd_le (H : C.Hyp) {i n : ℕ} {u v : ℕ × ℕ} {c c' : ℕ} (hu : C.vld c u) (hv : C.vld c' v)
    (h1 : n ≤ u.1 + C.I i + 1) (h2 : n ≤ v.1 + C.I i + 1) :
    C.d c u * C.d c' v ≤ (C.cs c).H * (C.cs c').H * 3 ^ (C.I i + 1) / 3 ^ n := by
  have du := C.d_le H hu; have dv := C.d_le H hv
  have pu := C.d_pos H hu; have pv := C.d_pos H hv
  have hHu := C.H_pos H hu; have hHv := C.H_pos H hv
  have s1 : (0:ℝ) < √3 ^ u.1 := by positivity
  have s2 : (0:ℝ) < √3 ^ v.1 := by positivity
  have key : (3:ℝ) ^ n ≤ √3 ^ u.1 * √3 ^ v.1 * 3 ^ (C.I i + 1) := by
    have h1' : (1:ℝ) ≤ √3 := by rw [Real.one_le_sqrt]; norm_num
    calc (3:ℝ) ^ n = √3 ^ n * √3 ^ n := (sqrt3_sq n).symm
      _ ≤ √3 ^ (u.1 + (C.I i + 1)) * √3 ^ (v.1 + (C.I i + 1)) :=
          mul_le_mul (pow_le_pow_right₀ h1' (by omega)) (pow_le_pow_right₀ h1' (by omega))
            (by positivity) (by positivity)
      _ = √3 ^ u.1 * √3 ^ v.1 * (√3 ^ (C.I i + 1) * √3 ^ (C.I i + 1)) := by
          rw [pow_add, pow_add]; ring
      _ = _ := by rw [sqrt3_sq]
  rw [le_div_iff₀ (by positivity)]
  calc C.d c u * C.d c' v * 3 ^ n ≤ ((C.cs c).H / √3 ^ u.1) * ((C.cs c').H / √3 ^ v.1) *
        (√3 ^ u.1 * √3 ^ v.1 * 3 ^ (C.I i + 1)) :=
        mul_le_mul (mul_le_mul du dv pv.le (by positivity)) key (by positivity) (by positivity)
    _ = _ := by field_simp

lemma Gd_cont (i n : ℕ) : Continuous (Gd C.hRL C.p C.b i n) := by
  unfold Gd
  refine continuous_finset_sum _ (fun v _ => continuous_finset_sum _ (fun w _ => ?_))
  split_ifs
  · exact (Step.conv_continuous _ _).div_const 2
  · exact continuous_const

/-- `G_n` is Lipschitz with constant `LipGc / 3^n` -/
lemma Gd_lip (H : C.Hyp) {i n : ℕ} (s t : ℝ) :
    |Gd C.hRL C.p C.b i n s - Gd C.hRL C.p C.b i n t| ≤
      LipGc C.hRL C.p i / 3 ^ n * |s - t| := by
  set K := (C.cs i).H * (C.cs i).H * 3 ^ (C.I i + 1) / 3 ^ n
  have hterm : ∀ v w : LV C.hRL C.p C.b i,
      |(if Elig C.hRL C.p C.b i n v w then
          ((lay C.hRL C.p C.b i).o.st v).conv ((lay C.hRL C.p C.b i).o.st w) s / 2 else 0) -
        (if Elig C.hRL C.p C.b i n v w then
          ((lay C.hRL C.p C.b i).o.st v).conv ((lay C.hRL C.p C.b i).o.st w) t / 2 else 0)| ≤
      (if Elig C.hRL C.p C.b i n v w then K * |s - t| else 0) := by
    intro v w
    split_ifs with hE
    · rw [C.elig_iff] at hE
      obtain ⟨a1, a2, a3, a4⟩ := C.el_ann H hE
      have hd := C.dd_le H (C.fl_vld v) (C.fl_vld w) a3 a4
      rw [← sub_div, abs_div, abs_two]
      have hc := conv_lip ((lay C.hRL C.p C.b i).o.st v) ((lay C.hRL C.p C.b i).o.st w) s t
      rw [← C.st_fl, ← C.st_fl] at hc ⊢
      have h0 : |(C.st i (C.fl v)).ht * (C.st i (C.fl w)).ht| = C.d i (C.fl v) * C.d i (C.fl w) := by
        rw [abs_of_nonneg (show 0 ≤ (C.st i (C.fl v)).ht * (C.st i (C.fl w)).ht from
          mul_nonneg (C.d_pos H (C.fl_vld v)).le (C.d_pos H (C.fl_vld w)).le)]; rfl
      rw [h0] at hc
      rw [div_le_iff₀ (by norm_num)]
      have := mul_le_mul_of_nonneg_right hd (abs_nonneg (s - t))
      linarith
    · simp
  unfold Gd
  simp only [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun v _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun w _ => hterm v w)))).trans ?_
  -- count eligible pairs
  rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  set T := (vset C.hRL C.p C.b i ×ˢ vset C.hRL C.p C.b i).filter
    (fun x => Elig C.hRL C.p C.b i n x.1 x.2)
  have hT : T.card ≤ ((C.I i + 2) * (C.cs i).V) ^ 2 := by
    have hmap : T.card = (T.image (fun x => (C.fl x.1, C.fl x.2))).card := by
      rw [Finset.card_image_of_injOn]
      intro x _ y _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (C.fl_inj h.1) (C.fl_inj h.2)
    rw [hmap, sq]
    calc _ ≤ (C.win i n ×ˢ C.win i n).card := Finset.card_le_card (by
          intro e he
          simp only [Finset.mem_image, T, Finset.mem_filter] at he
          obtain ⟨x, ⟨-, hE⟩, rfl⟩ := he
          rw [C.elig_iff] at hE
          obtain ⟨a1, a2, a3, a4⟩ := C.el_ann H hE
          exact Finset.mem_product.2 ⟨C.mem_win H (C.fl_vld _) a1 a3,
            C.mem_win H (C.fl_vld _) a2 a4⟩)
      _ = (C.win i n).card * (C.win i n).card := Finset.card_product _ _
      _ ≤ _ := Nat.mul_le_mul (C.card_win H i n) (C.card_win H i n)
  have hT' : (T.card : ℝ) ≤ (((C.I i + 2) * ((C.cs i).V + 1) : ℕ) : ℝ) ^ 2 := by
    have : ((C.I i + 2) * (C.cs i).V) ^ 2 ≤ ((C.I i + 2) * ((C.cs i).V + 1)) ^ 2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.le_succ _)) 2
    exact_mod_cast hT.trans this
  have hK : K ≤ (|(C.cs i).H| + 1) ^ 2 * 3 ^ (C.I i + 1) / 3 ^ n := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have := abs_mul_abs_self (C.cs i).H; have := abs_nonneg (C.cs i).H
    nlinarith
  have hK0 : 0 ≤ K * |s - t| :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_self_nonneg _) (by positivity)) (by positivity))
      (abs_nonneg _)
  calc (T.card : ℝ) * (K * |s - t|)
      ≤ (((C.I i + 2) * ((C.cs i).V + 1) : ℕ) : ℝ) ^ 2 *
          ((|(C.cs i).H| + 1) ^ 2 * 3 ^ (C.I i + 1) / 3 ^ n * |s - t|) :=
        mul_le_mul hT' (mul_le_mul_of_nonneg_right hK (abs_nonneg _)) hK0 (by positivity)
    _ = LipGc C.hRL C.p i / 3 ^ n * |s - t| := by unfold LipGc; simp only [ACtx.I, ACtx.cs]; ring

end ACtx
end Asg
end Basis
