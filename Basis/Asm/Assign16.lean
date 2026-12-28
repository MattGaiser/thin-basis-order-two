import Basis.Asm.Assign15

/-! # Stage D, part 16: Lemma 6.2 — `∫_{D_n} Φ ≤ DC · ξ_{i+1} · 3^n` -/

namespace Basis
open Classical MeasureTheory

namespace Asg

lemma conv_unit_cdf (a : Step) (wl wh s : ℝ) (hw : wl ≤ wh) (ha : a.lo ≤ a.hi) :
    a.conv ⟨wl, wh, 1⟩ s = a.cdf (s - wl) - a.cdf (s - wh) := by
  unfold Step.conv Step.cdf
  simp only [mul_one]
  rw [← mul_sub]; congr 1
  simp only [min_def, max_def]; split_ifs <;> linarith

lemma sqrt3_win {k l n : ℕ} (hk : k ≤ n) (hl : l ≤ n) : √3 ^ (k + l) ≤ (3:ℝ) ^ n := by
  have h1 : (1:ℝ) ≤ √3 := by rw [Real.one_le_sqrt]; norm_num
  calc √3 ^ (k + l) ≤ √3 ^ (n + n) := pow_le_pow_right₀ h1 (by omega)
    _ = 3 ^ n := by rw [pow_add, sqrt3_sq]

namespace ACtx
variable (C : ACtx)

/-- disjoint children sums are bounded by the annulus sum -/
lemma sum_chs_le (H : C.Hyp) {i k : ℕ} (F : ℕ × ℕ → ℝ) (hF : ∀ x, 0 ≤ F x) :
    ∑ a ∈ Finset.range (C.nO i k), ∑ σ ∈ Finset.range (C.p.Kc i), ∑ x ∈ C.chs i (k, a) σ, F x ≤
      ∑ j ∈ Finset.range (C.nO (i+1) k), F (k, j) := by
  set P := Finset.range (C.nO i k) ×ˢ Finset.range (C.p.Kc i)
  have hdisj : Set.Pairwise (P : Set (ℕ × ℕ))
      (Function.onFun Disjoint (fun q => C.chs i (k, q.1) q.2)) := by
    intro q hq q' hq' hne
    simp only [P, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hq hq'
    exact C.chs_disj H hq.2 hq'.2 (by
      intro h; apply hne; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1.2 h.2)
  rw [← Finset.sum_product' (f := fun a σ => ∑ x ∈ C.chs i (k, a) σ, F x),
    ← Finset.sum_biUnion hdisj,
    ← Finset.sum_image (s := Finset.range (C.nO (i+1) k)) (g := fun j => (k, j)) (f := F)
      (fun x _ y _ h => by simpa using h)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    simp only [Finset.mem_biUnion, P, Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨q, ⟨-, hq⟩, hx⟩ := hx
    obtain ⟨hv, he, -⟩ := (C.mem_chs H hq).1 hx
    simp only [Finset.mem_image, Finset.mem_range]
    exact ⟨x.2, by rw [show C.nO (i+1) k = C.nO (i+1) x.1 by rw [he]]; exact hv,
      Prod.ext he.symm rfl⟩
  · intro x _ _; exact hF x

lemma win_dec (i n : ℕ) (f : ℕ × ℕ → ℝ) :
    ∑ U ∈ C.win i n, f U = ∑ k ∈ C.Wk i n, ∑ a ∈ Finset.range (C.nO i k), f (k, a) := by
  unfold win Wk
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_image (fun x _ y _ h => by simpa using h)]
  · intro k _ k' _ hk
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_image] at hx hx'
    obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, h⟩ := hx'
    exact hk (congrArg Prod.fst h).symm

/-! ## the two-child part -/

lemma int_T1 {a b : Step} {X Y : Finset (ℕ × ℕ)} (g : (ℕ × ℕ) → Step) :
    Integrable (fun s => |a.conv b s - ∑ x ∈ X, ∑ y ∈ Y, (g x).conv (g y) s|) :=
  ((Step.conv_integrable a b).sub (integrable_finset_sum _ (fun x _ =>
    integrable_finset_sum _ (fun y _ => Step.conv_integrable _ _)))).abs

lemma int_T2 {X Y : Finset (ℕ × ℕ)} (g : (ℕ × ℕ) → Step) (P : (ℕ × ℕ) → (ℕ × ℕ) → Prop) :
    Integrable (fun s => ∑ x ∈ X, ∑ y ∈ Y, (if P x y then 0 else (g x).conv (g y) s)) :=
  integrable_finset_sum _ (fun x _ => integrable_finset_sum _ (fun y _ => by
    by_cases h : P x y
    · simp only [if_pos h]; exact integrable_zero _ _ _
    · simp only [if_neg h]; exact Step.conv_integrable _ _))

lemma int_A2 (i n : ℕ) : Integrable (C.A2 i n) := by
  unfold A2
  refine integrable_finset_sum _ (fun k _ => integrable_finset_sum _ (fun l _ => ?_))
  by_cases h : C.inB i k ∧ C.inB i l
  · simp only [if_pos h]
    exact integrable_finset_sum _ (fun a _ => integrable_finset_sum _ (fun σ _ =>
      integrable_finset_sum _ (fun b _ => integrable_finset_sum _ (fun τ _ =>
        (int_T1 (C.st (i+1))).add (int_T2 (C.st (i+1)) (C.ad (i+1)))))))
  · simp only [if_neg h]; exact integrable_zero _ _ _

lemma integral_A2 (H : C.Hyp) {i n : ℕ} :
    ∫ s, C.A2 i n s ≤ 2 * ((C.I i : ℝ) + 2) ^ 2 * C.p.ξ (i+1) * 3 ^ n := by
  unfold A2
  rw [integral_finset_sum _ (fun k _ => integrable_finset_sum _ (fun l _ => by
    by_cases h : C.inB i k ∧ C.inB i l
    · simp only [if_pos h]
      exact integrable_finset_sum _ (fun a _ => integrable_finset_sum _ (fun σ _ =>
        integrable_finset_sum _ (fun b _ => integrable_finset_sum _ (fun τ _ =>
          (int_T1 (C.st (i+1))).add (int_T2 (C.st (i+1)) (C.ad (i+1)))))))
    · simp only [if_neg h]; exact integrable_zero _ _ _))]
  have hξ := (H.dh.ξpos (i+1)).le
  have hWk : ∀ k ∈ C.Wk i n, k ≤ n ∧ n ≤ k + C.I i + 1 := by
    intro k hk; simp only [Wk, Finset.mem_Icc] at hk; omega
  have key : ∀ k ∈ C.Wk i n, ∀ l ∈ C.Wk i n, ∫ s, (if C.inB i k ∧ C.inB i l then
      ∑ a ∈ Finset.range (C.nO i k), ∑ σ ∈ Finset.range (C.p.Kc i),
        ∑ b ∈ Finset.range (C.nO i l), ∑ τ ∈ Finset.range (C.p.Kc i),
          (|(C.sub i (k, a) σ).conv (C.sub i (l, b) τ) s -
            ∑ x ∈ C.chs i (k, a) σ, ∑ y ∈ C.chs i (l, b) τ, (C.st (i+1) x).conv (C.st (i+1) y) s| +
          ∑ x ∈ C.chs i (k, a) σ, ∑ y ∈ C.chs i (l, b) τ,
            (if C.ad (i+1) x y then 0 else (C.st (i+1) x).conv (C.st (i+1) y) s))
      else 0) ≤ 2 * C.p.ξ (i+1) * 3 ^ n := by
    intro k hk l hl
    obtain ⟨hk1, hk2⟩ := hWk k hk; obtain ⟨hl1, hl2⟩ := hWk l hl
    have hsq := sqrt3_win hk1 hl1
    by_cases h : C.inB i k ∧ C.inB i l
    · simp only [if_pos h]
      have hd1 : (k : ℤ) - l ≤ C.I (i+1) + 5 := by rw [C.I_succ]; push_cast; omega
      have hd2 : (l : ℤ) - k ≤ C.I (i+1) + 5 := by rw [C.I_succ]; push_cast; omega
      have h3 := C.R3 H h.1 h.2 hd1 hd2
      have h4 := C.R4 H (i := i) hd1 hd2
      -- integrate termwise
      have e : ∫ s, ∑ a ∈ Finset.range (C.nO i k), ∑ σ ∈ Finset.range (C.p.Kc i),
          ∑ b ∈ Finset.range (C.nO i l), ∑ τ ∈ Finset.range (C.p.Kc i),
            (|(C.sub i (k, a) σ).conv (C.sub i (l, b) τ) s -
              ∑ x ∈ C.chs i (k, a) σ, ∑ y ∈ C.chs i (l, b) τ,
                (C.st (i+1) x).conv (C.st (i+1) y) s| +
            ∑ x ∈ C.chs i (k, a) σ, ∑ y ∈ C.chs i (l, b) τ,
              (if C.ad (i+1) x y then 0 else (C.st (i+1) x).conv (C.st (i+1) y) s)) =
          ∑ a ∈ Finset.range (C.nO i k), ∑ σ ∈ Finset.range (C.p.Kc i),
            ∑ b ∈ Finset.range (C.nO i l), ∑ τ ∈ Finset.range (C.p.Kc i),
              ((∫ s, |(C.sub i (k, a) σ).conv (C.sub i (l, b) τ) s -
                ∑ x ∈ C.chs i (k, a) σ, ∑ y ∈ C.chs i (l, b) τ,
                  (C.st (i+1) x).conv (C.st (i+1) y) s|) +
              ∑ x ∈ C.chs i (k, a) σ, ∑ y ∈ C.chs i (l, b) τ,
                (if C.ad (i+1) x y then 0 else
                  (C.st (i+1) x).mass * (C.st (i+1) y).mass)) := by
        rw [integral_finset_sum]
        swap
        · intro a _
          exact integrable_finset_sum _ (fun σ _ => integrable_finset_sum _ (fun b _ =>
            integrable_finset_sum _ (fun τ _ => (int_T1 (C.st (i+1))).add
              (int_T2 (C.st (i+1)) (C.ad (i+1))))))
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [integral_finset_sum]
        swap
        · intro σ _
          exact integrable_finset_sum _ (fun b _ => integrable_finset_sum _ (fun τ _ =>
            (int_T1 (C.st (i+1))).add (int_T2 (C.st (i+1)) (C.ad (i+1)))))
        refine Finset.sum_congr rfl (fun σ hσ => ?_)
        rw [integral_finset_sum]
        swap
        · intro b _
          exact integrable_finset_sum _ (fun τ _ =>
            (int_T1 (C.st (i+1))).add (int_T2 (C.st (i+1)) (C.ad (i+1))))
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [integral_finset_sum]
        swap
        · intro τ _
          exact (int_T1 (C.st (i+1))).add (int_T2 (C.st (i+1)) (C.ad (i+1)))
        refine Finset.sum_congr rfl (fun τ hτ => ?_)
        rw [integral_add (int_T1 (C.st (i+1))) (int_T2 (C.st (i+1)) (C.ad (i+1)))]
        congr 1
        rw [integral_finset_sum]
        swap
        · intro x _
          exact integrable_finset_sum _ (fun y _ => by
            by_cases h : C.ad (i+1) x y
            · simp only [if_pos h]; exact integrable_zero _ _ _
            · simp only [if_neg h]; exact Step.conv_integrable _ _)
        refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [integral_finset_sum]
        swap
        · intro y _
          by_cases h : C.ad (i+1) x y
          · simp only [if_pos h]; exact integrable_zero _ _ _
          · simp only [if_neg h]; exact Step.conv_integrable _ _
        refine Finset.sum_congr rfl (fun y hy => ?_)
        by_cases had : C.ad (i+1) x y
        · simp only [if_pos had, integral_zero]
        · simp only [if_neg had]
          have vx := (C.chs_child H (Finset.mem_range.1 hσ) hx).1
          have vy := (C.chs_child H (Finset.mem_range.1 hτ) hy).1
          exact Step.integral_conv _ _ (C.st_good H vx).2.1.le (C.st_good H vy).2.1.le
      rw [e]
      simp only [Finset.sum_add_distrib]
      -- the non-edge part
      have hG : ∀ x y : ℕ × ℕ, 0 ≤ (if C.ad (i+1) x y then (0:ℝ) else
          (C.st (i+1) x).mass * (C.st (i+1) y).mass) := by
        intro x y; split_ifs
        · exact le_rfl
        · by_cases hx : C.vld (i+1) x
          · by_cases hy : C.vld (i+1) y
            · exact mul_nonneg (Step.mass_nonneg _ (C.d_pos H hx).le (C.st_good H hx).2.1.le)
                (Step.mass_nonneg _ (C.d_pos H hy).le (C.st_good H hy).2.1.le)
            · simp [st, show ¬ (y.2 < C.nO (i+1) y.1) from hy, Step.mass]
          · simp [st, show ¬ (x.2 < C.nO (i+1) x.1) from hx, Step.mass]
      have hNE : ∑ a ∈ Finset.range (C.nO i k), ∑ σ ∈ Finset.range (C.p.Kc i),
          ∑ b ∈ Finset.range (C.nO i l), ∑ τ ∈ Finset.range (C.p.Kc i),
            ∑ x ∈ C.chs i (k, a) σ, ∑ y ∈ C.chs i (l, b) τ,
              (if C.ad (i+1) x y then 0 else (C.st (i+1) x).mass * (C.st (i+1) y).mass) ≤
          C.p.ξ (i+1) * √3 ^ (k + l) := by
        refine le_trans ?_ h4
        have e2 : ∀ a σ, ∑ b ∈ Finset.range (C.nO i l), ∑ τ ∈ Finset.range (C.p.Kc i),
            ∑ x ∈ C.chs i (k, a) σ, ∑ y ∈ C.chs i (l, b) τ,
              (if C.ad (i+1) x y then (0:ℝ) else (C.st (i+1) x).mass * (C.st (i+1) y).mass) =
            ∑ x ∈ C.chs i (k, a) σ, ∑ b ∈ Finset.range (C.nO i l),
              ∑ τ ∈ Finset.range (C.p.Kc i), ∑ y ∈ C.chs i (l, b) τ,
                (if C.ad (i+1) x y then (0:ℝ) else (C.st (i+1) x).mass * (C.st (i+1) y).mass) := by
          intro a σ
          refine (Finset.sum_congr rfl (fun b _ => Finset.sum_comm)).trans ?_
          exact Finset.sum_comm
        simp only [e2]
        refine le_trans (Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun σ _ =>
          Finset.sum_le_sum (fun x _ => C.sum_chs_le H (i := i) (k := l)
            (fun y => if C.ad (i+1) x y then (0:ℝ) else
              (C.st (i+1) x).mass * (C.st (i+1) y).mass) (fun y => hG x y))))) ?_
        exact C.sum_chs_le H (i := i) (k := k) (fun x => ∑ j ∈ Finset.range (C.nO (i+1) l),
          (if C.ad (i+1) x (l, j) then (0:ℝ) else (C.st (i+1) x).mass * (C.st (i+1) (l, j)).mass))
          (fun x => Finset.sum_nonneg (fun j _ => hG x (l, j)))
      have : C.p.ξ (i+1) * √3 ^ (k + l) ≤ C.p.ξ (i+1) * 3 ^ n := mul_le_mul_of_nonneg_left hsq hξ
      linarith
    · simp only [if_neg h, integral_zero]; positivity
  calc ∑ k ∈ C.Wk i n, ∫ s, (∑ l ∈ C.Wk i n, _) = ∑ k ∈ C.Wk i n, ∑ l ∈ C.Wk i n, ∫ s, _ := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [integral_finset_sum _ (fun l _ => by
          by_cases h : C.inB i k ∧ C.inB i l
          · simp only [if_pos h]
            exact integrable_finset_sum _ (fun a _ => integrable_finset_sum _ (fun σ _ =>
              integrable_finset_sum _ (fun b _ => integrable_finset_sum _ (fun τ _ =>
                (int_T1 (C.st (i+1))).add (int_T2 (C.st (i+1)) (C.ad (i+1)))))))
          · simp only [if_neg h]; exact integrable_zero _ _ _)]
    _ ≤ ∑ k ∈ C.Wk i n, ∑ l ∈ C.Wk i n, 2 * C.p.ξ (i+1) * 3 ^ n :=
        Finset.sum_le_sum (fun k hk => Finset.sum_le_sum (fun l hl => key k hk l hl))
    _ = ((C.Wk i n).card : ℝ) ^ 2 * (2 * C.p.ξ (i+1) * 3 ^ n) := by
        simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ((C.I i : ℝ) + 2) ^ 2 * (2 * C.p.ξ (i+1) * 3 ^ n) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : (C.Wk i n).card ≤ C.I i + 2 := by unfold Wk; rw [Nat.card_Icc]; omega
        have : ((C.Wk i n).card : ℝ) ≤ C.I i + 2 := by exact_mod_cast this
        nlinarith [Nat.cast_nonneg (α := ℝ) (C.Wk i n).card]
    _ = _ := by ring

end ACtx
end Asg
end Basis
