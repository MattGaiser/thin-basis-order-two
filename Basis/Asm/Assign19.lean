import Basis.Asm.Assign18

/-! # Stage D, part 19: Lipschitz bound of the deficit `Φ` (S2) -/

namespace Basis
open Classical MeasureTheory

namespace Asg

/-- `f` is `L`-Lipschitz -/
def LipB (f : ℝ → ℝ) (L : ℝ) : Prop := ∀ s t, |f s - f t| ≤ L * |s - t|

namespace LipB
variable {f g : ℝ → ℝ} {L M : ℝ}

lemma mono (hf : LipB f L) (h : L ≤ M) : LipB f M := fun s t =>
  (hf s t).trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))

lemma add (hf : LipB f L) (hg : LipB g M) : LipB (fun s => f s + g s) (L + M) := fun s t => by
  have := hf s t; have := hg s t
  calc |f s + g s - (f t + g t)| = |(f s - f t) + (g s - g t)| := by ring_nf
    _ ≤ |f s - f t| + |g s - g t| := abs_add_le _ _
    _ ≤ _ := by linarith

lemma sub (hf : LipB f L) (hg : LipB g M) : LipB (fun s => f s - g s) (L + M) := fun s t => by
  have := hf s t; have := hg s t
  calc |f s - g s - (f t - g t)| = |(f s - f t) - (g s - g t)| := by ring_nf
    _ ≤ |f s - f t| + |g s - g t| := abs_sub _ _
    _ ≤ _ := by linarith

lemma abs (hf : LipB f L) : LipB (fun s => |f s|) L := fun s t =>
  (abs_abs_sub_abs_le_abs_sub _ _).trans (hf s t)

lemma max0 (hf : LipB f L) : LipB (fun s => max 0 (f s)) L := fun s t =>
  (abs_max_sub 0 _ _).trans (hf s t)

lemma cmul (c : ℝ) (hf : LipB f L) : LipB (fun s => c * f s) (|c| * L) := fun s t => by
  rw [← mul_sub, abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hf s t) (abs_nonneg _)

lemma const (c : ℝ) : LipB (fun _ => c) 0 := fun s t => by simp

lemma sum_card {α : Type*} (S : Finset α) {F : α → ℝ → ℝ} (hF : ∀ a ∈ S, LipB (F a) M) :
    LipB (fun s => ∑ a ∈ S, F a s) (S.card * M) := fun s t => by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun a ha => hF a ha s t)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

lemma conv_le (a b : Step) {κ : ℝ} (h : |a.ht * b.ht| ≤ κ) : LipB (a.conv b) (2 * κ) :=
  fun s t => (conv_lip a b s t).trans (mul_le_mul_of_nonneg_right (by linarith)
    (abs_nonneg _))

lemma ite (P : Prop) [Decidable P] (hf : LipB f L) (hg : LipB g L) :
    LipB (fun s => if P then f s else g s) L := by
  by_cases h : P
  · simp only [if_pos h]; exact hf
  · simp only [if_neg h]; exact hg

end LipB

namespace ACtx
variable (C : ACtx)

/-- uniform height bound in the window -/
noncomputable def Hm (i : ℕ) : ℝ := |(cst C.hRL C.p i).H| + |(cst C.hRL C.p (i+1)).H| + 1
noncomputable def kap (i n : ℕ) : ℝ := C.Hm i ^ 2 * 3 ^ (C.I i + 1) / 3 ^ n

lemma Hm_ge (i : ℕ) : 1 ≤ C.Hm i := by
  unfold Hm; have := abs_nonneg (cst C.hRL C.p i).H; have := abs_nonneg (cst C.hRL C.p (i+1)).H
  linarith

lemma kap_nonneg (i n : ℕ) : 0 ≤ C.kap i n := by unfold kap; positivity

lemma d_hm (H : C.Hyp) {i n c : ℕ} {u : ℕ × ℕ} (hu : C.vld c u) (hc : c = i ∨ c = i + 1)
    (hn : n ≤ u.1 + C.I i + 1) : C.d c u ≤ C.Hm i * √3 ^ (C.I i + 1) / √3 ^ n := by
  refine (C.d_win H hu hn).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity))
  unfold Hm; have := abs_nonneg (cst C.hRL C.p i).H; have := abs_nonneg (cst C.hRL C.p (i+1)).H
  rcases hc with rfl | rfl <;> dsimp only [ACtx.cs] <;> linarith

lemma dd_kap (H : C.Hyp) {i n c c' : ℕ} {u v : ℕ × ℕ} (hu : C.vld c u) (hv : C.vld c' v)
    (hc : c = i ∨ c = i + 1) (hc' : c' = i ∨ c' = i + 1) (hn : n ≤ u.1 + C.I i + 1)
    (hn' : n ≤ v.1 + C.I i + 1) : C.d c u * C.d c' v ≤ C.kap i n := by
  have h1 := C.d_hm H hu hc hn; have h2 := C.d_hm H hv hc' hn'
  have p1 := C.d_pos H hu; have p2 := C.d_pos H hv
  calc C.d c u * C.d c' v ≤ (C.Hm i * √3 ^ (C.I i + 1) / √3 ^ n) *
        (C.Hm i * √3 ^ (C.I i + 1) / √3 ^ n) := mul_le_mul h1 h2 p2.le (le_trans p1.le h1)
    _ = C.kap i n := by
        unfold kap; rw [← sqrt3_sq (C.I i + 1), ← sqrt3_sq n]; field_simp

lemma card_chs (H : C.Hyp) {i : ℕ} {U : ℕ × ℕ} {σ : ℕ} :
    ((C.chs i U σ).card : ℝ) ≤ (C.cs (i+1)).V := by
  have h : (C.chs i U σ).card ≤ (C.cs (i+1)).V :=
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans
      (by rw [Finset.card_range]; exact C.nO_le H _ _))
  exact_mod_cast h

/-- Lipschitz bound of the two-child part -/
lemma lip_A2 (H : C.Hyp) (i n : ℕ) :
    LipB (C.A2 i n) (((C.I i : ℝ) + 2) ^ 2 * (((C.cs i).V : ℝ) * C.p.Kc i) ^ 2 *
      (2 * C.kap i n * (1 + 2 * ((C.cs (i+1)).V : ℝ) ^ 2))) := by
  have hκ := C.kap_nonneg i n
  set V' : ℝ := ((C.cs (i+1)).V : ℝ)
  have hV' : 0 ≤ V' := Nat.cast_nonneg _
  set M1 := 2 * C.kap i n * (1 + 2 * V' ^ 2)
  have hM1 : 0 ≤ M1 := by positivity
  -- the basic term
  have hT : ∀ k ∈ C.Wk i n, ∀ l ∈ C.Wk i n, ∀ a < C.nO i k, ∀ σ < C.p.Kc i, ∀ b < C.nO i l,
      ∀ τ < C.p.Kc i, LipB (fun s => |(C.sub i (k, a) σ).conv (C.sub i (l, b) τ) s -
          ∑ x ∈ C.chs i (k, a) σ, ∑ y ∈ C.chs i (l, b) τ, (C.st (i+1) x).conv (C.st (i+1) y) s| +
        ∑ x ∈ C.chs i (k, a) σ, ∑ y ∈ C.chs i (l, b) τ,
          (if C.ad (i+1) x y then 0 else (C.st (i+1) x).conv (C.st (i+1) y) s)) M1 := by
    intro k hk l hl a ha σ hσ b hb τ hτ
    have hk' : n ≤ k + C.I i + 1 := by simp only [Wk, Finset.mem_Icc] at hk; omega
    have hl' : n ≤ l + C.I i + 1 := by simp only [Wk, Finset.mem_Icc] at hl; omega
    have hpair : ∀ x ∈ C.chs i (k, a) σ, ∀ y ∈ C.chs i (l, b) τ,
        LipB ((C.st (i+1) x).conv (C.st (i+1) y)) (2 * C.kap i n) := by
      intro x hx y hy
      obtain ⟨vx, ex, -⟩ := C.chs_child H hσ hx
      obtain ⟨vy, ey, -⟩ := C.chs_child H hτ hy
      refine LipB.conv_le _ _ ?_
      show |C.d (i+1) x * C.d (i+1) y| ≤ _
      rw [abs_of_nonneg (mul_nonneg (C.d_pos H vx).le (C.d_pos H vy).le)]
      exact C.dd_kap H vx vy (Or.inr rfl) (Or.inr rfl) (by rw [ex]; exact hk') (by rw [ey]; exact hl')
    have hsub : LipB ((C.sub i (k, a) σ).conv (C.sub i (l, b) τ)) (2 * C.kap i n) := by
      refine LipB.conv_le _ _ ?_
      have hu : C.vld i (k, a) := ha
      have hv : C.vld i (l, b) := hb
      have e1 : (C.sub i (k, a) σ).ht = C.d i (k, a) := rfl
      have e2 : (C.sub i (l, b) τ).ht = C.d i (l, b) := rfl
      rw [e1, e2, abs_of_nonneg (mul_nonneg (C.d_pos H hu).le (C.d_pos H hv).le)]
      exact C.dd_kap H hu hv (Or.inl rfl) (Or.inl rfl) hk' hl'
    have hdd : LipB (fun s => ∑ x ∈ C.chs i (k, a) σ, ∑ y ∈ C.chs i (l, b) τ,
        (C.st (i+1) x).conv (C.st (i+1) y) s) (V' * (V' * (2 * C.kap i n))) := by
      refine (LipB.sum_card _ (fun x hx => (LipB.sum_card _ (fun y hy => hpair x hx y hy)).mono
        (mul_le_mul_of_nonneg_right (C.card_chs H) (by positivity))) ).mono ?_
      exact mul_le_mul_of_nonneg_right (C.card_chs H) (by positivity)
    have hne : LipB (fun s => ∑ x ∈ C.chs i (k, a) σ, ∑ y ∈ C.chs i (l, b) τ,
        (if C.ad (i+1) x y then 0 else (C.st (i+1) x).conv (C.st (i+1) y) s))
        (V' * (V' * (2 * C.kap i n))) := by
      refine (LipB.sum_card _ (fun x hx => (LipB.sum_card _ (fun y hy =>
        LipB.ite _ ((LipB.const 0).mono (by positivity)) (hpair x hx y hy))).mono
        (mul_le_mul_of_nonneg_right (C.card_chs H) (by positivity))) ).mono ?_
      exact mul_le_mul_of_nonneg_right (C.card_chs H) (by positivity)
    refine (((hsub.sub hdd).abs).add hne).mono (le_of_eq ?_)
    simp only [M1]; ring
  -- sum up
  unfold A2
  have hcard : ((C.Wk i n).card : ℝ) ≤ (C.I i : ℝ) + 2 := by
    have : (C.Wk i n).card ≤ C.I i + 2 := by unfold Wk; rw [Nat.card_Icc]; omega
    exact_mod_cast this
  have hR : ∀ k, ((Finset.range (C.nO i k)).card : ℝ) ≤ (C.cs i).V := fun k => by
    rw [Finset.card_range]; exact_mod_cast C.nO_le H i k
  have hKc : ((Finset.range (C.p.Kc i)).card : ℝ) = C.p.Kc i := by rw [Finset.card_range]
  have hV : (0:ℝ) ≤ (C.cs i).V := Nat.cast_nonneg _
  have hK0 : (0:ℝ) ≤ C.p.Kc i := Nat.cast_nonneg _
  have hkl : ∀ k ∈ C.Wk i n, ∀ l ∈ C.Wk i n, LipB (fun s => if C.inB i k ∧ C.inB i l then
      ∑ a ∈ Finset.range (C.nO i k), ∑ σ ∈ Finset.range (C.p.Kc i),
        ∑ b ∈ Finset.range (C.nO i l), ∑ τ ∈ Finset.range (C.p.Kc i),
          (|(C.sub i (k, a) σ).conv (C.sub i (l, b) τ) s -
            ∑ x ∈ C.chs i (k, a) σ, ∑ y ∈ C.chs i (l, b) τ, (C.st (i+1) x).conv (C.st (i+1) y) s| +
          ∑ x ∈ C.chs i (k, a) σ, ∑ y ∈ C.chs i (l, b) τ,
            (if C.ad (i+1) x y then 0 else (C.st (i+1) x).conv (C.st (i+1) y) s))
      else 0) ((((C.cs i).V : ℝ) * C.p.Kc i) ^ 2 * M1) := by
    intro k hk l hl
    refine LipB.ite _ ?_ ((LipB.const 0).mono (by positivity))
    refine (LipB.sum_card _ (fun a ha => (LipB.sum_card _ (fun σ hσ => (LipB.sum_card _
      (fun b hb => (LipB.sum_card _ (fun τ hτ => hT k hk l hl a (Finset.mem_range.1 ha) σ
        (Finset.mem_range.1 hσ) b (Finset.mem_range.1 hb) τ (Finset.mem_range.1 hτ))).mono
          (by rw [hKc])) ).mono (mul_le_mul_of_nonneg_right (hR l) (by positivity)))).mono
            (by rw [hKc]))).mono ?_
    calc ((Finset.range (C.nO i k)).card : ℝ) * (C.p.Kc i * ((C.cs i).V * (C.p.Kc i * M1)))
        ≤ (C.cs i).V * (C.p.Kc i * ((C.cs i).V * (C.p.Kc i * M1))) :=
          mul_le_mul_of_nonneg_right (hR k) (by positivity)
      _ = _ := by ring
  refine (LipB.sum_card _ (fun k hk => (LipB.sum_card _ (fun l hl => hkl k hk l hl)).mono
    (mul_le_mul_of_nonneg_right hcard (by positivity)))).mono ?_
  calc ((C.Wk i n).card : ℝ) * (((C.I i : ℝ) + 2) * ((((C.cs i).V : ℝ) * C.p.Kc i) ^ 2 * M1))
      ≤ ((C.I i : ℝ) + 2) * (((C.I i : ℝ) + 2) * ((((C.cs i).V : ℝ) * C.p.Kc i) ^ 2 * M1)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

end ACtx
end Asg
end Basis
