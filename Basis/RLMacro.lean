import Basis.StepConv2
import Basis.FinProb

/-! # The macro-pair convolution estimate of layers.md, abstract form (b1). -/

open MeasureTheory

noncomputable section
namespace Basis
namespace RL
open Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Q : ℕ} [NeZero Q]

/-- One macro with `t` random copies of sparse sets. -/
structure Mac (ι : Type) (Q t : ℕ) where
  u : ℝ
  w : ℝ
  d : ℝ
  μ : ZMod Q
  e : Fin t → ι
  S : Fin t → Finset (ZMod Q)

namespace Mac
variable {t : ℕ} (n : ℕ) (A : Mac ι Q t)

def cellH : ℝ := A.d * Q / (n * t)
def cell (α b : ZMod Q) : Step :=
  ⟨A.u + (A.μ * α + b).val * A.w, A.u + (A.μ * α + b).val * A.w + A.w, A.cellH n⟩
def cmac : Step := ⟨A.u, A.u + Q * A.w, A.cellH n⟩
def step : Step := ⟨A.u, A.u + Q * A.w, A.d⟩
def mass : ℝ := A.d * Q * A.w

end Mac

/-- the random sum for a copy pair -/
def Ysum {t : ℕ} (n : ℕ) (A B : Mac ι Q t) (c c' : Fin t) (ω : ι → ZMod Q) (s : ℝ) : ℝ :=
  ∑ α ∈ A.S c, ∑ β ∈ B.S c', (A.cell n α (ω (A.e c))).conv (B.cell n β (ω (B.e c'))) s

lemma sum_zmod_val (f : ℕ → ℝ) : ∑ x : ZMod Q, f x.val = ∑ i ∈ Finset.range Q, f i := by
  apply Finset.sum_nbij (fun x : ZMod Q => x.val)
  · intro x _; simp [ZMod.val_lt]
  · intro x _ y _ h; exact ZMod.val_injective Q h
  · intro i hi
    simp only [Finset.coe_range, Set.mem_Iio] at hi
    exact ⟨(i : ZMod Q), by simp, ZMod.val_cast_of_lt hi⟩
  · intros; rfl

lemma sum_cell_conv {t : ℕ} (n : ℕ) (A : Mac ι Q t) (hw : 0 ≤ A.w) (α : ZMod Q) (g : Step) (s : ℝ) :
    ∑ x : ZMod Q, (A.cell n α x).conv g s = (A.cmac n).conv g s := by
  have h1 : ∑ x : ZMod Q, (A.cell n α x).conv g s =
      ∑ x : ZMod Q, (fun i : ℕ => (⟨A.u + i * A.w, A.u + i * A.w + A.w, A.cellH n⟩ : Step).conv g s)
        (A.μ * α + x).val := rfl
  rw [h1, sum_add_left_eq (fun y : ZMod Q => (fun i : ℕ =>
    (⟨A.u + i * A.w, A.u + i * A.w + A.w, A.cellH n⟩ : Step).conv g s) y.val) (A.μ * α)]
  refine (sum_zmod_val (Q := Q) (fun i : ℕ =>
    (⟨A.u + i * A.w, A.u + i * A.w + A.w, A.cellH n⟩ : Step).conv g s)).trans ?_
  rw [Step.conv_cells _ _ _ hw]
  rfl

lemma avg_two_coord (i1 i2 : ι) (h12 : i1 ≠ i2) (G : ZMod Q → ZMod Q → ℝ) :
    avg (fun ω : ι → ZMod Q => G (ω i1) (ω i2)) = (∑ x, ∑ y, G x y) / ((Q:ℝ) * Q) := by
  have step1 := avg_shift_coord_zmod Q i1 (fun x ω => G x (ω i2)) (fun _ => 0)
    (fun x ω ω' h => by simp only [h i2 (Ne.symm h12)]) (fun _ _ _ => rfl)
  simp only [add_zero] at step1
  rw [step1]
  have step2 := avg_shift_coord_zmod Q i2 (fun y _ => (∑ x, G x y) / Q) (fun _ => 0)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
  simp only [add_zero] at step2
  have e : (fun ω : ι → ZMod Q => (∑ x, G x (ω i2)) / (Q:ℝ)) =
      (fun ω => (fun y (_ : ι → ZMod Q) => (∑ x, G x y) / (Q:ℝ)) (ω i2) ω) := rfl
  rw [e, step2, avg_const, ← Finset.sum_div, Finset.sum_comm, div_div]

lemma cmac_conv {t : ℕ} (n : ℕ) (A B : Mac ι Q t) (s : ℝ) :
    (A.cmac n).conv (B.cmac n) s = (Q / (n * t)) ^ 2 * (A.step.conv B.step s) := by
  unfold Mac.cmac Mac.step Mac.cellH Step.conv
  dsimp only
  ring

/-- **Expectation identity.** -/
theorem avg_Ysum {t : ℕ} (n : ℕ) (hn : 0 < n) (ht : 0 < t) (A B : Mac ι Q t)
    (hA : 0 ≤ A.w) (hB : 0 ≤ B.w) (hcA : ∀ c, (A.S c).card = n) (hcB : ∀ c, (B.S c).card = n)
    (c c' : Fin t) (hne : A.e c ≠ B.e c') (s : ℝ) :
    avg (fun ω => Ysum n A B c c' ω s) = A.step.conv B.step s / (t:ℝ) ^ 2 := by
  unfold Ysum
  rw [avg_two_coord (A.e c) (B.e c') hne
    (fun x y => ∑ α ∈ A.S c, ∑ β ∈ B.S c', (A.cell n α x).conv (B.cell n β y) s)]
  have key : ∑ x : ZMod Q, ∑ y : ZMod Q, ∑ α ∈ A.S c, ∑ β ∈ B.S c',
      (A.cell n α x).conv (B.cell n β y) s = (n:ℝ) * n * (A.cmac n).conv (B.cmac n) s := by
    have hab : ∀ α β, ∑ x : ZMod Q, ∑ y : ZMod Q, (A.cell n α x).conv (B.cell n β y) s =
        (A.cmac n).conv (B.cmac n) s := by
      intro α β
      have h1 : ∀ x, ∑ y : ZMod Q, (A.cell n α x).conv (B.cell n β y) s =
          (A.cell n α x).conv (B.cmac n) s := by
        intro x
        simp_rw [Step.conv_comm (A.cell n α x)]
        rw [sum_cell_conv n B hB β]
      simp_rw [h1]
      exact sum_cell_conv n A hA α _ s
    calc ∑ x : ZMod Q, ∑ y : ZMod Q, ∑ α ∈ A.S c, ∑ β ∈ B.S c',
          (A.cell n α x).conv (B.cell n β y) s
        = ∑ x : ZMod Q, ∑ α ∈ A.S c, ∑ y : ZMod Q, ∑ β ∈ B.S c',
          (A.cell n α x).conv (B.cell n β y) s :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x : ZMod Q, ∑ α ∈ A.S c, ∑ β ∈ B.S c', ∑ y : ZMod Q,
          (A.cell n α x).conv (B.cell n β y) s :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = ∑ α ∈ A.S c, ∑ x : ZMod Q, ∑ β ∈ B.S c', ∑ y : ZMod Q,
          (A.cell n α x).conv (B.cell n β y) s := Finset.sum_comm
      _ = ∑ α ∈ A.S c, ∑ β ∈ B.S c', ∑ x : ZMod Q, ∑ y : ZMod Q,
          (A.cell n α x).conv (B.cell n β y) s :=
          Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = ∑ α ∈ A.S c, ∑ β ∈ B.S c', (A.cmac n).conv (B.cmac n) s := by simp_rw [hab]
      _ = (n:ℝ) * n * (A.cmac n).conv (B.cmac n) s := by
          simp [Finset.sum_const, hcA, hcB, nsmul_eq_mul]; ring
  rw [key, cmac_conv]
  have hQ : (0:ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  field_simp

/-- retained pair: unique representation of the sum in `S × S'`. -/
def Ret (S S' : Finset (ZMod Q)) (α β : ZMod Q) : Prop :=
  ∀ α' ∈ S, ∀ β' ∈ S', α' + β' = α + β → α' = α ∧ β' = β

def Yret {t : ℕ} (n : ℕ) (A B : Mac ι Q t) (c c' : Fin t) (ω : ι → ZMod Q) (s : ℝ) : ℝ :=
  ∑ p ∈ (A.S c ×ˢ B.S c').filter (fun p => Ret (A.S c) (B.S c') p.1 p.2),
    (A.cell n p.1 (ω (A.e c))).conv (B.cell n p.2 (ω (B.e c'))) s

def Ynon {t : ℕ} (n : ℕ) (A B : Mac ι Q t) (c c' : Fin t) (ω : ι → ZMod Q) (s : ℝ) : ℝ :=
  ∑ p ∈ (A.S c ×ˢ B.S c').filter (fun p => ¬ Ret (A.S c) (B.S c') p.1 p.2),
    (A.cell n p.1 (ω (A.e c))).conv (B.cell n p.2 (ω (B.e c'))) s

lemma Ysum_eq {t : ℕ} (n : ℕ) (A B : Mac ι Q t) (c c' : Fin t) (ω : ι → ZMod Q) (s : ℝ) :
    Ysum n A B c c' ω s = Yret n A B c c' ω s + Ynon n A B c c' ω s := by
  unfold Ysum Yret Ynon
  rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_product]

lemma cell_lo_lt {t : ℕ} (n : ℕ) (A : Mac ι Q t) (hw : 0 < A.w) (α b : ZMod Q) :
    (A.cell n α b).lo ≤ (A.cell n α b).hi := by
  unfold Mac.cell; dsimp only; linarith

lemma cell_conv_le {t : ℕ} (n : ℕ) (A B : Mac ι Q t) (hA : 0 < A.w) (hB : 0 < B.w) (hwB : B.w ≤ A.w)
    (h0A : 0 ≤ A.cellH n) (h0B : 0 ≤ B.cellH n) (α β x y : ZMod Q) (s : ℝ) :
    |(A.cell n α x).conv (B.cell n β y) s| ≤ A.cellH n * B.cellH n * B.w := by
  have := Step.conv_le (A.cell n α x) (B.cell n β y) (cell_lo_lt n A hA α x) (cell_lo_lt n B hB β y) s
  refine this.trans ?_
  unfold Mac.cell; dsimp only
  rw [abs_of_nonneg (mul_nonneg h0A h0B)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg h0A h0B)
  simp only [add_sub_cancel_left]
  exact min_le_right _ _

/-- **Pointwise bound** for the retained part. -/
theorem Yret_le {t : ℕ} (n : ℕ) (A B : Mac ι Q t) (r : ℕ) (hB : 0 < B.w) (hw : A.w = 3 ^ r * B.w)
    (Z : ℤ) (hZ : A.u + B.u = B.w * Z) (hμ : 3 ^ r * A.μ = B.μ) (hu : IsUnit B.μ)
    (h0A : 0 ≤ A.cellH n) (h0B : 0 ≤ B.cellH n) (c c' : Fin t) (ω : ι → ZMod Q) (s : ℝ) :
    |Yret n A B c c' ω s| ≤ ((3:ℝ) ^ r + 1) * (A.cellH n * B.cellH n * B.w) := by
  have h3r : (1:ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
  have hA : 0 < A.w := by rw [hw]; positivity
  have hwB : B.w ≤ A.w := by rw [hw]; nlinarith
  set P := (A.S c ×ˢ B.S c').filter (fun p => Ret (A.S c) (B.S c') p.1 p.2)
  set F : ZMod Q × ZMod Q → ℝ := fun p =>
    (A.cell n p.1 (ω (A.e c))).conv (B.cell n p.2 (ω (B.e c'))) s
  set T := P.filter (fun p => F p ≠ 0)
  have hsplit : Yret n A B c c' ω s = ∑ p ∈ T, F p := by
    unfold Yret
    rw [Finset.sum_filter_ne_zero]
  -- integer coordinate
  set N : ZMod Q × ZMod Q → ℤ := fun p =>
    Z + 3 ^ r * ((A.μ * p.1 + ω (A.e c)).val : ℤ) + ((B.μ * p.2 + ω (B.e c')).val : ℤ)
  have hlo : ∀ p, (A.cell n p.1 (ω (A.e c))).lo + (B.cell n p.2 (ω (B.e c'))).lo = B.w * N p := by
    intro p; simp only [Mac.cell, N]; push_cast; rw [hw]; linear_combination hZ
  have hhi : ∀ p, (A.cell n p.1 (ω (A.e c))).hi + (B.cell n p.2 (ω (B.e c'))).hi =
      B.w * (N p + 3 ^ r + 1) := by
    intro p; simp only [Mac.cell, N]; push_cast; rw [hw]; linear_combination hZ
  set m : ℤ := 3 ^ r + 1
  set x : ℝ := s / B.w
  have hmem : ∀ p ∈ T, N p ∈ Finset.Ioo ⌊x - m⌋ ⌈x⌉ := by
    intro p hp
    have hF := (Finset.mem_filter.1 hp).2
    have h1 : B.w * N p < s := by
      by_contra hc; push_neg at hc
      exact hF (Step.conv_eq_zero_of_not_mem _ _ (Or.inl (by rw [hlo p]; exact hc)))
    have h2 : s < B.w * (N p + 3 ^ r + 1) := by
      by_contra hc; push_neg at hc
      exact hF (Step.conv_eq_zero_of_not_mem _ _ (Or.inr (by rw [hhi p]; exact hc)))
    rw [Finset.mem_Ioo]
    constructor
    · have : x - m < N p := by
        simp only [x, m]; push_cast
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hB]; linarith
      exact Int.floor_lt.2 this
    · have : (N p : ℝ) < x := by simp only [x]; rw [lt_div_iff₀ hB]; linarith
      exact Int.lt_ceil.2 this
  have hinj : Set.InjOn N T := by
    intro p hp q hq hpq
    have hpP := (Finset.mem_filter.1 hp).1
    have hqP := (Finset.mem_filter.1 hq).1
    have hp' := Finset.mem_filter.1 hpP
    have hq' := Finset.mem_filter.1 hqP
    have hc := congrArg (fun z : ℤ => (z : ZMod Q)) hpq
    simp only [N, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      ZMod.natCast_zmod_val, Int.cast_ofNat] at hc
    have hsum : B.μ * (p.1 + p.2) = B.μ * (q.1 + q.2) := by
      have : B.μ * (p.1 + p.2) - B.μ * (q.1 + q.2) = 3 ^ r * A.μ * (p.1 + p.2) - 3 ^ r * A.μ * (q.1 + q.2) := by
        rw [hμ]
      rw [← hμ] at hc
      rw [← sub_eq_zero, this]; linear_combination hc
    have hsum' := hu.mul_left_cancel hsum
    obtain ⟨e1, e2⟩ := hp'.2 q.1 (Finset.mem_product.1 hq'.1).1 q.2 (Finset.mem_product.1 hq'.1).2
      hsum'.symm
    exact Prod.ext e1.symm e2.symm
  have hcard : (T.card : ℝ) ≤ 3 ^ r + 1 := by
    have h1 := Finset.card_le_card_of_injOn N hmem hinj
    rw [Int.card_Ioo] at h1
    have h2 : (⌈x⌉ - ⌊x - m⌋ - 1 : ℤ) ≤ m := by
      have a1 := Int.ceil_lt_add_one x
      have a2 := Int.lt_floor_add_one (x - m)
      have : ((⌈x⌉ - ⌊x - m⌋ - 1 : ℤ) : ℝ) < m + 1 := by push_cast; linarith
      have : (⌈x⌉ - ⌊x - m⌋ - 1 : ℤ) < m + 1 := by exact_mod_cast this
      omega
    have h3 : (T.card : ℤ) ≤ m := by
      have h4 : ((⌈x⌉ - ⌊x - m⌋ - 1).toNat : ℤ) ≤ m := by
        rcases le_or_gt 0 (⌈x⌉ - ⌊x - m⌋ - 1) with h | h
        · rw [Int.toNat_of_nonneg h]; exact h2
        · rw [Int.toNat_of_nonpos h.le]; simp only [m]; positivity
      have : (T.card : ℤ) ≤ ((⌈x⌉ - ⌊x - m⌋ - 1).toNat : ℤ) := by exact_mod_cast h1
      omega
    have : ((T.card : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h3
    simpa [m] using this
  rw [hsplit]
  calc |∑ p ∈ T, F p| ≤ ∑ p ∈ T, |F p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ T, A.cellH n * B.cellH n * B.w :=
        Finset.sum_le_sum fun p _ => cell_conv_le n A B hA hB hwB h0A h0B _ _ _ _ s
    _ = T.card * (A.cellH n * B.cellH n * B.w) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)

section Integrals
variable {t : ℕ} (n : ℕ) (A B : Mac ι Q t)

lemma int_sum_conv {α : Type*} (P : Finset α) (f g : α → Step) :
    Integrable (fun s => ∑ p ∈ P, (f p).conv (g p) s) :=
  integrable_finsetSum P fun p _ => Step.conv_integrable _ _

lemma integral_sum_conv {α : Type*} (P : Finset α) (f g : α → Step)
    (hf : ∀ p, (f p).lo ≤ (f p).hi) (hg : ∀ p, (g p).lo ≤ (g p).hi) :
    ∫ s, ∑ p ∈ P, (f p).conv (g p) s = ∑ p ∈ P, (f p).mass * (g p).mass := by
  rw [integral_finset_sum P fun p _ => Step.conv_integrable _ _]
  exact Finset.sum_congr rfl fun p _ => Step.integral_conv _ _ (hf p) (hg p)

lemma avg_integral_swap {Ω : Type*} [Fintype Ω] [Nonempty Ω] (g : Ω → ℝ → ℝ)
    (hg : ∀ ω, Integrable (g ω)) : avg (fun ω => ∫ s, g ω s) = ∫ s, avg (fun ω => g ω s) := by
  unfold avg
  rw [integral_div, integral_finset_sum _ fun ω _ => hg ω]

lemma integrable_avg {Ω : Type*} [Fintype Ω] [Nonempty Ω] (g : Ω → ℝ → ℝ)
    (hg : ∀ ω, Integrable (g ω)) : Integrable (fun s => avg (fun ω => g ω s)) := by
  unfold avg
  exact (integrable_finsetSum _ fun ω _ => hg ω).div_const _

lemma cell_mass (α b : ZMod Q) : (A.cell n α b).mass = A.cellH n * A.w := by
  unfold Mac.cell Step.mass; dsimp only; ring

lemma Yfilter_integral (hA : 0 < A.w) (hB : 0 < B.w) (c c' : Fin t) (ω : ι → ZMod Q)
    (P : Finset (ZMod Q × ZMod Q)) :
    ∫ s, ∑ p ∈ P, (A.cell n p.1 (ω (A.e c))).conv (B.cell n p.2 (ω (B.e c'))) s =
      P.card * (A.cellH n * A.w * (B.cellH n * B.w)) := by
  rw [integral_sum_conv P (fun p => A.cell n p.1 (ω (A.e c))) (fun p => B.cell n p.2 (ω (B.e c')))
    (fun p => cell_lo_lt n A hA _ _) (fun p => cell_lo_lt n B hB _ _)]
  simp only [cell_mass, Finset.sum_const, nsmul_eq_mul]

lemma Ysum_as_filter (c c' : Fin t) (ω : ι → ZMod Q) (s : ℝ) :
    Ysum n A B c c' ω s = ∑ p ∈ A.S c ×ˢ B.S c',
      (A.cell n p.1 (ω (A.e c))).conv (B.cell n p.2 (ω (B.e c'))) s := by
  unfold Ysum; rw [Finset.sum_product]

lemma Ysum_integrable (c c' : Fin t) (ω : ι → ZMod Q) : Integrable (Ysum n A B c c' ω) := by
  have : Ysum n A B c c' ω = fun s => ∑ p ∈ A.S c ×ˢ B.S c',
      (A.cell n p.1 (ω (A.e c))).conv (B.cell n p.2 (ω (B.e c'))) s := by
    funext s; exact Ysum_as_filter n A B c c' ω s
  rw [this]; exact int_sum_conv _ _ _

lemma Yret_integrable (c c' : Fin t) (ω : ι → ZMod Q) : Integrable (Yret n A B c c' ω) :=
  int_sum_conv _ _ _

lemma Ynon_integrable (c c' : Fin t) (ω : ι → ZMod Q) : Integrable (Ynon n A B c c' ω) :=
  int_sum_conv _ _ _

lemma cell_conv_nonneg (h0A : 0 ≤ A.cellH n) (h0B : 0 ≤ B.cellH n) (α β x y : ZMod Q) (s : ℝ) :
    0 ≤ (A.cell n α x).conv (B.cell n β y) s := Step.conv_nonneg h0A h0B s

lemma cell_support (hA : 0 < A.w) (α b : ZMod Q) :
    A.u ≤ (A.cell n α b).lo ∧ (A.cell n α b).hi ≤ A.u + Q * A.w := by
  unfold Mac.cell; dsimp only
  have h1 : ((A.μ * α + b).val : ℝ) + 1 ≤ Q := by exact_mod_cast ZMod.val_lt (A.μ * α + b)
  constructor
  · have : (0:ℝ) ≤ (A.μ * α + b).val * A.w := by positivity
    linarith
  · nlinarith

lemma cell_conv_zero_out (hA : 0 < A.w) (hB : 0 < B.w) (α β x y : ZMod Q) (s : ℝ)
    (hs : s < A.u + B.u ∨ A.u + B.u + Q * (A.w + B.w) < s) :
    (A.cell n α x).conv (B.cell n β y) s = 0 := by
  apply Step.conv_eq_zero_of_not_mem
  have h1 := cell_support n A hA α x
  have h2 := cell_support n B hB β y
  rcases hs with hs | hs
  · left; linarith
  · right; linarith

end Integrals

lemma card_filter_eq_le {t : ℕ} (e : Fin t → ι) (he : Function.Injective e) (x : ι) :
    ((Finset.univ : Finset (Fin t)).filter (fun c => e c = x)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter] at ha hb
  exact he (ha.2.trans hb.2.symm)

lemma dep_count {t : ℕ} (eA eB : Fin t → ι) (heA : Function.Injective eA)
    (heB : Function.Injective eB) (O : Finset (Fin t × Fin t)) :
    ((O ×ˢ O).filter (fun q => ¬ Disjoint ({eA q.1.1, eB q.1.2} : Finset ι)
      {eA q.2.1, eB q.2.2})).card ≤ 4 * t ^ 3 := by
  have hrow : ∀ p : Fin t × Fin t, ((Finset.univ : Finset (Fin t × Fin t)).filter
      (fun q => ¬ Disjoint ({eA p.1, eB p.2} : Finset ι) {eA q.1, eB q.2})).card ≤ 4 * t := by
    intro p
    have hsub : (Finset.univ : Finset (Fin t × Fin t)).filter
        (fun q => ¬ Disjoint ({eA p.1, eB p.2} : Finset ι) {eA q.1, eB q.2}) ⊆
        ((Finset.univ.filter (fun c => eA c = eA p.1)) ×ˢ Finset.univ ∪
         (Finset.univ.filter (fun c => eA c = eB p.2)) ×ˢ Finset.univ) ∪
        (Finset.univ ×ˢ (Finset.univ.filter (fun c => eB c = eA p.1)) ∪
         Finset.univ ×ˢ (Finset.univ.filter (fun c => eB c = eB p.2))) := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_insert_left,
        Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton, not_and_or,
        not_not] at hq
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
        true_and, and_true]
      rcases hq with (h | h) | (h | h) <;> tauto
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := card_filter_eq_le eA heA
    have h2 := card_filter_eq_le eB heB
    have := Finset.card_union_le ((Finset.univ.filter (fun c => eA c = eA p.1)) ×ˢ
      (Finset.univ : Finset (Fin t))) ((Finset.univ.filter (fun c => eA c = eB p.2)) ×ˢ Finset.univ)
    have := Finset.card_union_le ((Finset.univ : Finset (Fin t)) ×ˢ
      (Finset.univ.filter (fun c => eB c = eA p.1))) (Finset.univ ×ˢ
        (Finset.univ.filter (fun c => eB c = eB p.2)))
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin] at *
    have := h1 (eA p.1); have := h1 (eB p.2); have := h2 (eA p.1); have := h2 (eB p.2)
    nlinarith
  calc ((O ×ˢ O).filter (fun q => ¬ Disjoint ({eA q.1.1, eB q.1.2} : Finset ι)
        {eA q.2.1, eB q.2.2})).card
      ≤ ((Finset.univ ×ˢ Finset.univ : Finset ((Fin t × Fin t) × (Fin t × Fin t))).filter
        (fun q => ¬ Disjoint ({eA q.1.1, eB q.1.2} : Finset ι) {eA q.2.1, eB q.2.2})).card := by
        apply Finset.card_le_card
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq ⊢
        exact hq.2
    _ = ∑ p : Fin t × Fin t, ((Finset.univ : Finset (Fin t × Fin t)).filter
        (fun q => ¬ Disjoint ({eA p.1, eB p.2} : Finset ι) {eA q.1, eB q.2})).card := by
        rw [Finset.card_filter, Finset.sum_product]
        exact Finset.sum_congr rfl fun p _ => (Finset.card_filter _ _).symm
    _ ≤ ∑ _p : Fin t × Fin t, 4 * t := Finset.sum_le_sum fun p _ => hrow p
    _ = 4 * t ^ 3 := by simp [Finset.card_univ]; ring

lemma macro_arith {Q t : ℕ} (n r : ℕ) (ht' : (0:ℝ) < t) (hn' : (0:ℝ) < n) (hQ : (0:ℝ) < Q)
    (wA wB dA dB : ℝ) (hdA : 0 ≤ dA) (hdB : 0 ≤ dB) (hBw : 0 < wB) (hw : wA = 3 ^ r * wB)
    (hQn : (Q:ℝ) ≤ 2 * n ^ 2) :
    (Q * (wA + wB)) * (4 * (((3:ℝ) ^ r + 1) * (dA * Q / (n * t) * (dB * Q / (n * t)) * wB)) *
      (t * √t)) ≤ 16 * (3 ^ r + 1) / √t * (dA * Q * wA * (dB * Q * wB)) := by
  have h3r : (1:ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
  have hst : 0 < √(t:ℝ) := Real.sqrt_pos.2 ht'
  have hsq : √(t:ℝ) * √(t:ℝ) = t := Real.mul_self_sqrt ht'.le
  have hwAB : wA + wB ≤ 2 * wA := by rw [hw]; nlinarith
  generalize hA'def : dA * Q / (n * t) = hA'
  generalize hB'def : dB * Q / (n * t) = hB'
  have hA0 : 0 ≤ hA' := by rw [← hA'def]; positivity
  have hB0 : 0 ≤ hB' := by rw [← hB'def]; positivity
  have hAB' : hA' * hB' * (n:ℝ) ^ 2 * (t:ℝ) ^ 2 = dA * dB * Q ^ 2 := by
    rw [← hA'def, ← hB'def]; field_simp
  rw [div_mul_eq_mul_div, le_div_iff₀ hst]
  have lhs : Q * (wA + wB) * (4 * ((3 ^ r + 1) * (hA' * hB' * wB)) * (t * √t)) * √t =
      4 * (3 ^ r + 1) * (wA + wB) * wB * Q * (hA' * hB' * (t:ℝ) ^ 2) := by
    have : (t:ℝ) * √t * √t = t ^ 2 := by rw [mul_assoc, hsq]; ring
    calc _ = 4 * (3 ^ r + 1) * (wA + wB) * wB * Q * (hA' * hB') * ((t:ℝ) * √t * √t) := by ring
      _ = _ := by rw [this]; ring
  rw [lhs]
  have h2 : hA' * hB' * (t:ℝ) ^ 2 * Q ≤ 2 * (dA * dB * Q ^ 2) := by
    have h0 : 0 ≤ hA' * hB' * (t:ℝ) ^ 2 := by positivity
    calc hA' * hB' * (t:ℝ) ^ 2 * Q ≤ hA' * hB' * (t:ℝ) ^ 2 * (2 * n ^ 2) :=
          mul_le_mul_of_nonneg_left hQn h0
      _ = 2 * (hA' * hB' * (n:ℝ) ^ 2 * (t:ℝ) ^ 2) := by ring
      _ = 2 * (dA * dB * Q ^ 2) := by rw [hAB']
  have h3 : 0 ≤ 4 * ((3:ℝ) ^ r + 1) * wB := by positivity
  have h4 : 0 ≤ hA' * hB' * (t:ℝ) ^ 2 * Q := by positivity
  have hwA : 0 ≤ wA := by rw [hw]; positivity
  calc 4 * (3 ^ r + 1) * (wA + wB) * wB * Q * (hA' * hB' * (t:ℝ) ^ 2)
      = (4 * (3 ^ r + 1) * wB) * ((wA + wB) * (hA' * hB' * (t:ℝ) ^ 2 * Q)) := by ring
    _ ≤ (4 * (3 ^ r + 1) * wB) * ((2 * wA) * (2 * (dA * dB * Q ^ 2))) := by
        apply mul_le_mul_of_nonneg_left _ h3
        exact mul_le_mul hwAB h2 h4 (by positivity)
    _ = 16 * (3 ^ r + 1) * (dA * Q * wA * (dB * Q * wB)) := by ring

/-- **Macro-pair estimate** (layers.md, "Convolutions"). -/
theorem macro_pair {t : ℕ} (n r : ℕ) (hn : 0 < n) (ht : 0 < t) (A B : Mac ι Q t)
    (hBw : 0 < B.w) (hw : A.w = 3 ^ r * B.w) (Z : ℤ) (hZ : A.u + B.u = B.w * Z)
    (hμ : 3 ^ r * A.μ = B.μ) (hu : IsUnit B.μ) (hdA : 0 ≤ A.d) (hdB : 0 ≤ B.d)
    (hcA : ∀ c, (A.S c).card = n) (hcB : ∀ c, (B.S c).card = n) (hQn : (Q:ℝ) ≤ 2 * n ^ 2)
    (heA : Function.Injective A.e) (heB : Function.Injective B.e) (ε : ℝ) (hε : 0 ≤ ε)
    (hnon : ∀ c c', A.e c ≠ B.e c' →
      (((A.S c ×ˢ B.S c').filter (fun p => ¬ Ret (A.S c) (B.S c') p.1 p.2)).card : ℝ) ≤ ε * n ^ 2) :
    avg (fun ω : ι → ZMod Q => ∫ s, |A.step.conv B.step s - ∑ c, ∑ c', Ysum n A B c c' ω s|) ≤
      (2 / t + 2 * ε + 16 * (3 ^ r + 1) / √t) * (A.mass * B.mass) := by
  have h3r : (1:ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
  have hAw : 0 < A.w := by rw [hw]; positivity
  have hQ : (0:ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have h0A : 0 ≤ A.cellH n := by unfold Mac.cellH; positivity
  have h0B : 0 ≤ B.cellH n := by unfold Mac.cellH; positivity
  set W : ℝ → ℝ := fun s => A.step.conv B.step s with hW
  set D := (Finset.univ ×ˢ Finset.univ : Finset (Fin t × Fin t)).filter (fun p => A.e p.1 = B.e p.2)
  set O := (Finset.univ ×ˢ Finset.univ : Finset (Fin t × Fin t)).filter (fun p => ¬ A.e p.1 = B.e p.2)
  set a : Fin t × Fin t → ℝ → ℝ := fun p s => avg (fun ω => Yret n A B p.1 p.2 ω s)
  set b : Fin t × Fin t → ℝ → ℝ := fun p s => avg (fun ω => Ynon n A B p.1 p.2 ω s)
  set mc : ℝ := A.cellH n * A.w * (B.cellH n * B.w) with hmc
  have hmc_eq : (n:ℝ) ^ 2 * mc = A.mass * B.mass / (t:ℝ) ^ 2 := by
    simp only [hmc, Mac.cellH, Mac.mass]; field_simp
  have hmc0 : 0 ≤ mc := by positivity
  have hDcard : (D.card : ℝ) ≤ t := by
    have : D.card ≤ t := by
      calc D.card = ∑ c' : Fin t, ((Finset.univ : Finset (Fin t)).filter
            (fun c => A.e c = B.e c')).card := by
            rw [Finset.card_filter, Finset.sum_product_right]
            exact Finset.sum_congr rfl fun c' _ => (Finset.card_filter _ _).symm
        _ ≤ ∑ _c' : Fin t, 1 := Finset.sum_le_sum fun c' _ => card_filter_eq_le A.e heA _
        _ = t := by simp
    exact_mod_cast this
  have hOcard : (O.card : ℝ) ≤ (t:ℝ) ^ 2 := by
    have : O.card ≤ t ^ 2 := by
      calc O.card ≤ (Finset.univ ×ˢ Finset.univ : Finset (Fin t × Fin t)).card :=
            Finset.card_filter_le _ _
        _ = t ^ 2 := by simp [sq]
    exact_mod_cast this
  have hDO : (D.card : ℝ) + O.card = (t:ℝ) ^ 2 := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ ×ˢ Finset.univ : Finset (Fin t × Fin t)))
      (fun p : Fin t × Fin t => A.e p.1 = B.e p.2)
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin] at this
    rw [sq]; exact_mod_cast this
  have hab : ∀ p ∈ O, ∀ s, a p s + b p s = W s / (t:ℝ) ^ 2 := by
    intro p hp s
    have hne : A.e p.1 ≠ B.e p.2 := (Finset.mem_filter.1 hp).2
    simp only [a, b, W]
    rw [← avg_add' (fun ω => Yret n A B p.1 p.2 ω s) (fun ω => Ynon n A B p.1 p.2 ω s)]
    simp_rw [← Ysum_eq]
    exact avg_Ysum n hn ht A B hAw.le hBw.le hcA hcB p.1 p.2 hne s
  -- pointwise identity
  have hid : ∀ ω s, W s - ∑ c, ∑ c', Ysum n A B c c' ω s =
      (D.card / (t:ℝ) ^ 2) * W s - ∑ p ∈ D, Ysum n A B p.1 p.2 ω s +
      ∑ p ∈ O, (b p s - Ynon n A B p.1 p.2 ω s) -
      ∑ p ∈ O, (Yret n A B p.1 p.2 ω s - a p s) := by
    intro ω s
    have e1 : ∑ c, ∑ c', Ysum n A B c c' ω s =
        ∑ p ∈ D, Ysum n A B p.1 p.2 ω s + ∑ p ∈ O, Ysum n A B p.1 p.2 ω s := by
      rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_product]
    have e2 : ∑ p ∈ O, (a p s + b p s) = O.card * (W s / (t:ℝ) ^ 2) := by
      rw [Finset.sum_congr rfl fun p hp => hab p hp s, Finset.sum_const, nsmul_eq_mul]
    have e3 : ∑ p ∈ O, Ysum n A B p.1 p.2 ω s =
        ∑ p ∈ O, Yret n A B p.1 p.2 ω s + ∑ p ∈ O, Ynon n A B p.1 p.2 ω s := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p _ => Ysum_eq n A B _ _ ω s
    rw [e1, e3, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    rw [Finset.sum_add_distrib] at e2
    have : W s = (D.card / (t:ℝ) ^ 2) * W s + O.card * (W s / (t:ℝ) ^ 2) := by
      field_simp; linear_combination (W s) * hDO.symm
    linarith
  -- nonnegativity facts
  have hYs0 : ∀ (p : Fin t × Fin t) ω s, 0 ≤ Ysum n A B p.1 p.2 ω s := fun p ω s => by
    rw [Ysum_as_filter]; exact Finset.sum_nonneg fun q _ => cell_conv_nonneg n A B h0A h0B _ _ _ _ s
  have hYn0 : ∀ (p : Fin t × Fin t) ω s, 0 ≤ Ynon n A B p.1 p.2 ω s := fun p ω s =>
    Finset.sum_nonneg fun q _ => cell_conv_nonneg n A B h0A h0B _ _ _ _ s
  have hb0 : ∀ (p : Fin t × Fin t) s, 0 ≤ b p s := fun p s => avg_nonneg fun ω => hYn0 p ω s
  have hW0 : ∀ s, 0 ≤ W s := fun s => Step.conv_nonneg hdA hdB s
  -- the Z function
  set Zf : ℝ → ℝ := fun s => avg (fun ω => |∑ p ∈ O, (Yret n A B p.1 p.2 ω s - a p s)|)
  -- pointwise bound on the average error
  set hb : ℝ → ℝ := fun s => (D.card / (t:ℝ) ^ 2) * W s +
      ∑ p ∈ D, avg (fun ω => Ysum n A B p.1 p.2 ω s) + 2 * ∑ p ∈ O, b p s + Zf s
  have hpt : ∀ s, avg (fun ω => |W s - ∑ c, ∑ c', Ysum n A B c c' ω s|) ≤ hb s := by
    intro s
    have : ∀ ω, |W s - ∑ c, ∑ c', Ysum n A B c c' ω s| ≤
        (D.card / (t:ℝ) ^ 2) * W s + ∑ p ∈ D, Ysum n A B p.1 p.2 ω s +
        (∑ p ∈ O, b p s + ∑ p ∈ O, Ynon n A B p.1 p.2 ω s) +
        |∑ p ∈ O, (Yret n A B p.1 p.2 ω s - a p s)| := by
      intro ω
      rw [hid ω s]
      have h1 : |∑ p ∈ O, (b p s - Ynon n A B p.1 p.2 ω s)| ≤
          ∑ p ∈ O, b p s + ∑ p ∈ O, Ynon n A B p.1 p.2 ω s := by
        rw [Finset.sum_sub_distrib]
        have := Finset.sum_nonneg fun p (_ : p ∈ O) => hb0 p s
        have := Finset.sum_nonneg fun p (_ : p ∈ O) => hYn0 p ω s
        rw [abs_le]; constructor <;> linarith
      have h2 : 0 ≤ (D.card / (t:ℝ) ^ 2) * W s := mul_nonneg (by positivity) (hW0 s)
      have h3 : 0 ≤ ∑ p ∈ D, Ysum n A B p.1 p.2 ω s := Finset.sum_nonneg fun p _ => hYs0 p ω s
      calc _ ≤ |(D.card / (t:ℝ) ^ 2) * W s - ∑ p ∈ D, Ysum n A B p.1 p.2 ω s +
            ∑ p ∈ O, (b p s - Ynon n A B p.1 p.2 ω s)| +
            |∑ p ∈ O, (Yret n A B p.1 p.2 ω s - a p s)| := abs_sub _ _
        _ ≤ |(D.card / (t:ℝ) ^ 2) * W s - ∑ p ∈ D, Ysum n A B p.1 p.2 ω s| +
            |∑ p ∈ O, (b p s - Ynon n A B p.1 p.2 ω s)| +
            |∑ p ∈ O, (Yret n A B p.1 p.2 ω s - a p s)| := by gcongr; exact abs_add_le _ _
        _ ≤ _ := by
            gcongr
            rw [abs_le]; constructor <;> linarith
    calc avg (fun ω => |W s - ∑ c, ∑ c', Ysum n A B c c' ω s|)
        ≤ avg (fun ω => (D.card / (t:ℝ) ^ 2) * W s + ∑ p ∈ D, Ysum n A B p.1 p.2 ω s +
          (∑ p ∈ O, b p s + ∑ p ∈ O, Ynon n A B p.1 p.2 ω s) +
          |∑ p ∈ O, (Yret n A B p.1 p.2 ω s - a p s)|) := avg_mono this
      _ = hb s := by
          simp only [hb, Zf]
          rw [avg_add', avg_add', avg_add', avg_const, avg_add', avg_const, avg_sum, avg_sum]
          simp only [b]; ring
  -- integrability
  have hWi : Integrable W := Step.conv_integrable _ _
  have hYsi : ∀ (p : Fin t × Fin t) ω, Integrable (Ysum n A B p.1 p.2 ω) :=
    fun p ω => Ysum_integrable n A B _ _ ω
  have hEi : ∀ ω, Integrable (fun s => |W s - ∑ c, ∑ c', Ysum n A B c c' ω s|) := by
    intro ω
    refine (hWi.sub ?_).abs
    exact integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun c' _ =>
      Ysum_integrable n A B c c' ω
  have hai : ∀ p : Fin t × Fin t, Integrable (a p) := fun p =>
    integrable_avg _ fun ω => Yret_integrable n A B _ _ ω
  have hbi : ∀ p : Fin t × Fin t, Integrable (b p) := fun p =>
    integrable_avg _ fun ω => Ynon_integrable n A B _ _ ω
  have hZi : Integrable Zf := by
    apply integrable_avg
    intro ω
    exact (integrable_finsetSum _ fun p _ => (Yret_integrable n A B _ _ ω).sub (hai p)).abs
  have hAYi : ∀ p : Fin t × Fin t, Integrable (fun s => avg (fun ω => Ysum n A B p.1 p.2 ω s)) :=
    fun p => integrable_avg _ fun ω => hYsi p ω
  have hbsi : Integrable hb := by
    refine ((((hWi.const_mul _).add (integrable_finsetSum _ fun p _ => hAYi p)).add
      ((integrable_finsetSum _ fun p _ => hbi p).const_mul 2)).add hZi)
  -- integrals of the pieces
  have hIW : ∫ s, W s = A.mass * B.mass := by
    simp only [W]; rw [Step.integral_conv _ _ (by unfold Mac.step; dsimp only; nlinarith)
      (by unfold Mac.step; dsimp only; nlinarith)]
    unfold Step.mass Mac.step Mac.mass; dsimp only; ring
  have hIY : ∀ p : Fin t × Fin t, ∫ s, avg (fun ω => Ysum n A B p.1 p.2 ω s) =
      A.mass * B.mass / (t:ℝ) ^ 2 := by
    intro p
    rw [← avg_integral_swap _ fun ω => hYsi p ω]
    have : ∀ ω, ∫ s, Ysum n A B p.1 p.2 ω s = (n:ℝ) ^ 2 * mc := by
      intro ω
      have e : (fun s => Ysum n A B p.1 p.2 ω s) = fun s => ∑ q ∈ A.S p.1 ×ˢ B.S p.2,
          (A.cell n q.1 (ω (A.e p.1))).conv (B.cell n q.2 (ω (B.e p.2))) s := by
        funext s; exact Ysum_as_filter n A B _ _ ω s
      rw [e, Yfilter_integral n A B hAw hBw, Finset.card_product, hcA, hcB]
      push_cast; ring
    simp_rw [this]; rw [avg_const, hmc_eq]
  have hIb : ∀ p ∈ O, ∫ s, b p s ≤ ε * (A.mass * B.mass / (t:ℝ) ^ 2) := by
    intro p hp
    have hne : A.e p.1 ≠ B.e p.2 := (Finset.mem_filter.1 hp).2
    simp only [b]
    rw [← avg_integral_swap _ fun ω => Ynon_integrable n A B _ _ ω]
    apply avg_le_of_le
    intro ω
    unfold Ynon
    rw [Yfilter_integral n A B hAw hBw]
    rw [← hmc_eq]
    have := hnon p.1 p.2 hne
    calc _ ≤ (ε * n ^ 2) * mc := mul_le_mul_of_nonneg_right this hmc0
      _ = _ := by ring
  -- the fluctuation term
  set Mp : ℝ := ((3:ℝ) ^ r + 1) * (A.cellH n * B.cellH n * B.w)
  have hZpt : ∀ s, Zf s ≤ 4 * Mp * (t * √t) := by
    intro s
    refine (avg_abs_le_sqrt _).trans ?_
    have hv := avg_sq_sum_le_of_depOn (E := fun _ : ι => ZMod Q) O
      (fun p ω => Yret n A B p.1 p.2 ω s) (fun p => ({A.e p.1, B.e p.2} : Finset ι)) (M := Mp)
      (fun p _ ω ω' h => by
        show Yret n A B p.1 p.2 ω s = Yret n A B p.1 p.2 ω' s
        unfold Yret
        rw [h (A.e p.1) (by simp), h (B.e p.2) (by simp)])
      (fun p _ ω => Yret_le n A B r hBw hw Z hZ hμ hu h0A h0B _ _ ω s)
    have hcnt := dep_count A.e B.e heA heB O
    have hcnt' : ((((O ×ˢ O).filter (fun q => ¬ Disjoint ({A.e q.1.1, B.e q.1.2} : Finset ι)
        {A.e q.2.1, B.e q.2.2})).card : ℕ) : ℝ) ≤ 4 * (t:ℝ) ^ 3 := by exact_mod_cast hcnt
    have hv' : avg (fun ω => (∑ p ∈ O, (Yret n A B p.1 p.2 ω s - a p s)) ^ 2) ≤
        (4 * Mp * (t * √t)) ^ 2 := by
      refine hv.trans ?_
      have hsq : (√(t:ℝ)) ^ 2 = t := Real.sq_sqrt ht'.le
      calc 4 * Mp ^ 2 * _ ≤ 4 * Mp ^ 2 * (4 * (t:ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left hcnt' (by positivity)
        _ = (4 * Mp * (t * √t)) ^ 2 := by
            have : (4 * Mp * (t * √t)) ^ 2 = 16 * Mp ^ 2 * t ^ 2 * (√(t:ℝ)) ^ 2 := by ring
            rw [this, hsq]; ring
    calc √(avg (fun ω => (∑ p ∈ O, (Yret n A B p.1 p.2 ω s - a p s)) ^ 2))
        ≤ √((4 * Mp * (t * √t)) ^ 2) := Real.sqrt_le_sqrt hv'
      _ = 4 * Mp * (t * √t) := Real.sqrt_sq (by positivity)
  have hZsupp : ∀ s, s < A.u + B.u ∨ A.u + B.u + Q * (A.w + B.w) < s → Zf s = 0 := by
    intro s hs
    have hY0 : ∀ (p : Fin t × Fin t) ω, Yret n A B p.1 p.2 ω s = 0 := fun p ω =>
      Finset.sum_eq_zero fun q _ => cell_conv_zero_out n A B hAw hBw _ _ _ _ s hs
    simp only [Zf, a, hY0, avg_const, sub_self, Finset.sum_const_zero, abs_zero]
  have hIZ : ∫ s, Zf s ≤ (Q * (A.w + B.w)) * (4 * Mp * (t * √t)) := by
    have hZ0 : ∀ s, 0 ≤ Zf s := fun s => avg_nonneg fun ω => abs_nonneg _
    have := Step.integral_abs_le_of_support (f := Zf) (A := A.u + B.u)
      (B := A.u + B.u + Q * (A.w + B.w)) (M := 4 * Mp * (t * √t)) (le_add_of_nonneg_right (by positivity)) hZi hZsupp
      (fun s => by rw [abs_of_nonneg (hZ0 s)]; exact hZpt s)
    simp only [abs_of_nonneg (hZ0 _)] at this
    linarith
  -- assemble
  have hIhb : ∫ s, hb s = (D.card / (t:ℝ) ^ 2) * (A.mass * B.mass) +
      ∑ p ∈ D, A.mass * B.mass / (t:ℝ) ^ 2 + 2 * (∑ p ∈ O, ∫ s, b p s) + ∫ s, Zf s := by
    have hF1 : Integrable (fun s => (D.card / (t:ℝ) ^ 2) * W s) := hWi.const_mul _
    have hF2 : Integrable (fun s => ∑ p ∈ D, avg (fun ω => Ysum n A B p.1 p.2 ω s)) :=
      integrable_finsetSum _ fun p _ => hAYi p
    have hF3 : Integrable (fun s => 2 * ∑ p ∈ O, b p s) :=
      (integrable_finsetSum _ fun p _ => hbi p).const_mul 2
    have hF12 : Integrable (fun s => (D.card / (t:ℝ) ^ 2) * W s +
        ∑ p ∈ D, avg (fun ω => Ysum n A B p.1 p.2 ω s)) := hF1.add hF2
    have hF123 : Integrable (fun s => (D.card / (t:ℝ) ^ 2) * W s +
        ∑ p ∈ D, avg (fun ω => Ysum n A B p.1 p.2 ω s) + 2 * ∑ p ∈ O, b p s) := hF12.add hF3
    have e1 := integral_add hF123 hZi
    have e2 := integral_add hF12 hF3
    have e3 := integral_add hF1 hF2
    have e4 : ∫ s, (D.card / (t:ℝ) ^ 2) * W s = (D.card / (t:ℝ) ^ 2) * (A.mass * B.mass) := by
      rw [integral_const_mul, hIW]
    have e5 : ∫ s, ∑ p ∈ D, avg (fun ω => Ysum n A B p.1 p.2 ω s) =
        ∑ p ∈ D, A.mass * B.mass / (t:ℝ) ^ 2 := by
      rw [integral_finsetSum _ fun p _ => hAYi p]; exact Finset.sum_congr rfl fun p _ => hIY p
    have e6 : ∫ s, 2 * ∑ p ∈ O, b p s = 2 * ∑ p ∈ O, ∫ s, b p s := by
      rw [integral_const_mul, integral_finsetSum _ fun p _ => hbi p]
    simp only [hb]
    rw [e1, e2, e3, e4, e5, e6]
  have hsw : avg (fun ω : ι → ZMod Q => ∫ s, |A.step.conv B.step s - ∑ c, ∑ c', Ysum n A B c c' ω s|)
      = ∫ s, avg (fun ω => |W s - ∑ c, ∑ c', Ysum n A B c c' ω s|) :=
    avg_integral_swap _ hEi
  rw [hsw]
  have hmono : ∫ s, avg (fun ω => |W s - ∑ c, ∑ c', Ysum n A B c c' ω s|) ≤ ∫ s, hb s :=
    integral_mono (integrable_avg _ hEi) hbsi hpt
  refine hmono.trans ?_
  rw [hIhb]
  set mm := A.mass * B.mass
  have hmm : 0 ≤ mm := by simp only [mm, Mac.mass]; positivity
  have t1 : (D.card / (t:ℝ) ^ 2) * mm ≤ mm / t := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) ht']
    have : (D.card : ℝ) * mm * t ≤ t * mm * t := by gcongr
    nlinarith
  have t2 : ∑ p ∈ D, mm / (t:ℝ) ^ 2 ≤ mm / t := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc']
    rw [div_le_div_iff₀ (by positivity) ht']
    have : (D.card : ℝ) * mm * t ≤ t * mm * t := by gcongr
    nlinarith
  have t3 : 2 * (∑ p ∈ O, ∫ s, b p s) ≤ 2 * ε * mm := by
    have : ∑ p ∈ O, ∫ s, b p s ≤ ∑ p ∈ O, ε * (mm / (t:ℝ) ^ 2) :=
      Finset.sum_le_sum fun p hp => hIb p hp
    rw [Finset.sum_const, nsmul_eq_mul] at this
    have h2 : (O.card : ℝ) * (ε * (mm / (t:ℝ) ^ 2)) ≤ ε * mm := by
      rw [show (O.card : ℝ) * (ε * (mm / (t:ℝ) ^ 2)) = ε * mm * (O.card / (t:ℝ) ^ 2) by ring]
      have : (O.card : ℝ) / (t:ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hOcard
      have h0 : 0 ≤ ε * mm := mul_nonneg hε hmm
      calc ε * mm * (O.card / (t:ℝ) ^ 2) ≤ ε * mm * 1 := mul_le_mul_of_nonneg_left this h0
        _ = ε * mm := mul_one _
    linarith
  have t4 : (Q * (A.w + B.w)) * (4 * Mp * (t * √t)) ≤ 16 * (3 ^ r + 1) / √t * mm :=
    macro_arith n r ht' hn' hQ A.w B.w A.d B.d hdA hdB hBw hw hQn
  have hfin : (2 / t + 2 * ε + 16 * (3 ^ r + 1) / √t) * mm =
      mm / t + mm / t + 2 * ε * mm + 16 * (3 ^ r + 1) / √t * mm := by ring
  rw [hfin]
  linarith
