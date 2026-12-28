import Mathlib

/-!
# Finite uniform probability toolkit

`Basis.avg f = (∑ ω, f ω) / |Ω|` on a finite nonempty type, with linearity, Markov,
Cauchy–Schwarz, independence on (dependent) finite product spaces, a variance bound for
sums of locally dependent variables, and translation invariance of a coordinate.
-/

namespace Basis

open Finset

section Avg

variable {Ω : Type*} [Fintype Ω]

/-- Uniform average over a finite type. -/
noncomputable def avg (f : Ω → ℝ) : ℝ := (∑ ω, f ω) / Fintype.card Ω

variable [Nonempty Ω]

lemma card_pos_real : (0 : ℝ) < Fintype.card Ω := by
  exact_mod_cast Fintype.card_pos

lemma sum_eq_card_mul_avg (f : Ω → ℝ) : ∑ ω, f ω = Fintype.card Ω * avg f := by
  unfold avg
  field_simp [(card_pos_real (Ω := Ω)).ne']

omit [Nonempty Ω] in
lemma avg_add (f g : Ω → ℝ) : avg (f + g) = avg f + avg g := by
  unfold avg; simp [Finset.sum_add_distrib, add_div]

lemma avg_add' (f g : Ω → ℝ) : avg (fun ω => f ω + g ω) = avg f + avg g := avg_add f g

omit [Nonempty Ω] in
lemma avg_sub (f g : Ω → ℝ) : avg (fun ω => f ω - g ω) = avg f - avg g := by
  unfold avg; simp [Finset.sum_sub_distrib, sub_div]

omit [Nonempty Ω] in
lemma avg_const_mul (c : ℝ) (f : Ω → ℝ) : avg (fun ω => c * f ω) = c * avg f := by
  unfold avg; rw [← Finset.mul_sum, mul_div_assoc]

omit [Nonempty Ω] in
lemma avg_mul_const (c : ℝ) (f : Ω → ℝ) : avg (fun ω => f ω * c) = avg f * c := by
  unfold avg; rw [← Finset.sum_mul, div_mul_eq_mul_div]

lemma avg_smul (c : ℝ) (f : Ω → ℝ) : avg (c • f) = c * avg f := avg_const_mul c f

lemma avg_const (c : ℝ) : avg (fun _ : Ω => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [(card_pos_real (Ω := Ω)).ne']

omit [Nonempty Ω] in
lemma avg_sum {α : Type*} (P : Finset α) (X : α → Ω → ℝ) :
    avg (fun ω => ∑ p ∈ P, X p ω) = ∑ p ∈ P, avg (X p) := by
  unfold avg; rw [Finset.sum_comm, Finset.sum_div]

lemma avg_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : avg f ≤ avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) card_pos_real.le

lemma avg_nonneg {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ avg f := by
  simpa [avg_const] using avg_mono (f := fun _ => (0 : ℝ)) h

lemma avg_abs_le (f : Ω → ℝ) : |avg f| ≤ avg (fun ω => |f ω|) := by
  unfold avg
  rw [abs_div, abs_of_pos (card_pos_real (Ω := Ω))]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) card_pos_real.le

lemma avg_le_of_le {f : Ω → ℝ} {M : ℝ} (h : ∀ ω, f ω ≤ M) : avg f ≤ M := by
  simpa [avg_const] using avg_mono (g := fun _ => M) h

lemma abs_avg_le_of_abs_le {f : Ω → ℝ} {M : ℝ} (h : ∀ ω, |f ω| ≤ M) : |avg f| ≤ M :=
  (avg_abs_le f).trans (avg_le_of_le h)

/-- Existence: some point is at most the average. -/
lemma exists_le_avg (f : Ω → ℝ) : ∃ ω, f ω ≤ avg f := by
  obtain ⟨ω, -, h⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) (f := f)
    (g := fun _ => avg f) Finset.univ_nonempty (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← sum_eq_card_mul_avg])
  exact ⟨ω, h⟩

/-- Existence: some point is at least the average. -/
lemma exists_avg_le (f : Ω → ℝ) : ∃ ω, avg f ≤ f ω := by
  obtain ⟨ω, -, h⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) (f := fun _ => avg f)
    (g := f) Finset.univ_nonempty (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← sum_eq_card_mul_avg])
  exact ⟨ω, h⟩

/-- Markov's inequality in counting form. -/
lemma markov_card [DecidableEq Ω] {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) {θ : ℝ} (hθ : 0 < θ) :
    ((Finset.univ.filter (fun ω => θ < f ω)).card : ℝ) / Fintype.card Ω ≤ avg f / θ := by
  have h1 : ((Finset.univ.filter (fun ω => θ < f ω)).card : ℝ) * θ ≤ ∑ ω, f ω := by
    calc ((Finset.univ.filter (fun ω => θ < f ω)).card : ℝ) * θ
        = ∑ ω ∈ Finset.univ.filter (fun ω => θ < f ω), θ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω => θ < f ω), f ω :=
          Finset.sum_le_sum fun ω hω => (Finset.mem_filter.1 hω).2.le
      _ ≤ ∑ ω, f ω :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun ω _ _ => hf ω)
  unfold avg
  rw [div_div, div_le_div_iff₀ card_pos_real (mul_pos card_pos_real hθ)]
  nlinarith [card_pos_real (Ω := Ω)]

/-- Cauchy–Schwarz: `E|f| ≤ √(E f²)`. -/
lemma avg_abs_le_sqrt (f : Ω → ℝ) :
    avg (fun ω => |f ω|) ≤ Real.sqrt (avg (fun ω => f ω ^ 2)) := by
  apply Real.le_sqrt_of_sq_le
  have hn := card_pos_real (Ω := Ω)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun ω => |f ω|) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq_abs]
    at hcs
  unfold avg
  rw [div_pow, div_le_div_iff₀ (by positivity) hn]
  nlinarith

end Avg

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*} [∀ i, Fintype (E i)]
  [∀ i, Nonempty (E i)] [∀ i, DecidableEq (E i)]

/-- `f` depends only on the coordinates in `S`. -/
def DepOn (f : (∀ i, E i) → ℝ) (S : Finset ι) : Prop :=
  ∀ ω ω' : (∀ i, E i), (∀ i ∈ S, ω i = ω' i) → f ω = f ω'

/-- Take coordinates in `T` from `ω'`, the others from `ω`. -/
def splice (T : Finset ι) (ω ω' : ∀ i, E i) : ∀ i, E i :=
  fun i => if i ∈ T then ω' i else ω i

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
  [∀ i, DecidableEq (E i)] in
lemma DepOn.mono {f : (∀ i, E i) → ℝ} {S S' : Finset ι} (h : DepOn f S) (hS : S ⊆ S') :
    DepOn f S' := fun ω ω' hw => h ω ω' fun i hi => hw i (hS hi)

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
  [∀ i, DecidableEq (E i)] in
lemma DepOn.sub_const {f : (∀ i, E i) → ℝ} {S : Finset ι} (h : DepOn f S) (c : ℝ) :
    DepOn (fun ω => f ω - c) S := fun ω ω' hw => by simp only [h ω ω' hw]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
  [∀ i, DecidableEq (E i)] in
lemma DepOn.mul {f g : (∀ i, E i) → ℝ} {S : Finset ι} (hf : DepOn f S) (hg : DepOn g S) :
    DepOn (fun ω => f ω * g ω) S := fun ω ω' hw => by simp only [hf ω ω' hw, hg ω ω' hw]

/-- Independence: functions of disjoint coordinate sets are uncorrelated. -/
lemma avg_mul_of_disjoint {f g : (∀ i, E i) → ℝ} {S T : Finset ι}
    (hf : DepOn f S) (hg : DepOn g T) (hST : Disjoint S T) :
    avg (fun ω => f ω * g ω) = avg f * avg g := by
  let φ : (∀ i, E i) × (∀ i, E i) → (∀ i, E i) × (∀ i, E i) := fun p => (splice T p.1 p.2, splice T p.2 p.1)
  have hinv : Function.Involutive φ := by
    intro p
    ext i <;> by_cases hi : i ∈ T <;> simp [φ, splice, hi]
  have hf' : ∀ ω ω' : (∀ i, E i), f (splice T ω ω') = f ω := fun ω ω' =>
    hf _ _ fun i hi => by simp [splice, Finset.disjoint_left.1 hST hi]
  have hg' : ∀ ω ω' : (∀ i, E i), g (splice T ω ω') = g ω' := fun ω ω' =>
    hg _ _ fun i hi => by simp [splice, hi]
  have key : (∑ ω, f ω) * (∑ ω, g ω) = Fintype.card (∀ i, E i) * ∑ ω, f ω * g ω := by
    calc (∑ ω, f ω) * (∑ ω, g ω) = ∑ p : (∀ i, E i) × (∀ i, E i), f p.1 * g p.2 := by
          rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
      _ = ∑ p : (∀ i, E i) × (∀ i, E i), f (φ p).1 * g (φ p).1 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [φ, hf', hg']
      _ = ∑ p : (∀ i, E i) × (∀ i, E i), f p.1 * g p.1 :=
          Equiv.sum_comp hinv.toPerm (fun p => f p.1 * g p.1)
      _ = Fintype.card (∀ i, E i) * ∑ ω, f ω * g ω := by
          rw [Fintype.sum_prod_type]
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hn := card_pos_real (Ω := ∀ i, E i)
  unfold avg
  rw [div_mul_div_comm, key]
  field_simp

/-- Covariance of functions of disjoint coordinate sets vanishes. -/
lemma cov_eq_zero_of_disjoint {f g : (∀ i, E i) → ℝ} {S T : Finset ι}
    (hf : DepOn f S) (hg : DepOn g T) (hST : Disjoint S T) :
    avg (fun ω => (f ω - avg f) * (g ω - avg g)) = 0 := by
  rw [avg_mul_of_disjoint (hf.sub_const _) (hg.sub_const _) hST, avg_sub, avg_sub,
    avg_const, avg_const, sub_self, zero_mul]

end Product

section Variance

/-- Variance of a sum, abstract form: only covariances of "dependent" pairs contribute. -/
lemma avg_sq_sum_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] {α ι : Type*} [DecidableEq ι]
    (P : Finset α) (X : α → Ω → ℝ) (dep : α → Finset ι) {M : ℝ}
    (hM : ∀ p ∈ P, ∀ ω, |X p ω| ≤ M)
    (hcov : ∀ p ∈ P, ∀ p' ∈ P, Disjoint (dep p) (dep p') →
      avg (fun ω => (X p ω - avg (X p)) * (X p' ω - avg (X p'))) = 0) :
    avg (fun ω => (∑ p ∈ P, (X p ω - avg (X p))) ^ 2) ≤
      4 * M ^ 2 * ((P ×ˢ P).filter (fun q => ¬ Disjoint (dep q.1) (dep q.2))).card := by
  set Y : α → Ω → ℝ := fun p ω => X p ω - avg (X p) with hY
  have hYb : ∀ p ∈ P, ∀ ω, |Y p ω| ≤ 2 * M := fun p hp ω => by
    calc |Y p ω| ≤ |X p ω| + |avg (X p)| := abs_sub _ _
      _ ≤ M + M := add_le_add (hM p hp ω) (abs_avg_le_of_abs_le (hM p hp))
      _ = 2 * M := by ring
  have hexp : (fun ω => (∑ p ∈ P, Y p ω) ^ 2) =
      fun ω => ∑ q ∈ P ×ˢ P, Y q.1 ω * Y q.2 ω := by
    funext ω; rw [sq, Finset.sum_mul_sum, Finset.sum_product]
  change avg (fun ω => (∑ p ∈ P, Y p ω) ^ 2) ≤ _
  rw [hexp, avg_sum, ← Finset.sum_filter_add_sum_filter_not (P ×ˢ P)
    (fun q => ¬ Disjoint (dep q.1) (dep q.2))]
  have h0 : ∑ q ∈ (P ×ˢ P).filter (fun q => ¬ ¬ Disjoint (dep q.1) (dep q.2)),
      avg (fun ω => Y q.1 ω * Y q.2 ω) = 0 := by
    refine Finset.sum_eq_zero fun q hq => ?_
    simp only [Finset.mem_filter, Finset.mem_product, not_not] at hq
    exact hcov q.1 hq.1.1 q.2 hq.1.2 hq.2
  rw [h0, add_zero]
  calc ∑ q ∈ (P ×ˢ P).filter (fun q => ¬ Disjoint (dep q.1) (dep q.2)),
        avg (fun ω => Y q.1 ω * Y q.2 ω)
      ≤ ∑ q ∈ (P ×ˢ P).filter (fun q => ¬ Disjoint (dep q.1) (dep q.2)), 4 * M ^ 2 := by
        refine Finset.sum_le_sum fun q hq => ?_
        simp only [Finset.mem_filter, Finset.mem_product] at hq
        refine avg_le_of_le fun ω => ?_
        have h1 := hYb q.1 hq.1.1 ω
        have h2 := hYb q.2 hq.1.2 ω
        calc Y q.1 ω * Y q.2 ω ≤ |Y q.1 ω * Y q.2 ω| := le_abs_self _
          _ = |Y q.1 ω| * |Y q.2 ω| := abs_mul _ _
          _ ≤ (2 * M) * (2 * M) :=
              mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
          _ = 4 * M ^ 2 := by ring
    _ = 4 * M ^ 2 * ((P ×ˢ P).filter (fun q => ¬ Disjoint (dep q.1) (dep q.2))).card := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Variance of a sum on a finite product space with local dependencies. -/
lemma avg_sq_sum_le_of_depOn {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] [∀ i, DecidableEq (E i)] {α : Type*}
    (P : Finset α) (X : α → (∀ i, E i) → ℝ) (dep : α → Finset ι) {M : ℝ}
    (hdep : ∀ p ∈ P, DepOn (X p) (dep p)) (hM : ∀ p ∈ P, ∀ ω, |X p ω| ≤ M) :
    avg (fun ω => (∑ p ∈ P, (X p ω - avg (X p))) ^ 2) ≤
      4 * M ^ 2 * ((P ×ˢ P).filter (fun q => ¬ Disjoint (dep q.1) (dep q.2))).card :=
  avg_sq_sum_le P X dep hM fun p hp p' hp' hd =>
    cov_eq_zero_of_disjoint (hdep p hp) (hdep p' hp') hd

end Variance

section Translation

/-- Translation invariance of sums over a finite additive group. -/
lemma sum_add_left_eq {G : Type*} [AddGroup G] [Fintype G] (f : G → ℝ) (c : G) :
    ∑ b, f (c + b) = ∑ b, f b :=
  Equiv.sum_comp (Equiv.addLeft c) f

lemma sum_zmod_add_left (Q : ℕ) [NeZero Q] (f : ZMod Q → ℝ) (c : ZMod Q) :
    ∑ b : ZMod Q, f (c + b) = ∑ b, f b :=
  sum_add_left_eq f c

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*} [∀ i, Fintype (E i)]
  [∀ i, Nonempty (E i)] [∀ i, DecidableEq (E i)]

omit [∀ i, Nonempty (E i)] [∀ i, DecidableEq (E i)] in
/-- Shifting coordinate `i0` by an amount independent of `ω i0` preserves the sum. -/
lemma sum_shift_coord (i0 : ι) [AddGroup (E i0)] (h : E i0 → (∀ i, E i) → ℝ)
    (c : (∀ i, E i) → E i0)
    (hh : ∀ x ω ω', (∀ i, i ≠ i0 → ω i = ω' i) → h x ω = h x ω')
    (hc : ∀ ω ω', (∀ i, i ≠ i0 → ω i = ω' i) → c ω = c ω') :
    ∑ ω, h (ω i0 + c ω) ω = ∑ ω, h (ω i0) ω := by
  have hc' : ∀ ω (v : E i0), c (Function.update ω i0 v) = c ω := fun ω v =>
    hc _ _ fun i hi => Function.update_of_ne hi _ _
  have hh' : ∀ x ω (v : E i0), h x (Function.update ω i0 v) = h x ω := fun x ω v =>
    hh _ _ _ fun i hi => Function.update_of_ne hi _ _
  let φ : (∀ i, E i) ≃ (∀ i, E i) :=
    { toFun := fun ω => Function.update ω i0 (ω i0 + c ω)
      invFun := fun ω => Function.update ω i0 (ω i0 - c ω)
      left_inv := fun ω => by simp [hc']
      right_inv := fun ω => by simp [hc'] }
  calc ∑ ω, h (ω i0 + c ω) ω = ∑ ω, h ((φ ω) i0) (φ ω) := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        simp [φ, hh']
    _ = ∑ ω, h (ω i0) ω := Equiv.sum_comp φ (fun ω => h (ω i0) ω)

/-- Translation invariance on a product space: if `h x ω` and `c ω` do not depend on
`ω i0`, then averaging `h (ω i0 + c ω) ω` is the same as averaging `h x ω` over
uniform `x`. -/
lemma avg_shift_coord (i0 : ι) [AddGroup (E i0)] (h : E i0 → (∀ i, E i) → ℝ)
    (c : (∀ i, E i) → E i0)
    (hh : ∀ x ω ω', (∀ i, i ≠ i0 → ω i = ω' i) → h x ω = h x ω')
    (hc : ∀ ω ω', (∀ i, i ≠ i0 → ω i = ω' i) → c ω = c ω') :
    avg (fun ω => h (ω i0 + c ω) ω) =
      avg (fun ω => (∑ x : E i0, h x ω) / Fintype.card (E i0)) := by
  have hconst : ∀ y : E i0, ∑ ω, h (ω i0 + y) ω = ∑ ω, h (ω i0) ω := fun y =>
    sum_shift_coord i0 h (fun _ => y) hh (fun _ _ _ => rfl)
  have hn : (0 : ℝ) < Fintype.card (E i0) := card_pos_real
  have key : (Fintype.card (E i0) : ℝ) * ∑ ω, h (ω i0) ω = ∑ ω, ∑ x : E i0, h x ω := by
    calc (Fintype.card (E i0) : ℝ) * ∑ ω, h (ω i0) ω
        = ∑ y : E i0, ∑ ω, h (ω i0 + y) ω := by
          simp [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ ω, ∑ y : E i0, h (ω i0 + y) ω := Finset.sum_comm
      _ = ∑ ω, ∑ x : E i0, h x ω :=
          Finset.sum_congr rfl fun ω _ => sum_add_left_eq (fun x => h x ω) (ω i0)
  unfold avg
  rw [sum_shift_coord i0 h c hh hc, ← Finset.sum_div, ← key]
  field_simp

/-- Special case `Ω = ι → ZMod Q`. -/
lemma avg_shift_coord_zmod {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : ℕ) [NeZero Q]
    (i0 : ι) (h : ZMod Q → (ι → ZMod Q) → ℝ) (c : (ι → ZMod Q) → ZMod Q)
    (hh : ∀ x ω ω', (∀ i, i ≠ i0 → ω i = ω' i) → h x ω = h x ω')
    (hc : ∀ ω ω', (∀ i, i ≠ i0 → ω i = ω' i) → c ω = c ω') :
    avg (fun ω => h (ω i0 + c ω) ω) = avg (fun ω => (∑ x : ZMod Q, h x ω) / Q) := by
  have := avg_shift_coord (E := fun _ => ZMod Q) i0 h c hh hc
  rwa [ZMod.card] at this

end Translation

end Basis
