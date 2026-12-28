import Basis.Asm.Density1

/-! # Density, part 2 (b2 helper): integration by parts against `ψ(s - ·)` (mixed pairs) and the
window identity `½ Σ_{pairs} ψk * ψk ≈ 1` on `D_n`. -/

namespace Basis
namespace Dens
open MeasureTheory Set

/-! ## Integration by parts -/

/-- integration by parts identity on `[α, β]` for the density `ν` with primitive `Φ` -/
def IBP (α β : ℝ) (g g' ν Φ : ℝ → ℝ) : Prop :=
  IntervalIntegrable (fun x => ν x * g x) volume α β ∧
  IntervalIntegrable (fun x => Φ x * g' x) volume α β ∧
  ∫ x in α..β, ν x * g x = g β * Φ β - g α * Φ α - ∫ x in α..β, Φ x * g' x

variable {α β : ℝ} {g g' ν ν' Φ Φ' : ℝ → ℝ}

lemma IBP.sub (h1 : IBP α β g g' ν Φ) (h2 : IBP α β g g' ν' Φ') :
    IBP α β g g' (fun x => ν x - ν' x) (fun x => Φ x - Φ' x) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [sub_mul] using h1.1.sub h2.1
  · simpa only [sub_mul] using h1.2.1.sub h2.2.1
  · simp only [sub_mul]
    rw [intervalIntegral.integral_sub h1.1 h2.1, intervalIntegral.integral_sub h1.2.1 h2.2.1,
      h1.2.2, h2.2.2]; ring

lemma IBP.add (h1 : IBP α β g g' ν Φ) (h2 : IBP α β g g' ν' Φ') :
    IBP α β g g' (fun x => ν x + ν' x) (fun x => Φ x + Φ' x) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [add_mul] using h1.1.add h2.1
  · simpa only [add_mul] using h1.2.1.add h2.2.1
  · simp only [add_mul]
    rw [intervalIntegral.integral_add h1.1 h2.1, intervalIntegral.integral_add h1.2.1 h2.2.1,
      h1.2.2, h2.2.2]; ring

lemma IBP.zero : IBP α β g g' (fun _ => 0) (fun _ => 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp

lemma IBP.sum {ι : Type*} (t : Finset ι) (N P : ι → ℝ → ℝ)
    (h : ∀ i ∈ t, IBP α β g g' (N i) (P i)) :
    IBP α β g g' (fun x => ∑ i ∈ t, N i x) (fun x => ∑ i ∈ t, P i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (IBP.zero : IBP α β g g' _ _)
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma cdf_hasDerivAt (a : Step) (hlh : a.lo < a.hi) {x : ℝ} (hx1 : x ≠ a.lo) (hx2 : x ≠ a.hi) :
    HasDerivAt a.cdf (a.dens x) x := by
  rcases lt_or_gt_of_ne hx1 with h | h
  · have ev : a.cdf =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with y hy
      exact a.cdf_eq_zero hy.le
    have hd : a.dens x = 0 := by
      unfold Step.dens; rw [indicator_of_notMem]; simp only [mem_Icc, not_and_or, not_le]
      exact Or.inl h
    rw [hd]; exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ev
  · rcases lt_or_gt_of_ne hx2 with h' | h'
    · have ev : a.cdf =ᶠ[nhds x] fun y => a.ht * (y - a.lo) := by
        filter_upwards [Ioo_mem_nhds h h'] with y hy
        unfold Step.cdf; rw [min_eq_right hy.2.le, max_eq_right (by linarith [hy.1])]
      have hd : a.dens x = a.ht := by
        unfold Step.dens; rw [indicator_of_mem (show x ∈ Icc a.lo a.hi from ⟨h.le, h'.le⟩)]
      rw [hd]
      have := ((hasDerivAt_id x).sub_const a.lo).const_mul a.ht
      simp only [mul_one] at this
      exact this.congr_of_eventuallyEq ev
    · have ev : a.cdf =ᶠ[nhds x] fun _ => a.mass := by
        filter_upwards [Ioi_mem_nhds h'] with y hy
        exact a.cdf_eq_mass hlh.le hy.le
      have hd : a.dens x = 0 := by
        unfold Step.dens; rw [indicator_of_notMem]; simp only [mem_Icc, not_and_or, not_le]
        exact Or.inr h'
      rw [hd]; exact (hasDerivAt_const x a.mass).congr_of_eventuallyEq ev

lemma step_IBP (a : Step) (hlh : a.lo < a.hi) (hαβ : α ≤ β)
    (hg : ∀ x ∈ Icc α β, HasDerivAt g (g' x) x) (hg' : ContinuousOn g' (Icc α β)) :
    IBP α β g g' a.dens a.cdf := by
  have gc : ContinuousOn g (Icc α β) := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have hcdf : Continuous a.cdf := by unfold Step.cdf; fun_prop
  have hu : uIcc α β = Icc α β := uIcc_of_le hαβ
  have i1 : IntervalIntegrable (fun x => a.dens x * g x) volume α β :=
    a.dens_integrable.intervalIntegrable.mul_continuousOn (by rw [hu]; exact gc)
  have i1' : IntervalIntegrable (fun x => g x * a.dens x) volume α β :=
    a.dens_integrable.intervalIntegrable.continuousOn_mul (by rw [hu]; exact gc)
  have i2 : IntervalIntegrable (fun x => a.cdf x * g' x) volume α β :=
    (hcdf.continuousOn.mul hg').intervalIntegrable_of_Icc hαβ
  have i2' : IntervalIntegrable (fun x => g' x * a.cdf x) volume α β :=
    (hg'.mul hcdf.continuousOn).intervalIntegrable_of_Icc hαβ
  refine ⟨i1, i2, ?_⟩
  have key := integral_eq_of_hasDerivAt_off_countable_of_le (fun x => g x * a.cdf x)
    (fun x => g' x * a.cdf x + g x * a.dens x) hαβ (s := {a.lo, a.hi})
    ((countable_singleton _).insert _) (gc.mul hcdf.continuousOn)
    (fun x hx => by
      have hx' : x ∉ ({a.lo, a.hi} : Set ℝ) := hx.2
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx'
      exact (hg x (Ioo_subset_Icc_self hx.1)).mul (cdf_hasDerivAt a hlh hx'.1 hx'.2))
    (i2'.add i1')
  rw [intervalIntegral.integral_add i2' i1'] at key
  have e1 : ∫ x in α..β, a.dens x * g x = ∫ x in α..β, g x * a.dens x := by
    congr 1; funext x; ring
  have e2 : ∫ x in α..β, a.cdf x * g' x = ∫ x in α..β, g' x * a.cdf x := by
    congr 1; funext x; ring
  rw [e1, e2]; linarith

lemma IBP.bound (h : IBP α β g g' ν Φ) (hαβ : α ≤ β) {ε : ℝ} (hΦ : ∀ x, |Φ x| ≤ ε)
    (hg'0 : ∀ x ∈ Icc α β, 0 ≤ g' x) (hgα : 0 ≤ g α) (hg'i : IntervalIntegrable g' volume α β)
    (hFTC : ∫ x in α..β, g' x = g β - g α) :
    |∫ x in α..β, ν x * g x| ≤ 2 * ε * g β := by
  rw [h.2.2]
  have hgβ : g α ≤ g β := by
    have : 0 ≤ ∫ x in α..β, g' x := intervalIntegral.integral_nonneg hαβ hg'0
    linarith
  have hI : |∫ x in α..β, Φ x * g' x| ≤ ε * (g β - g α) := by
    rw [← hFTC, ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.abs_integral_le_integral_abs hαβ).trans
      (intervalIntegral.integral_mono_on hαβ h.2.1.abs (hg'i.const_mul ε) ?_)
    intro x hx
    rw [abs_mul, abs_of_nonneg (hg'0 x hx)]
    exact mul_le_mul_of_nonneg_right (hΦ x) (hg'0 x hx)
  have h1 : |g β * Φ β| ≤ g β * ε := by
    rw [abs_mul, abs_of_nonneg (hgα.trans hgβ)]
    exact mul_le_mul_of_nonneg_left (hΦ β) (hgα.trans hgβ)
  have h2 : |g α * Φ α| ≤ g α * ε := by
    rw [abs_mul, abs_of_nonneg hgα]; exact mul_le_mul_of_nonneg_left (hΦ α) hgα
  have a1 := abs_le.1 h1; have a2 := abs_le.1 h2; have a3 := abs_le.1 hI
  rw [abs_le]; constructor <;> nlinarith

/-! ## The reflected profile `x ↦ ψ (s - x)` -/

/-- derivative of `x ↦ ψ (s - x)` -/
noncomputable def dpsi (s x : ℝ) : ℝ := √(2 / Real.pi) / (2 * (s - x) * √(s - x))

lemma psi_refl_deriv (s x : ℝ) (hx : 0 < s - x) :
    HasDerivAt (fun y => ψ (s - y)) (dpsi s x) x := by
  have hsq := ((hasDerivAt_id x).const_sub s).sqrt hx.ne'
  have hd := (hasDerivAt_const x (√(2 / Real.pi))).div hsq (Real.sqrt_pos.2 hx).ne'
  have ev : (fun y => ψ (s - y)) =ᶠ[nhds x] fun y => √(2 / Real.pi) / √(s - id y) := by
    filter_upwards [Iio_mem_nhds (show x < s by linarith)] with y hy
    simp only [ψ, id, if_pos (show 0 < s - y by linarith [mem_Iio.1 hy])]
  refine (hd.congr_of_eventuallyEq ev).congr_deriv ?_
  have h1 := Real.sqrt_pos.2 hx
  have h2 := Real.sq_sqrt hx.le
  simp only [id, dpsi]
  field_simp
  rw [h2]; ring

lemma dpsi_nonneg {s x : ℝ} (hx : 0 < s - x) : 0 ≤ dpsi s x := by
  unfold dpsi; have := Real.sqrt_pos.2 hx; positivity

lemma dpsi_cont {s : ℝ} {A B : ℝ} (h : ∀ x ∈ Icc A B, 0 < s - x) : ContinuousOn (dpsi s) (Icc A B) := by
  unfold dpsi
  refine continuousOn_const.div (by fun_prop) fun x hx => ?_
  have := h x hx; have := Real.sqrt_pos.2 this; positivity

/-- `cv ν (ψk l)` as an interval integral against `ψ (s - ·)`. -/
lemma cv_psik_eq (ν : ℝ → ℝ) (l : ℕ) (s : ℝ) :
    cv ν (ψk l) s = ∫ x in (s - 3 ^ (l + 1))..(s - 3 ^ l), ν x * ψ (s - x) := by
  have hle : s - (3:ℝ) ^ (l + 1) ≤ s - 3 ^ l := by
    have : (3:ℝ) ^ l ≤ 3 ^ (l + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  rw [intervalIntegral.integral_of_le hle, ← integral_indicator measurableSet_Ioc]
  unfold cv; congr 1; funext x
  unfold ψk
  by_cases h : x ∈ Ioc (s - 3 ^ (l + 1)) (s - 3 ^ l)
  · rw [indicator_of_mem h, indicator_of_mem]
    simp only [mem_Ioc] at h; simp only [mem_Ico]; constructor <;> linarith
  · rw [indicator_of_notMem h, indicator_of_notMem, mul_zero]
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at h; simp only [mem_Ico, not_and_or, not_le, not_lt]
    rcases h with h | h
    · right; linarith
    · left; linarith

/-- The key cdf estimate: `|cv ν (ψk l) s| ≤ 2 ε ψ(3^l)` for a signed sum of steps `ν` whose
primitive is bounded by `ε`. -/
theorem cv_psik_ibp {ι κ : Type*} (t : Finset ι) (u : Finset κ) (A : ι → Step) (B : κ → Step)
    (hA : ∀ i ∈ t, (A i).lo < (A i).hi) (hB : ∀ j ∈ u, (B j).lo < (B j).hi) {ε : ℝ}
    (hΦ : ∀ c, |∑ i ∈ t, (A i).cdf c - ∑ j ∈ u, (B j).cdf c| ≤ ε) (l : ℕ) (s : ℝ) :
    |cv (fun x => ∑ i ∈ t, (A i).dens x - ∑ j ∈ u, (B j).dens x) (ψk l) s| ≤
      2 * ε / √3 ^ l := by
  rw [cv_psik_eq]
  set α := s - (3:ℝ) ^ (l + 1)
  set β := s - (3:ℝ) ^ l
  have h3 : (0:ℝ) < 3 ^ l := by positivity
  have hαβ : α ≤ β := by
    have : (3:ℝ) ^ l ≤ 3 ^ (l + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    simp only [α, β]; linarith
  have hpos : ∀ x ∈ Icc α β, 0 < s - x := fun x hx => by
    have := hx.2; simp only [β] at this; linarith
  have hder : ∀ x ∈ Icc α β, HasDerivAt (fun y => ψ (s - y)) (dpsi s x) x :=
    fun x hx => psi_refl_deriv s x (hpos x hx)
  have hc := dpsi_cont hpos
  have hI : IBP α β (fun y => ψ (s - y)) (dpsi s)
      (fun x => ∑ i ∈ t, (A i).dens x - ∑ j ∈ u, (B j).dens x)
      (fun c => ∑ i ∈ t, (A i).cdf c - ∑ j ∈ u, (B j).cdf c) :=
    (IBP.sum t _ _ fun i hi => step_IBP (A i) (hA i hi) hαβ hder hc).sub
      (IBP.sum u _ _ fun j hj => step_IBP (B j) (hB j hj) hαβ hder hc)
  have hii : IntervalIntegrable (dpsi s) volume α β := hc.intervalIntegrable_of_Icc hαβ
  have hb := hI.bound hαβ hΦ (fun x hx => dpsi_nonneg (hpos x hx)) (psi_nonneg _) hii
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hder x (by rwa [uIcc_of_le hαβ] at hx))
      hii)
  refine hb.trans ?_
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hΦ 0)
  have : ψ (s - β) ≤ 1 / √3 ^ l := by
    simp only [β, sub_sub_cancel]
    rw [← sqrt_three_pow]; exact psi_le h3
  calc 2 * ε * ψ (s - β) ≤ 2 * ε * (1 / √3 ^ l) := by gcongr
    _ = 2 * ε / √3 ^ l := by ring

/-- mixed pair: old outputs `X` on annulus `k` (cdf-close to the fresh grid `F'`) against the
fresh grid `F` on annulus `l`. -/
theorem mix_bound {ι : Type*} [Fintype ι] (X : ι → Step) (hX0 : ∀ x, 0 ≤ (X x).ht)
    (hX1 : ∀ x, (X x).lo < (X x).hi) {F' F : Fresh} {ξ' ξ ε Mt : ℝ} (hG' : Grid F' ξ')
    (hG : Grid F ξ) (hξ'0 : 0 ≤ ξ') (hξ' : ξ' ≤ 1) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1) (k l : ℕ)
    (hcdf : ∀ c, |∑ x, (X x).cdf c - ∑ m, ((F'.st m).toAnn k).cdf c| ≤ ε)
    (hM : ∑ x, (X x).mass ≤ Mt) (s : ℝ) :
    |cv (fun y => ∑ x, (X x).dens y) (H F l) s - cv (ψk k) (ψk l) s| ≤
      (Mt * ξ + 2 * ε + 2 * ξ' * √3 ^ k) / √3 ^ l := by
  set M := fun y => ∑ x, (X x).dens y with hMdef
  have nM : Nice M := Nice.sum _ _ fun _ _ => dens_nice _
  have e : cv M (H F l) s - cv (ψk k) (ψk l) s =
      cv M (fun y => H F l y - ψk l y) s + cv (fun y => M y - H F' k y) (ψk l) s +
        cv (fun y => H F' k y - ψk k y) (ψk l) s := by
    rw [cv_sub_right nM (H_nice F l) (psik_nice l), cv_sub_left nM (H_nice F' k) (psik_nice l),
      cv_sub_left (H_nice F' k) (psik_nice k) (psik_nice l)]; ring
  rw [e]
  have hl := sqrt3_pos l
  have hk := sqrt3_pos k
  have t1 : |cv M (fun y => H F l y - ψk l y) s| ≤ Mt * ξ / √3 ^ l := by
    refine (cv_bound nM ((H_nice F l).sub (psik_nice l)) (ends_countable F l)
      (fun y hy => (grid_pt hG hξ0 hξ l hy).1) s).trans ?_
    rw [hMdef, int_abs_sum_dens _ _ (fun x _ => hX0 x) (fun x _ => (hX1 x).le)]
    calc ξ / √3 ^ l * ∑ x, (X x).mass ≤ ξ / √3 ^ l * Mt := by gcongr
      _ = Mt * ξ / √3 ^ l := by ring
  have t2 : |cv (fun y => M y - H F' k y) (ψk l) s| ≤ 2 * ε / √3 ^ l :=
    cv_psik_ibp Finset.univ Finset.univ X (fun m => (F'.st m).toAnn k) (fun x _ => hX1 x)
      (fun m _ => by
        have := (grid_cell hG' m).2.2
        simp only [Step.toAnn]; exact mul_lt_mul_of_pos_right this (by positivity))
      hcdf l s
  have t3 : |cv (fun y => H F' k y - ψk k y) (ψk l) s| ≤ 2 * ξ' * √3 ^ k / √3 ^ l := by
    refine (cv_bound ((H_nice F' k).sub (psik_nice k)) (psik_nice l) countable_empty
      (fun y _ => psik_bound l y) s).trans ?_
    calc 1 / √3 ^ l * ∫ y, |H F' k y - ψk k y| ≤ 1 / √3 ^ l * (2 * ξ' * √3 ^ k) := by
          gcongr; exact grid_L1 hG' hξ'0 hξ' k
      _ = 2 * ξ' * √3 ^ k / √3 ^ l := by ring
  calc _ ≤ |cv M (fun y => H F l y - ψk l y) s| + |cv (fun y => M y - H F' k y) (ψk l) s| +
        |cv (fun y => H F' k y - ψk k y) (ψk l) s| := abs_add_three _ _ _
    _ ≤ Mt * ξ / √3 ^ l + 2 * ε / √3 ^ l + 2 * ξ' * √3 ^ k / √3 ^ l := by gcongr
    _ = _ := by ring

end Dens
end Basis
