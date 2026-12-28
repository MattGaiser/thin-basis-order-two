import Basis.Asm.DensityDefs
import Basis.StepConv2
import Basis.Profile

/-! # Density, part 1 (b2 helper): convolution of bounded integrable functions, the annulus
pieces `ψk k` of the profile, and the fresh grids (pointwise and `L¹` comparison with `ψ`). -/

namespace Basis
namespace Dens
open MeasureTheory Set

/-- convolution of real functions -/
noncomputable def cv (f g : ℝ → ℝ) (s : ℝ) : ℝ := ∫ x, f x * g (s - x)

/-- integrable and bounded -/
def Nice (f : ℝ → ℝ) : Prop := Integrable f ∧ ∃ M, ∀ x, |f x| ≤ M

variable {f f' g g' : ℝ → ℝ}

lemma Nice.add (hf : Nice f) (hg : Nice g) : Nice (fun x => f x + g x) := by
  obtain ⟨M, hM⟩ := hf.2; obtain ⟨N, hN⟩ := hg.2
  exact ⟨hf.1.add hg.1, M + N, fun x => (abs_add_le _ _).trans (add_le_add (hM x) (hN x))⟩

lemma Nice.sub (hf : Nice f) (hg : Nice g) : Nice (fun x => f x - g x) := by
  obtain ⟨M, hM⟩ := hf.2; obtain ⟨N, hN⟩ := hg.2
  exact ⟨hf.1.sub hg.1, M + N, fun x => (abs_sub _ _).trans (add_le_add (hM x) (hN x))⟩

lemma nice_zero : Nice (fun _ => 0) := ⟨integrable_zero _ _ _, 0, fun _ => by simp⟩

lemma Nice.sum {ι : Type*} (t : Finset ι) (F : ι → ℝ → ℝ) (h : ∀ i ∈ t, Nice (F i)) :
    Nice (fun x => ∑ i ∈ t, F i x) := by
  have := Finset.sum_induction F Nice (fun a b ha hb => ha.add hb) nice_zero h
  convert this using 1; funext x; simp [Finset.sum_apply]

lemma prod_int (hf : Nice f) (hg : Nice g) (s : ℝ) :
    Integrable (fun x => f x * g (s - x)) := by
  obtain ⟨M, hM⟩ := hf.2
  exact (hg.1.comp_sub_left s).bdd_mul hf.1.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hM x)

lemma cv_sub_left (hf : Nice f) (hf' : Nice f') (hg : Nice g) (s : ℝ) :
    cv (fun x => f x - f' x) g s = cv f g s - cv f' g s := by
  unfold cv; simp_rw [sub_mul]; exact integral_sub (prod_int hf hg s) (prod_int hf' hg s)

lemma cv_sub_right (hf : Nice f) (hg : Nice g) (hg' : Nice g') (s : ℝ) :
    cv f (fun x => g x - g' x) s = cv f g s - cv f g' s := by
  unfold cv; simp_rw [mul_sub]; exact integral_sub (prod_int hf hg s) (prod_int hf hg' s)

lemma cv_sum_left {ι : Type*} (t : Finset ι) (F : ι → ℝ → ℝ) (hF : ∀ i ∈ t, Nice (F i))
    (hg : Nice g) (s : ℝ) : cv (fun x => ∑ i ∈ t, F i x) g s = ∑ i ∈ t, cv (F i) g s := by
  unfold cv; simp_rw [Finset.sum_mul]
  exact integral_finsetSum t (fun i hi => prod_int (hF i hi) hg s)

lemma cv_sum_right {ι : Type*} (t : Finset ι) (F : ι → ℝ → ℝ) (hF : ∀ i ∈ t, Nice (F i))
    (hf : Nice f) (s : ℝ) : cv f (fun x => ∑ i ∈ t, F i x) s = ∑ i ∈ t, cv f (F i) s := by
  unfold cv; simp_rw [Finset.mul_sum]
  exact integral_finsetSum t (fun i hi => prod_int hf (hF i hi) s)

lemma cv_comm (f g : ℝ → ℝ) (s : ℝ) : cv f g s = cv g f s := by
  unfold cv
  rw [← integral_sub_left_eq_self (fun x => f x * g (s - x)) (μ := volume) s]
  congr 1; funext x; rw [sub_sub_cancel, mul_comm]

lemma cv_bound (hf : Nice f) (hg : Nice g) {S : Set ℝ} (hS : S.Countable) {M : ℝ}
    (hM : ∀ y ∉ S, |g y| ≤ M) (s : ℝ) : |cv f g s| ≤ M * ∫ x, |f x| := by
  unfold cv
  rw [← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae (prod_int hf hg s).abs (hf.1.abs.const_mul M) ?_)
  have hS' : ((fun y => s - y) '' S).Countable := hS.image _
  filter_upwards [(measure_eq_zero_iff_ae_notMem).1 (hS'.measure_zero volume)] with x hx
  have : s - x ∉ S := fun h => hx ⟨s - x, h, by ring⟩
  rw [abs_mul, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM _ this) (abs_nonneg _)

lemma cv_continuous_int (hf : Integrable f) (hg : Integrable g) : Integrable (cv f g) := by
  have h := hf.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hg (μ := volume)
  convert h using 1
  funext s; rw [convolution_def]; rfl

/-- `L¹` bound for a function supported in `[A,B]`, bounded by `M` off a countable set. -/
lemma int_abs_le {f : ℝ → ℝ} {A B M : ℝ} (hAB : A ≤ B) (hf : Integrable f)
    (hs : ∀ y, y < A ∨ B < y → f y = 0) {S : Set ℝ} (hS : S.Countable)
    (hM : ∀ y ∉ S, |f y| ≤ M) : ∫ y, |f y| ≤ (B - A) * M := by
  have hI : Integrable ((Icc A B).indicator (fun _ => M)) :=
    (integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc
  calc ∫ y, |f y| ≤ ∫ y, (Icc A B).indicator (fun _ => M) y := by
        refine integral_mono_ae hf.abs hI ?_
        filter_upwards [(measure_eq_zero_iff_ae_notMem).1 (hS.measure_zero volume)] with y hy
        by_cases h : y ∈ Icc A B
        · rw [indicator_of_mem h]; exact hM y hy
        · rw [indicator_of_notMem h]
          simp only [mem_Icc, not_and_or, not_le] at h
          rw [hs y h, abs_zero]
    _ = (B - A) * M := by
        rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le hAB,
          smul_eq_mul]

/-! ## Steps -/

lemma dens_nice (a : Step) : Nice a.dens := by
  refine ⟨a.dens_integrable, |a.ht|, fun x => ?_⟩
  unfold Step.dens
  by_cases h : x ∈ Icc a.lo a.hi
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h]; simp

lemma dens_nonneg (a : Step) (h : 0 ≤ a.ht) (x : ℝ) : 0 ≤ a.dens x := by
  unfold Step.dens; by_cases hx : x ∈ Icc a.lo a.hi
  · rw [indicator_of_mem hx]; exact h
  · rw [indicator_of_notMem hx]

lemma conv_eq_cv (a b : Step) (s : ℝ) : a.conv b s = cv a.dens b.dens s := by
  rw [Step.conv_eq_convolution, convolution_def]; rfl

lemma sum_conv_eq_cv {ι κ : Type*} (t : Finset ι) (u : Finset κ) (A : ι → Step) (B : κ → Step)
    (s : ℝ) : ∑ i ∈ t, ∑ j ∈ u, (A i).conv (B j) s =
      cv (fun x => ∑ i ∈ t, (A i).dens x) (fun x => ∑ j ∈ u, (B j).dens x) s := by
  rw [cv_sum_left _ _ (fun i _ => dens_nice _) (Nice.sum _ _ fun j _ => dens_nice _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cv_sum_right _ _ (fun j _ => dens_nice _) (dens_nice _)]
  exact Finset.sum_congr rfl fun j _ => conv_eq_cv _ _ _

lemma int_abs_sum_dens {ι : Type*} (t : Finset ι) (A : ι → Step) (h0 : ∀ i ∈ t, 0 ≤ (A i).ht)
    (h1 : ∀ i ∈ t, (A i).lo ≤ (A i).hi) :
    ∫ x, |∑ i ∈ t, (A i).dens x| = ∑ i ∈ t, (A i).mass := by
  have : ∀ x, |∑ i ∈ t, (A i).dens x| = ∑ i ∈ t, (A i).dens x := fun x =>
    abs_of_nonneg (Finset.sum_nonneg fun i hi => dens_nonneg _ (h0 i hi) x)
  simp_rw [this]
  rw [integral_finsetSum _ (fun i _ => (A i).dens_integrable)]
  exact Finset.sum_congr rfl fun i hi => (A i).integral_dens (h1 i hi)

/-! ## The profile on annuli -/

lemma sqrt3_pos (k : ℕ) : 0 < √3 ^ k := by positivity

lemma three_pow_eq (k : ℕ) : (3:ℝ) ^ k = √3 ^ k * √3 ^ k := by
  rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]

lemma sqrt_three_pow (k : ℕ) : √((3:ℝ) ^ k) = √3 ^ k := by
  rw [three_pow_eq, Real.sqrt_mul_self (by positivity)]

lemma c_le_one : √(2 / Real.pi) ≤ 1 := by
  rw [Real.sqrt_le_one]
  rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]

lemma psi_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : ψ y ≤ ψ x := by
  unfold ψ; rw [if_pos hx, if_pos (hx.trans_le hxy)]
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.2 hx)
    (Real.sqrt_le_sqrt hxy)

lemma psi_le {x : ℝ} (hx : 0 < x) : ψ x ≤ 1 / √x := by
  unfold ψ; rw [if_pos hx]
  exact div_le_div_of_nonneg_right c_le_one (Real.sqrt_nonneg _)

lemma psi_eq_loc {y : ℝ} (hy : 0 < y) (k : ℕ) : ψ y = psiLoc (y / 3 ^ k) / √3 ^ k := by
  unfold ψ psiLoc; rw [if_pos hy, Real.sqrt_div hy.le, sqrt_three_pow]
  have := sqrt3_pos k; have := Real.sqrt_pos.2 hy
  field_simp

lemma psiLoc_le {z : ℝ} (hz : 1 ≤ z) : psiLoc z ≤ 1 := by
  unfold psiLoc
  calc √(2 / Real.pi) / √z ≤ √(2 / Real.pi) / 1 :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) one_pos (by simpa using Real.sqrt_le_sqrt hz)
    _ ≤ 1 := by rw [div_one]; exact c_le_one

lemma psi_cont : ContinuousOn ψ (Ioi 0) := by
  have : EqOn ψ (fun x => √(2 / Real.pi) / √x) (Ioi 0) := fun x hx => by
    simp only [ψ, if_pos (show 0 < x from hx)]
  refine ContinuousOn.congr ?_ this
  exact continuousOn_const.div (Real.continuous_sqrt.continuousOn) fun x hx =>
    (Real.sqrt_pos.2 hx).ne'

/-- the profile restricted to annulus `k` -/
noncomputable def ψk (k : ℕ) : ℝ → ℝ := (Ico ((3:ℝ) ^ k) (3 ^ (k + 1))).indicator ψ

lemma psik_bound (k : ℕ) (x : ℝ) : |ψk k x| ≤ 1 / √3 ^ k := by
  unfold ψk
  by_cases h : x ∈ Ico ((3:ℝ) ^ k) (3 ^ (k + 1))
  · rw [indicator_of_mem h, abs_of_nonneg (psi_nonneg x)]
    have h0 : (0:ℝ) < 3 ^ k := by positivity
    refine (psi_anti h0 h.1).trans ((psi_le h0).trans (le_of_eq ?_))
    rw [sqrt_three_pow]
  · rw [indicator_of_notMem h, abs_zero]; exact (div_pos one_pos (sqrt3_pos k)).le

lemma psik_nice (k : ℕ) : Nice (ψk k) := by
  refine ⟨?_, _, psik_bound k⟩
  unfold ψk
  rw [integrable_indicator_iff measurableSet_Ico]
  have h0 : (0:ℝ) < 3 ^ k := by positivity
  exact ((psi_cont.mono fun x hx => h0.trans_le hx.1).integrableOn_Icc).mono_set
    Ico_subset_Icc_self

lemma psik_nonneg (k : ℕ) (x : ℝ) : 0 ≤ ψk k x := by
  unfold ψk; by_cases h : x ∈ Ico ((3:ℝ) ^ k) (3 ^ (k + 1))
  · rw [indicator_of_mem h]; exact psi_nonneg x
  · rw [indicator_of_notMem h]

lemma psik_L1 (k : ℕ) : ∫ x, |ψk k x| ≤ 2 * √3 ^ k := by
  have h := int_abs_le (A := (3:ℝ) ^ k) (B := 3 ^ (k + 1)) (by gcongr <;> norm_num)
    (psik_nice k).1 (fun y hy => by
      unfold ψk; rw [indicator_of_notMem]; simp only [mem_Ico, not_and_or, not_le, not_lt]
      rcases hy with hy | hy
      · exact Or.inl hy
      · exact Or.inr hy.le) countable_empty (fun y _ => psik_bound k y)
  refine h.trans (le_of_eq ?_)
  have := sqrt3_pos k
  rw [pow_succ, three_pow_eq]; field_simp; ring

/-! ## Fresh grids -/

/-- grid hypotheses: `n` equal cells of `[1,3]`, heights `≥ 0` within `ξ` of `psiLoc`. -/
def Grid (f : Fresh) (ξ : ℝ) : Prop :=
  1 ≤ f.n ∧ ∀ m : Fin f.n, (f.st m).lo = 1 + 2 * (m : ℝ) / f.n ∧
    (f.st m).hi = 1 + 2 * ((m : ℝ) + 1) / f.n ∧ 0 ≤ (f.st m).ht ∧
    ∀ z, (f.st m).lo ≤ z → z ≤ (f.st m).hi → |(f.st m).ht - psiLoc z| ≤ ξ

/-- density of the fresh grid on annulus `k` -/
noncomputable def H (f : Fresh) (k : ℕ) (x : ℝ) : ℝ := ∑ m, ((f.st m).toAnn k).dens x

/-- cell endpoints on annulus `k` -/
def ends (f : Fresh) (k : ℕ) : Set ℝ :=
  ↑((Finset.range (f.n + 1)).image (fun j : ℕ => (1 + 2 * (j : ℝ) / f.n) * 3 ^ k))

lemma ends_countable (f : Fresh) (k : ℕ) : (ends f k).Countable := Finset.countable_toSet _

lemma H_nice (f : Fresh) (k : ℕ) : Nice (H f k) := Nice.sum _ _ fun _ _ => dens_nice _

variable {F : Fresh} {ξ : ℝ}

lemma toAnn_dens (a : Step) (k : ℕ) (x : ℝ) : (a.toAnn k).dens x =
    (Icc (a.lo * 3 ^ k) (a.hi * 3 ^ k)).indicator (fun _ => a.ht / √3 ^ k) x := rfl

lemma grid_cell (hG : Grid F ξ) (m : Fin F.n) : 1 ≤ (F.st m).lo ∧ (F.st m).hi ≤ 3 ∧
    (F.st m).lo < (F.st m).hi := by
  obtain ⟨hn, hc⟩ := hG
  obtain ⟨h1, h2, -⟩ := hc m
  have hn0 : (0:ℝ) < F.n := by exact_mod_cast hn
  have hm : (m : ℝ) + 1 ≤ F.n := by exact_mod_cast m.2
  have hm0 : (0:ℝ) ≤ m := by positivity
  rw [h1, h2]
  refine ⟨?_, ?_, ?_⟩
  · have : 0 ≤ 2 * (m : ℝ) / F.n := by positivity
    linarith
  · have : 2 * ((m : ℝ) + 1) / F.n ≤ 2 := by rw [div_le_iff₀ hn0]; linarith
    linarith
  · have : 2 * (m : ℝ) / F.n < 2 * ((m : ℝ) + 1) / F.n := by
      apply div_lt_div_of_pos_right _ hn0; linarith
    linarith

lemma H_supp (hG : Grid F ξ) (k : ℕ) (y : ℝ) (hy : y < 3 ^ k ∨ 3 ^ (k + 1) < y) :
    H F k y = 0 := by
  unfold H
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [toAnn_dens, indicator_of_notMem]
  obtain ⟨h1, h2, -⟩ := grid_cell hG m
  have h0 : (0:ℝ) < 3 ^ k := by positivity
  simp only [mem_Icc, not_and_or, not_le]
  rcases hy with hy | hy
  · left; nlinarith
  · right; rw [pow_succ] at hy; nlinarith

lemma psik_supp (k : ℕ) (y : ℝ) (hy : y < 3 ^ k ∨ 3 ^ (k + 1) < y) : ψk k y = 0 := by
  unfold ψk; rw [indicator_of_notMem]
  simp only [mem_Ico, not_and_or, not_le, not_lt]
  rcases hy with hy | hy
  · exact Or.inl hy
  · exact Or.inr hy.le

lemma grid_pt (hG : Grid F ξ) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1) (k : ℕ) {y : ℝ} (hy : y ∉ ends F k) :
    |H F k y - ψk k y| ≤ ξ / √3 ^ k ∧ |H F k y| ≤ 2 / √3 ^ k := by
  have hG' := hG
  obtain ⟨hn, hc⟩ := hG
  have hn0 : (0:ℝ) < F.n := by exact_mod_cast hn
  have h3 : (0:ℝ) < 3 ^ k := by positivity
  have hs := sqrt3_pos k
  have hend : ∀ j : ℕ, j ≤ F.n → y ≠ (1 + 2 * (j : ℝ) / F.n) * 3 ^ k := fun j hj he =>
    hy (by simp only [ends, Finset.coe_image, Finset.coe_range, mem_image, mem_Iio]
           exact ⟨j, by omega, he.symm⟩)
  by_cases hin : 3 ^ k < y ∧ y < 3 ^ (k + 1)
  · set u := (y / 3 ^ k - 1) * F.n / 2 with hu
    have hyu : y = (1 + 2 * u / F.n) * 3 ^ k := by rw [hu]; field_simp; ring
    have hu0 : 0 ≤ u := by
      have : 1 < y / 3 ^ k := by rw [lt_div_iff₀ h3]; linarith [hin.1]
      rw [hu]; apply div_nonneg _ (by norm_num); nlinarith
    have hun : u < F.n := by
      have : y / 3 ^ k < 3 := by rw [div_lt_iff₀ h3]; rw [pow_succ] at hin; linarith [hin.2]
      rw [hu, div_lt_iff₀ (by norm_num : (0:ℝ) < 2)]; nlinarith
    set m0 := ⌊u⌋₊ with hm0d
    have hm0 : m0 < F.n := (Nat.floor_lt hu0).2 hun
    have hfl := (Nat.floor_eq_iff hu0).1 hm0d.symm
    -- comparison of `y` with the grid points
    have cmp : ∀ j : ℕ, ((1 + 2 * (j : ℝ) / F.n) * 3 ^ k ≤ y ↔ (j : ℝ) ≤ u) ∧
        ((1 + 2 * (j : ℝ) / F.n) * 3 ^ k < y ↔ (j : ℝ) < u) := by
      intro j
      rw [hyu, mul_le_mul_iff_left₀ h3, mul_lt_mul_iff_left₀ h3, add_le_add_iff_left,
        add_lt_add_iff_left, div_le_div_iff_of_pos_right hn0, div_lt_div_iff_of_pos_right hn0]
      constructor <;> constructor <;> intro h <;> linarith
    have key : ∀ m : Fin F.n, y ∈ Icc ((F.st m).lo * 3 ^ k) ((F.st m).hi * 3 ^ k) ↔
        (m : ℕ) = m0 := by
      intro m
      obtain ⟨hl, hh, -⟩ := hc m
      rw [hl, hh, mem_Icc]
      constructor
      · rintro ⟨h1, h2⟩
        have h1' : (1 + 2 * ((m : ℕ) : ℝ) / F.n) * 3 ^ k < y :=
          lt_of_le_of_ne h1 (hend m (by omega)).symm
        have h2' : y < (1 + 2 * (((m : ℕ) + 1 : ℕ) : ℝ) / F.n) * 3 ^ k := by
          refine lt_of_le_of_ne ?_ (hend (m + 1) (by omega))
          push_cast; exact h2
        have a1 := (cmp m).2.1 h1'
        have a2 : ¬ ((((m : ℕ) + 1 : ℕ) : ℝ) ≤ u) := fun h =>
          absurd ((cmp _).1.2 h) (not_le.2 h2')
        push_cast at a2
        rw [hm0d, eq_comm, Nat.floor_eq_iff hu0]
        exact ⟨a1.le, not_le.1 a2⟩
      · intro he
        have a1 : ((m : ℕ) : ℝ) ≤ u := by rw [he]; exact hfl.1
        have a2 : ¬ ((((m : ℕ) + 1 : ℕ) : ℝ) ≤ u) := by
          push_cast; rw [he]; exact not_le.2 hfl.2
        refine ⟨(cmp m).1.2 a1, ?_⟩
        have := mt (cmp (m + 1)).1.1 a2
        push_cast at this
        exact (not_le.1 this).le
    have hH : H F k y = (F.st ⟨m0, hm0⟩).ht / √3 ^ k := by
      unfold H
      rw [Finset.sum_eq_single ⟨m0, hm0⟩]
      · rw [toAnn_dens, indicator_of_mem ((key _).2 rfl)]
      · intro m _ hm
        rw [toAnn_dens, indicator_of_notMem]
        rw [key]; intro h; exact hm (Fin.ext h)
      · simp
    obtain ⟨hl, hh, hht, hap⟩ := hc ⟨m0, hm0⟩
    have hz := (key ⟨m0, hm0⟩).2 rfl
    have hzl : (F.st ⟨m0, hm0⟩).lo ≤ y / 3 ^ k := by rw [le_div_iff₀ h3]; exact hz.1
    have hzh : y / 3 ^ k ≤ (F.st ⟨m0, hm0⟩).hi := by rw [div_le_iff₀ h3]; exact hz.2
    have hψ : ψk k y = psiLoc (y / 3 ^ k) / √3 ^ k := by
      unfold ψk
      rw [indicator_of_mem (show y ∈ Ico ((3:ℝ) ^ k) (3 ^ (k + 1)) from ⟨hin.1.le, hin.2⟩),
        psi_eq_loc (h3.trans hin.1)]
    have ha := hap _ hzl hzh
    have hz1 : 1 ≤ y / 3 ^ k := (grid_cell hG' _).1.trans hzl
    rw [hH, hψ, ← sub_div]
    constructor
    · rw [abs_div, abs_of_pos hs]; exact div_le_div_of_nonneg_right ha hs.le
    · rw [abs_div, abs_of_pos hs, abs_of_nonneg hht]
      refine div_le_div_of_nonneg_right ?_ hs.le
      have := psiLoc_le hz1
      have := (abs_le.1 ha).2
      linarith
  · have hy' : y < 3 ^ k ∨ 3 ^ (k + 1) < y := by
      have e0 := hend 0 (Nat.zero_le _)
      have e1 := hend F.n le_rfl
      simp only [CharP.cast_eq_zero, mul_zero, zero_div, add_zero, one_mul] at e0
      have : (1 + 2 * (F.n : ℝ) / F.n) * 3 ^ k = 3 ^ (k + 1) := by
        field_simp; ring
      rw [this] at e1
      rcases lt_or_gt_of_ne e0 with h | h
      · exact Or.inl h
      · rcases lt_or_gt_of_ne e1 with h' | h'
        · exact absurd ⟨h, h'⟩ hin
        · exact Or.inr h'
    rw [H_supp hG' k y hy', psik_supp k y hy']
    simp only [sub_zero, abs_zero]
    exact ⟨div_nonneg hξ0 hs.le, div_nonneg (by norm_num) hs.le⟩

lemma grid_L1 (hG : Grid F ξ) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1) (k : ℕ) :
    ∫ y, |H F k y - ψk k y| ≤ 2 * ξ * √3 ^ k := by
  have h := int_abs_le (A := (3:ℝ) ^ k) (B := 3 ^ (k + 1)) (by gcongr <;> norm_num)
    ((H_nice F k).sub (psik_nice k)).1
    (fun y hy => by simp only [H_supp hG k y hy, psik_supp k y hy, sub_zero])
    (ends_countable F k) (fun y hy => (grid_pt hG hξ0 hξ k hy).1)
  refine h.trans (le_of_eq ?_)
  have := sqrt3_pos k
  rw [pow_succ, three_pow_eq]; field_simp; ring

/-- fresh–fresh pair: pointwise comparison with `ψk * ψk`. -/
theorem ff_bound (hG : Grid F ξ) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1) (k l : ℕ) (s : ℝ) :
    |cv (H F k) (H F l) s - cv (ψk k) (ψk l) s| ≤ 6 * ξ * √3 ^ k / √3 ^ l := by
  have e : cv (H F k) (H F l) s - cv (ψk k) (ψk l) s =
      cv (fun x => H F k x - ψk k x) (H F l) s + cv (ψk k) (fun x => H F l x - ψk l x) s := by
    rw [cv_sub_left (H_nice F k) (psik_nice k) (H_nice F l),
      cv_sub_right (psik_nice k) (H_nice F l) (psik_nice l)]; ring
  rw [e]
  have h1 := cv_bound ((H_nice F k).sub (psik_nice k)) (H_nice F l) (ends_countable F l)
    (fun y hy => (grid_pt hG hξ0 hξ l hy).2) s
  have h2 := cv_bound (psik_nice k) ((H_nice F l).sub (psik_nice l)) (ends_countable F l)
    (fun y hy => (grid_pt hG hξ0 hξ l hy).1) s
  have h3 := grid_L1 hG hξ0 hξ k
  have h4 := psik_L1 k
  have hl := sqrt3_pos l
  have hk := sqrt3_pos k
  calc _ ≤ |cv (fun x => H F k x - ψk k x) (H F l) s| + |cv (ψk k) (fun x => H F l x - ψk l x) s| :=
        abs_add_le _ _
    _ ≤ 2 / √3 ^ l * (2 * ξ * √3 ^ k) + ξ / √3 ^ l * (2 * √3 ^ k) := by
        gcongr
        · exact h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
        · exact h2.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
    _ = 6 * ξ * √3 ^ k / √3 ^ l := by field_simp; ring

end Dens
end Basis
