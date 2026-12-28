import Basis.Asm.Density4

/-! # Density, part 5 (b2 helper): generic consequences of `RLOut.Spec`, and the structure of
the layer inputs (fresh / cut parents). -/

namespace Basis
namespace Dens
open MeasureTheory Set Classical

/-! ## Generic consequences of `RLOut.Spec` -/

section gen
variable {nIn : ℕ → ℕ} {inp : (k : ℕ) → Fin (nIn k) → Step} {o : RLOut nIn} {R V : ℕ}
  {Hh η ξ : ℝ} {Nb : ℕ}

lemma fiber_sum {M : Type*} [AddCommMonoid M] (k : ℕ) (f : Fin (o.nOut k) → M) :
    ∑ x, f x = ∑ a : Fin (nIn k), ∑ x ∈ Finset.univ.filter (fun x => o.par k x = a), f x :=
  (Finset.sum_fiberwise Finset.univ (o.par k) f).symm

lemma fiber_sum2 {M : Type*} [AddCommMonoid M] (k l : ℕ)
    (f : Fin (o.nOut k) → Fin (o.nOut l) → M) :
    ∑ x, ∑ y, f x y = ∑ a : Fin (nIn k), ∑ b : Fin (nIn l),
      ∑ x ∈ Finset.univ.filter (fun x => o.par k x = a),
      ∑ y ∈ Finset.univ.filter (fun y => o.par l y = b), f x y := by
  rw [fiber_sum (o := o) k (fun x => ∑ y, f x y)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, fiber_sum (o := o) l (fun y => ∑ x ∈ Finset.univ.filter
    (fun x => o.par k x = a), f x y)]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Finset.sum_comm]

theorem spec_conv_L1 (hS : o.Spec inp R V Hh η ξ Nb) (k l : ℕ) (h1 : (k : ℤ) - l ≤ R)
    (h2 : (l : ℤ) - k ≤ R) :
    ∫ s, |∑ a, ∑ b, (inp k a).conv (inp l b) s - ∑ x, ∑ y, (o.out k x).conv (o.out l y) s| ≤
      ξ * √3 ^ (k + l) := by
  set g : Fin (nIn k) → Fin (nIn l) → ℝ → ℝ := fun a b s => (inp k a).conv (inp l b) s -
    ∑ x ∈ Finset.univ.filter (fun x => o.par k x = a),
    ∑ y ∈ Finset.univ.filter (fun y => o.par l y = b), (o.out k x).conv (o.out l y) s with hg
  have gi : ∀ a b, Integrable (g a b) := fun a b =>
    (Step.conv_integrable _ _).sub (integrable_finset_sum _ fun x _ =>
      integrable_finset_sum _ fun y _ => Step.conv_integrable _ _)
  have e : ∀ s, ∑ a, ∑ b, (inp k a).conv (inp l b) s - ∑ x, ∑ y, (o.out k x).conv (o.out l y) s =
      ∑ a, ∑ b, g a b s := by
    intro s
    rw [fiber_sum2 (o := o) k l (fun x y => (o.out k x).conv (o.out l y) s),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
  simp_rw [e]
  calc ∫ s, |∑ a, ∑ b, g a b s| ≤ ∫ s, ∑ a, ∑ b, |g a b s| := by
        refine integral_mono (integrable_finset_sum _ fun a _ => integrable_finset_sum _
          fun b _ => gi a b).abs (integrable_finset_sum _ fun a _ => integrable_finset_sum _
          fun b _ => (gi a b).abs) fun s => ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a, ∑ b, ∫ s, |g a b s| := by
        rw [integral_finsetSum _ fun a _ => integrable_finset_sum _ fun b _ => (gi a b).abs]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [integral_finsetSum _ fun b _ => (gi a b).abs]
    _ ≤ ξ * √3 ^ (k + l) := hS.conv k l h1 h2

theorem spec_cdf_total (hS : o.Spec inp R V Hh η ξ Nb) (k : ℕ) (c : ℝ) :
    |∑ x, (o.out k x).cdf c - ∑ a, (inp k a).cdf c| ≤ ξ * √3 ^ k := by
  obtain ⟨ε, hε, hb⟩ := hS.cdf k
  rw [fiber_sum (o := o) k, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ => ?_).trans hε)
  rw [abs_sub_comm]; exact hb a c

theorem spec_mass_total (hS : o.Spec inp R V Hh η ξ Nb) (k : ℕ) :
    ∑ x, (o.out k x).mass ≤ ∑ a, (inp k a).mass := by
  rw [fiber_sum (o := o) k]
  exact Finset.sum_le_sum fun a _ => hS.mass k a

theorem spec_nonedge_int (hS : o.Spec inp R V Hh η ξ Nb) (k l : ℕ) (h1 : (k : ℤ) - l ≤ R)
    (h2 : (l : ℤ) - k ≤ R) (hlh : ∀ k x, (o.out k x).lo ≤ (o.out k x).hi) :
    ∑ x, ∑ y, ∫ s, (if o.adj ⟨k, x⟩ ⟨l, y⟩ then 0 else (o.out k x).conv (o.out l y) s) ≤
      ξ * √3 ^ (k + l) := by
  refine le_trans (le_of_eq ?_) (hS.nonedge k l h1 h2)
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · simp
  · exact Step.integral_conv _ _ (hlh k x) (hlh l y)

/-! ## Annuli and the bucket condition -/

lemma annulus_spec {x : ℝ} (hx : 1 ≤ x) :
    (3:ℝ) ^ annulus x ≤ x ∧ x < 3 ^ (annulus x + 1) := by
  unfold annulus
  have hl : 0 ≤ Real.logb 3 x := Real.logb_nonneg (by norm_num) hx
  have hx0 : 0 < x := by linarith
  constructor
  · calc (3:ℝ) ^ ⌊Real.logb 3 x⌋₊ = 3 ^ (⌊Real.logb 3 x⌋₊ : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ 3 ^ Real.logb 3 x := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hl)
      _ = x := Real.rpow_logb (by norm_num) (by norm_num) hx0
  · calc x = 3 ^ Real.logb 3 x := (Real.rpow_logb (by norm_num) (by norm_num) hx0).symm
      _ < 3 ^ ((⌊Real.logb 3 x⌋₊ + 1 : ℕ) : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by push_cast; exact Nat.lt_floor_add_one _)
      _ = 3 ^ (⌊Real.logb 3 x⌋₊ + 1) := Real.rpow_natCast _ _

/-- An edge whose (closed) sum interval is not inside `D_n` contributes nothing on `D_n`. -/
lemma conv_zero_of_not_E1 (hS : o.Spec inp R V Hh η ξ Nb) {v w : o.V} (hadj : o.adj v w)
    (hv : 1 ≤ (o.st v).lo) (hw : 1 ≤ (o.st w).lo) (hvl : (o.st v).lo ≤ (o.st v).hi)
    (hwl : (o.st w).lo ≤ (o.st w).hi) {n : ℕ}
    (hE : ¬ ((3:ℝ) ^ n ≤ (o.st v).lo + (o.st w).lo ∧ (o.st v).hi + (o.st w).hi < 3 ^ (n + 1)))
    {s : ℝ} (hs : s ∈ Ico ((3:ℝ) ^ n) (3 ^ (n + 1))) : (o.st v).conv (o.st w) s = 0 := by
  set u := (o.st v).lo + (o.st w).lo with hu
  set t := (o.st v).hi + (o.st w).hi with ht
  have hut : u ≤ t := by linarith
  have hb : o.bkt t = o.bkt u := hS.bkt_edge v w hadj t hut le_rfl
  have ha : annulus u = annulus t := hS.bkt_ann u t (by linarith) (by linarith) hb.symm
  have su := annulus_spec (show 1 ≤ u by linarith)
  have st := annulus_spec (show 1 ≤ t by linarith)
  rcases not_and_or.1 hE with h | h
  · push_neg at h
    have h1 : annulus u < n := by
      by_contra hc; push_neg at hc
      have : (3:ℝ) ^ n ≤ 3 ^ annulus u := pow_le_pow_right₀ (by norm_num) hc
      linarith [su.1]
    have h2 : (3:ℝ) ^ (annulus t + 1) ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    exact Step.conv_eq_zero_of_not_mem _ _ (Or.inr (by linarith [st.2, hs.1]))
  · push_neg at h
    have h1 : n + 1 ≤ annulus t := by
      by_contra hc; push_neg at hc
      have : (3:ℝ) ^ (annulus t + 1) ≤ 3 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [st.2]
    have h2 : (3:ℝ) ^ (n + 1) ≤ 3 ^ annulus u := pow_le_pow_right₀ (by norm_num) (by omega)
    exact Step.conv_eq_zero_of_not_mem _ _ (Or.inl (by linarith [su.1, hs.2]))

end gen

/-! ## The layers -/

section lay
variable {hRL : RLProp} {p : Par} {b : ℕ → ℕ}

lemma grid_of (hD : DensHyp hRL p b) (i : ℕ) : Grid (p.φ i) (p.ξ i) := by
  obtain ⟨h1, h2, h3⟩ := hD.fresh i
  exact ⟨h1, fun m => by
    obtain ⟨a, b', c, d, e⟩ := h3 m
    exact ⟨a, b', h2.le.trans c, e⟩⟩

lemma freshOK_of (hD : DensHyp hRL p b) (i : ℕ) : FreshOK (p.φ i) := by
  refine ⟨(hD.fresh i).2.1, fun m => ?_⟩
  have hg := grid_cell (grid_of hD i) m
  obtain ⟨_, _, h4, h5, _⟩ := (hD.fresh i).2.2 m
  exact ⟨hg.1, hg.2.2, hg.2.1, h4, h5⟩

lemma layOK (hD : DensHyp hRL p b) (i : ℕ) :
    LayOK (cst hRL p i) (i + p.i0 + 5) (p.ξ i) (b i) (b (i+1) + 30 * (i + p.i0 + 1))
      (lay hRL p b i) :=
  lay_spec hRL p hD.ξpos hD.Kc (freshOK_of hD) b (fun i => by have := hD.gap i; omega) i

lemma inp_ok (hD : DensHyp hRL p b) (i k : ℕ) (a : Fin ((lay hRL p b i).nIn k)) :
    (3:ℝ) ^ k ≤ ((lay hRL p b i).inp k a).lo ∧
      ((lay hRL p b i).inp k a).lo < ((lay hRL p b i).inp k a).hi ∧
      ((lay hRL p b i).inp k a).hi ≤ 3 ^ (k + 1) ∧ 0 < ((lay hRL p b i).inp k a).ht := by
  have h := layOK hD i
  obtain ⟨g1, g2, g3, g4, -⟩ := h.good k a
  refine ⟨g1, g2, g3, ?_⟩
  have := h.β0_pos
  have := sqrt3_pos k
  by_contra hc; push_neg at hc
  nlinarith

lemma out_ok (hD : DensHyp hRL p b) (i k : ℕ) (x : Fin ((lay hRL p b i).o.nOut k)) :
    (3:ℝ) ^ k ≤ ((lay hRL p b i).o.out k x).lo ∧
      ((lay hRL p b i).o.out k x).lo < ((lay hRL p b i).o.out k x).hi ∧
      ((lay hRL p b i).o.out k x).hi ≤ 3 ^ (k + 1) ∧ 0 < ((lay hRL p b i).o.out k x).ht := by
  have h := layOK hD i
  obtain ⟨s1, s2, s3⟩ := h.spec.sub k x
  have g := inp_ok hD i k ((lay hRL p b i).o.par k x)
  refine ⟨g.1.trans s1, s2, s3.trans g.2.2.1, ?_⟩
  have := h.η_pos
  have := sqrt3_pos k
  have := (h.spec.ht k x).1
  by_contra hc; push_neg at hc
  nlinarith

lemma inp_fresh (i k : ℕ) (hΛ : inΛ p b i k) (hnb : ∀ j, i = j + 1 → ¬ inB p b j k) :
    ∃ τ : Fin ((lay hRL p b i).nIn k) ≃ Fin (p.φ i).n,
      ∀ a, (lay hRL p b i).inp k a = ((p.φ i).st (τ a)).toAnn k := by
  cases i with
  | zero =>
    obtain ⟨e, h⟩ := lay_zero_inp hRL p b hΛ
    exact ⟨finCongr e, fun a => h a⟩
  | succ j =>
    obtain ⟨e, h⟩ := lay_succ_inp_fresh hRL p b (hnb j rfl) hΛ
    exact ⟨finCongr e, fun a => h a⟩

lemma inp_B (j k : ℕ) (h : inB p b j k) :
    ∃ σ : Fin ((lay hRL p b (j+1)).nIn k) ≃ Fin ((lay hRL p b j).o.nOut k) × Fin (p.Kc j),
      ∀ a, ((σ a).1 : ℕ) = a / p.Kc j ∧ (lay hRL p b (j+1)).inp k a =
        ((lay hRL p b j).o.out k (σ a).1).piece (p.Kc j) (σ a).2 := by
  obtain ⟨e, hf⟩ := lay_succ_inp_B hRL p b h
  refine ⟨(finCongr e).trans finProdFinEquiv.symm, fun a => ⟨?_, ?_⟩⟩
  · simp [finProdFinEquiv_symm_apply, Fin.coe_divNat]
  · rw [hf a]
    have h1 : (⟨a.1 / p.Kc j, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (e ▸ a.2) (Nat.mul_comm _ _))⟩ :
        Fin ((lay hRL p b j).o.nOut k)) = (((finCongr e).trans finProdFinEquiv.symm) a).1 := by
      ext; simp [finProdFinEquiv_symm_apply, Fin.coe_divNat]
    have h2 : a.1 % p.Kc j = ((((finCongr e).trans finProdFinEquiv.symm) a).2 : ℕ) := by
      simp [finProdFinEquiv_symm_apply, Fin.coe_modNat]
    rw [h1, h2]

end lay

end Dens
end Basis
