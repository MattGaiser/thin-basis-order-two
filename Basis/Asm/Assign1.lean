import Basis.Asm.AssignSpec
import Basis.Asm.LayersSpec
import Basis.StepConv2

/-! # Stage D, part 1: context, flattened layer data, basic layer facts -/

namespace Basis
open Classical MeasureTheory

namespace Asg

/-- Everything stage D works with. -/
structure ACtx where
  hRL : RLProp
  p : Par
  b : ℕ → ℕ
  sp : ℕ → ℕ → ℕ → ℕ
  γ : ℕ → ℝ
  tD : ℝ

namespace ACtx
variable (C : ACtx)

/-- Hypotheses of `AssignProp`. -/
structure Hyp : Prop where
  dh : DensHyp C.hRL C.p C.b
  rq : ReqD C.hRL C.p C.sp C.γ
  tD : 0 < C.tD

/-! ## flattened layer data; a vertex of a layer is `u : ℕ × ℕ` (annulus, index) -/

noncomputable abbrev L (c : ℕ) : Lay := lay C.hRL C.p C.b c
noncomputable abbrev cs (c : ℕ) : Cst := cst C.hRL C.p c
abbrev I (c : ℕ) : ℕ := C.p.I c
noncomputable def nO (c k : ℕ) : ℕ := (C.L c).o.nOut k
def vld (c : ℕ) (u : ℕ × ℕ) : Prop := u.2 < C.nO c u.1
noncomputable def st (c : ℕ) (u : ℕ × ℕ) : Step :=
  if h : u.2 < C.nO c u.1 then (C.L c).o.out u.1 ⟨u.2, h⟩ else ⟨0, 1, 0⟩
def ad (c : ℕ) (u v : ℕ × ℕ) : Prop :=
  ∃ (h : u.2 < C.nO c u.1) (h' : v.2 < C.nO c v.1), (C.L c).o.adj ⟨u.1, ⟨u.2, h⟩⟩ ⟨v.1, ⟨v.2, h'⟩⟩
noncomputable def bk (c : ℕ) (s : ℝ) : ℕ := (C.L c).o.bkt s
noncomputable def eb (c : ℕ) (u v : ℕ × ℕ) : ℕ := C.bk c ((C.st c u).lo + (C.st c v).lo)
/-- input index of a vertex -/
noncomputable def pin (c : ℕ) (u : ℕ × ℕ) : ℕ :=
  if h : u.2 < C.nO c u.1 then ((C.L c).o.par u.1 ⟨u.2, h⟩).val else 0
/-- parent (layer `ℓ`) of a layer-`(ℓ+1)` vertex `u` with `inB ℓ u.1` -/
noncomputable def par (ℓ : ℕ) (u : ℕ × ℕ) : ℕ × ℕ := (u.1, C.pin (ℓ+1) u / C.p.Kc ℓ)
/-- sub-step index of a layer-`(ℓ+1)` vertex inside its parent -/
noncomputable def sig (ℓ : ℕ) (u : ℕ × ℕ) : ℕ := C.pin (ℓ+1) u % C.p.Kc ℓ
def inB (c k : ℕ) : Prop := Basis.inB C.p C.b c k
def Prim (c n : ℕ) : Prop := Basis.Prim C.p C.b c n
/-- local height (physical) -/
noncomputable def d (c : ℕ) (u : ℕ × ℕ) : ℝ := (C.st c u).ht
/-- target density of a final vertex -/
noncomputable def tt (c : ℕ) (u : ℕ × ℕ) : ℝ := (1 + 8 / (C.I c : ℝ)) * C.d c u
/-- flattened eligibility (E1–E3) -/
def el (c n : ℕ) (u v : ℕ × ℕ) : Prop :=
  C.ad c u v ∧ (3:ℝ) ^ n ≤ (C.st c u).lo + (C.st c v).lo ∧
  (C.st c u).hi + (C.st c v).hi < (3:ℝ) ^ (n+1) ∧
  (u.1 : ℤ) - v.1 ≤ C.I c ∧ (v.1 : ℤ) - u.1 ≤ C.I c ∧
  (∀ ℓ, c = ℓ + 1 → C.inB ℓ u.1 → C.inB ℓ v.1 → C.ad ℓ (C.par ℓ u) (C.par ℓ v))
/-- orientation (Def 5.1): refined first, else lexicographic -/
def ori (c : ℕ) (u v : ℕ × ℕ) : Prop :=
  (C.inB c u.1 ∧ ¬ C.inB c v.1) ∨
    ((C.inB c u.1 ↔ C.inB c v.1) ∧ (u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2 < v.2)))
/-- primary oriented edge of layer `c` for sum annulus `n` -/
def pe (c n : ℕ) (u v : ℕ × ℕ) : Prop := C.Prim c n ∧ C.el c n u v ∧ C.ori c u v

/-! ## layer specification -/

lemma freshOK (H : C.Hyp) (i : ℕ) : FreshOK (C.p.φ i) := by
  obtain ⟨h1, h2, h3⟩ := H.dh.fresh i
  refine ⟨h2, fun m => ?_⟩
  obtain ⟨e1, e2, e3, e4, _⟩ := h3 m
  have hn : (0:ℝ) < (C.p.φ i).n := by exact_mod_cast h1
  have hm : (m : ℝ) + 1 ≤ (C.p.φ i).n := by exact_mod_cast m.2
  refine ⟨?_, ?_, ?_, e3, e4⟩
  · rw [e1]; have : 0 ≤ 2 * (m : ℝ) / (C.p.φ i).n := by positivity
    linarith
  · rw [e1, e2]; have : 2 * (m : ℝ) / (C.p.φ i).n < 2 * ((m : ℝ) + 1) / (C.p.φ i).n :=
      div_lt_div_of_pos_right (by linarith) hn
    linarith
  · rw [e2]; have : 2 * ((m : ℝ) + 1) / (C.p.φ i).n ≤ 2 := by
      rw [div_le_iff₀ hn]; linarith
    linarith

lemma b_mono (H : C.Hyp) (i : ℕ) : C.b i ≤ C.b (i+1) := by
  have := H.dh.gap i; omega

lemma layOK (H : C.Hyp) (c : ℕ) :
    LayOK (C.cs c) (C.I c + 5) (C.p.ξ c) (C.b c) (C.b (c+1) + 30 * (c + C.p.i0 + 1)) (C.L c) :=
  lay_spec C.hRL C.p H.dh.ξpos H.dh.Kc (C.freshOK H) C.b (C.b_mono H) c

lemma spec (H : C.Hyp) (c : ℕ) :
    (C.L c).o.Spec (C.L c).inp (C.I c + 5) (C.cs c).V (C.cs c).H (C.cs c).η (C.p.ξ c) (C.cs c).Nb :=
  (C.layOK H c).spec

lemma η_pos (H : C.Hyp) (c : ℕ) : 0 < (C.cs c).η := (C.layOK H c).η_pos

lemma I_ge (H : C.Hyp) (c : ℕ) : 100 ≤ C.I c := by
  have := H.dh.i0; simp only [I, Par.I]; omega

lemma st_eq {c : ℕ} {u : ℕ × ℕ} (h : u.2 < C.nO c u.1) :
    C.st c u = (C.L c).o.out u.1 ⟨u.2, h⟩ := by simp [st, h]

/-- geometry of a vertex -/
lemma st_good (H : C.Hyp) {c : ℕ} {u : ℕ × ℕ} (h : C.vld c u) :
    (3:ℝ) ^ u.1 ≤ (C.st c u).lo ∧ (C.st c u).lo < (C.st c u).hi ∧
      (C.st c u).hi ≤ (3:ℝ) ^ (u.1 + 1) ∧
      (C.cs c).η ≤ (C.st c u).ht * √3 ^ u.1 ∧ (C.st c u).ht * √3 ^ u.1 ≤ (C.cs c).H := by
  rw [C.st_eq h]
  have hL := C.layOK H c
  obtain ⟨s1, s2, s3⟩ := hL.spec.sub u.1 ⟨u.2, h⟩
  obtain ⟨g1, -, g3, -, -⟩ := hL.good u.1 ((C.L c).o.par u.1 ⟨u.2, h⟩)
  obtain ⟨t1, t2⟩ := hL.spec.ht u.1 ⟨u.2, h⟩
  exact ⟨g1.trans s1, s2, s3.trans g3, t1, t2⟩

lemma d_pos (H : C.Hyp) {c : ℕ} {u : ℕ × ℕ} (h : C.vld c u) : 0 < C.d c u := by
  obtain ⟨-, -, -, h4, -⟩ := C.st_good H h
  have := C.η_pos H c
  have hs : 0 < √3 ^ u.1 := by positivity
  by_contra hc; push Not at hc
  have : (C.st c u).ht * √3 ^ u.1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hs.le
  unfold d at hc; linarith

lemma H_pos (H : C.Hyp) {c : ℕ} {u : ℕ × ℕ} (h : C.vld c u) : 0 < (C.cs c).H := by
  obtain ⟨-, -, -, h4, h5⟩ := C.st_good H h
  linarith [C.η_pos H c]

lemma d_le (H : C.Hyp) {c : ℕ} {u : ℕ × ℕ} (h : C.vld c u) :
    C.d c u ≤ (C.cs c).H / √3 ^ u.1 := by
  obtain ⟨-, -, -, -, h5⟩ := C.st_good H h
  rw [le_div_iff₀ (by positivity)]; exact h5

lemma d_ge (H : C.Hyp) {c : ℕ} {u : ℕ × ℕ} (h : C.vld c u) :
    (C.cs c).η / √3 ^ u.1 ≤ C.d c u := by
  obtain ⟨-, -, -, h4, -⟩ := C.st_good H h
  rw [div_le_iff₀ (by positivity)]; exact h4

lemma nO_le (H : C.Hyp) (c k : ℕ) : C.nO c k ≤ (C.cs c).V := (C.spec H c).card k

/-- no output where there is no input -/
lemma nO_zero (H : C.Hyp) {c k : ℕ} (hk : k < C.b c ∨ C.b (c+1) + 30 * (c + C.p.i0 + 1) ≤ k) :
    C.nO c k = 0 := by
  have h0 := (C.layOK H c).supp k hk
  by_contra hne
  have x : Fin (C.nO c k) := ⟨0, Nat.pos_of_ne_zero hne⟩
  have := ((C.L c).o.par k x).2
  omega

lemma ad_vld {c : ℕ} {u v : ℕ × ℕ} (h : C.ad c u v) : C.vld c u ∧ C.vld c v :=
  ⟨h.1, h.2.1⟩

lemma ad_symm (H : C.Hyp) {c : ℕ} {u v : ℕ × ℕ} (h : C.ad c u v) : C.ad c v u := by
  obtain ⟨h1, h2, h3⟩ := h; exact ⟨h2, h1, (C.spec H c).symm _ _ h3⟩

lemma ad_irrefl (H : C.Hyp) {c : ℕ} {u : ℕ × ℕ} : ¬ C.ad c u u := by
  rintro ⟨h1, h2, h3⟩; exact (C.spec H c).irrefl _ h3

lemma ad_ne (H : C.Hyp) {c : ℕ} {u v : ℕ × ℕ} (h : C.ad c u v) : u ≠ v := by
  rintro rfl; exact C.ad_irrefl H h

lemma ad_near (H : C.Hyp) {c : ℕ} {u v : ℕ × ℕ} (h : C.ad c u v) :
    (u.1 : ℤ) - v.1 ≤ C.I c + 5 ∧ (v.1 : ℤ) - u.1 ≤ C.I c + 5 := by
  obtain ⟨h1, h2, h3⟩ := h
  have := (C.spec H c).near _ _ h3; exact_mod_cast this

lemma eb_comm (c : ℕ) (u v : ℕ × ℕ) : C.eb c u v = C.eb c v u := by
  simp only [eb, add_comm]

/-- bucket of an edge contains its whole sum interval -/
lemma bk_edge (H : C.Hyp) {c : ℕ} {u v : ℕ × ℕ} (h : C.ad c u v) {s : ℝ}
    (h1 : (C.st c u).lo + (C.st c v).lo ≤ s) (h2 : s ≤ (C.st c u).hi + (C.st c v).hi) :
    C.bk c s = C.eb c u v := by
  obtain ⟨hu, hv, ha⟩ := h
  have := (C.spec H c).bkt_edge _ _ ha s
  simp only [RLOut.st, RLOut.eb] at this
  rw [C.st_eq hu, C.st_eq hv] at h1 h2
  simp only [bk, eb, C.st_eq hu, C.st_eq hv]
  exact this h1 h2

lemma matching (H : C.Hyp) {c : ℕ} {u v w : ℕ × ℕ} (h1 : C.ad c u v) (h2 : C.ad c u w)
    (he : C.eb c u v = C.eb c u w) : v = w := by
  obtain ⟨hu, hv, ha⟩ := h1
  obtain ⟨hu2, hw, hb⟩ := h2
  have := (C.spec H c).matching _ _ _ ha hb (by
    simp only [RLOut.eb, RLOut.st]; simp only [eb, bk, C.st_eq hu, C.st_eq hv, C.st_eq hw] at he
    exact he)
  have h3 := congrArg Sigma.fst this
  have h4 := congrArg (fun x => x.2.val) this
  simp at h3 h4
  exact Prod.ext h3 (by simpa using h4)

lemma common (H : C.Hyp) {c : ℕ} {v w v' w' : ℕ × ℕ} (h1 : C.ad c v w) (h2 : C.ad c v w')
    (h3 : C.ad c w v') (he : C.eb c v w' = C.eb c w v') : C.eb c v w' = C.eb c v w := by
  obtain ⟨hv, hw, ha⟩ := h1
  obtain ⟨hv2, hw', hb⟩ := h2
  obtain ⟨hw3, hv', hc⟩ := h3
  have := (C.spec H c).common _ _ _ _ ha hb hc (by
    simp only [RLOut.eb, RLOut.st]
    simp only [eb, bk, C.st_eq hv, C.st_eq hw, C.st_eq hw', C.st_eq hv'] at he; exact he)
  simp only [RLOut.eb, RLOut.st] at this
  simp only [eb, bk, C.st_eq hv, C.st_eq hw, C.st_eq hw']; exact this

/-! ## annuli -/

lemma annulus_eq {s : ℝ} {n : ℕ} (h1 : (3:ℝ) ^ n ≤ s) (h2 : s < 3 ^ (n+1)) : annulus s = n := by
  unfold annulus
  have hs : 0 < s := lt_of_lt_of_le (by positivity) h1
  rw [Nat.floor_eq_iff (Real.logb_nonneg (by norm_num) (le_trans (one_le_pow₀ (by norm_num)) h1))]
  constructor
  · rw [Real.le_logb_iff_rpow_le (by norm_num) hs]; exact_mod_cast h1
  · rw [Real.logb_lt_iff_lt_rpow (by norm_num) hs]; exact_mod_cast h2

lemma bk_ann (H : C.Hyp) {c : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : C.bk c s = C.bk c t) :
    annulus s = annulus t := (C.spec H c).bkt_ann s t hs ht h

lemma pow_strict {m n : ℕ} (h : (3:ℝ) ^ m < 3 ^ (n+1)) : m ≤ n := by
  by_contra hc; push Not at hc
  have : (3:ℝ) ^ (n+1) ≤ 3 ^ m := pow_le_pow_right₀ (by norm_num) hc
  linarith

/-- annuli of an eligible pair: `max ≥ n-1`, both `≤ n` -/
lemma el_ann (H : C.Hyp) {c n : ℕ} {u v : ℕ × ℕ} (h : C.el c n u v) :
    u.1 ≤ n ∧ v.1 ≤ n ∧ n ≤ u.1 + C.I c + 1 ∧ n ≤ v.1 + C.I c + 1 := by
  obtain ⟨hu, hv⟩ := C.ad_vld h.1
  obtain ⟨a1, a2, a3, -, -⟩ := C.st_good H hu
  obtain ⟨b1, b2, b3, -, -⟩ := C.st_good H hv
  obtain ⟨-, e1, e2, e3, e4, -⟩ := h
  have : (0:ℝ) < 3 ^ v.1 := by positivity
  have : (0:ℝ) < 3 ^ u.1 := by positivity
  have hu' : u.1 ≤ n := pow_strict (by linarith)
  have hv' : v.1 ≤ n := pow_strict (by linarith)
  have hmax : n ≤ max u.1 v.1 + 1 := by
    by_contra hc; push Not at hc
    have h1 : (3:ℝ) ^ (u.1 + 1) ≤ 3 ^ (max u.1 v.1 + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (3:ℝ) ^ (v.1 + 1) ≤ 3 ^ (max u.1 v.1 + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (3:ℝ) ^ (max u.1 v.1 + 2) ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    have h4 : (3:ℝ) ^ (max u.1 v.1 + 2) = 3 * 3 ^ (max u.1 v.1 + 1) := by ring
    have : (0:ℝ) < 3 ^ (max u.1 v.1 + 1) := by positivity
    linarith
  refine ⟨hu', hv', ?_, ?_⟩ <;> omega

lemma el_sum_ann (H : C.Hyp) {c n : ℕ} {u v : ℕ × ℕ} (h : C.el c n u v) :
    annulus ((C.st c u).lo + (C.st c v).lo) = n := by
  obtain ⟨hu, hv⟩ := C.ad_vld h.1
  have := C.st_good H hu; have := C.st_good H hv
  exact annulus_eq h.2.1 (by linarith [h.2.2.1])

lemma el_symm (H : C.Hyp) {c n : ℕ} {u v : ℕ × ℕ} (h : C.el c n u v) : C.el c n v u := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨C.ad_symm H h1, by linarith, by linarith, h5, h4, fun ℓ hc hv hu =>
    C.ad_symm H (h6 ℓ hc hu hv)⟩

lemma el_n_unique (H : C.Hyp) {c n n' : ℕ} {u v : ℕ × ℕ} (h : C.el c n u v) (h' : C.el c n' u v) :
    n = n' := by
  rw [← C.el_sum_ann H h, C.el_sum_ann H h']

lemma ori_asymm {c : ℕ} {u v : ℕ × ℕ} (h : C.ori c u v) : ¬ C.ori c v u := by
  unfold ori at *
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rintro (⟨h3, h4⟩ | ⟨h3, h4⟩) <;> first | tauto | omega

end ACtx
end Asg
end Basis
