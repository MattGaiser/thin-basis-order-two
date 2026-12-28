import Basis.Asm.Layers

/-! # Specification of the layer recursion (BLUEPRINT.md A, B; S1) — helper for b2

Main result `lay_spec`: every layer `lay hRL p b i` gets inputs satisfying the hypotheses of
`RLProp` (constants `cst hRL p i`, annuli `[b i, b (i+1) + 30(i+i0+1))`) and its output satisfies
`RLOut.Spec` with the RL constants of `cst hRL p i`. Plus unfolding lemmas and piece additivity. -/

namespace Basis
open Classical

/-! ## Steps: pieces and scaling -/

namespace Step

lemma piece_sub (a : Step) {K m : ℕ} (hm : m < K) (h : a.lo < a.hi) :
    a.lo ≤ (a.piece K m).lo ∧ (a.piece K m).lo < (a.piece K m).hi ∧
      (a.piece K m).hi ≤ a.hi ∧ (a.piece K m).ht = a.ht := by
  have hK : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hd : 0 < a.hi - a.lo := by linarith
  have hmK : (m : ℝ) + 1 ≤ K := by exact_mod_cast hm
  refine ⟨?_, ?_, ?_, rfl⟩ <;> simp only [piece]
  · have : 0 ≤ (m : ℝ) * (a.hi - a.lo) / K := by positivity
    linarith
  · have : (m : ℝ) * (a.hi - a.lo) / K < (m + 1) * (a.hi - a.lo) / K :=
      div_lt_div_of_pos_right (by nlinarith) hK
    linarith
  · have : ((m : ℝ) + 1) * (a.hi - a.lo) / K ≤ a.hi - a.lo := by
      rw [div_le_iff₀ hK]; nlinarith
    linarith

/-- The `K` pieces of a step have total mass the mass of the step. -/
lemma sum_piece_mass (a : Step) {K : ℕ} (hK : 1 ≤ K) :
    ∑ m ∈ Finset.range K, (a.piece K m).mass = a.mass := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have : ∀ m : ℕ, (a.piece K m).mass = a.ht * (a.hi - a.lo) / K := fun m => by
    simp only [mass, piece]; field_simp; ring
  rw [Finset.sum_congr rfl (fun m _ => this m)]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mass]
  field_simp

private lemma clamp_aux {lo l h c : ℝ} (h1 : lo ≤ l) (h2 : l ≤ h) :
    max 0 (min h c - l) = min h (max lo c) - min l (max lo c) := by
  simp only [min_def, max_def]; split_ifs <;> linarith

/-- The `K` pieces of a step have total cdf the cdf of the step. -/
lemma sum_piece_cdf (a : Step) {K : ℕ} (hK : 1 ≤ K) (h : a.lo ≤ a.hi) (c : ℝ) :
    ∑ m ∈ Finset.range K, (a.piece K m).cdf c = a.cdf c := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  set f : ℕ → ℝ := fun m => min (a.lo + m * (a.hi - a.lo) / K) (max a.lo c)
  have hd : 0 ≤ a.hi - a.lo := by linarith
  have hlo : ∀ m : ℕ, a.lo ≤ a.lo + m * (a.hi - a.lo) / K := fun m => by
    have : 0 ≤ (m : ℝ) * (a.hi - a.lo) / K := by positivity
    linarith
  have hstep : ∀ m : ℕ, (a.piece K m).cdf c = a.ht * (f (m + 1) - f m) := fun m => by
    simp only [cdf, piece, f]
    push_cast
    rw [clamp_aux (hlo m)]
    have : (m : ℝ) * (a.hi - a.lo) / K ≤ (m + 1) * (a.hi - a.lo) / K :=
      div_le_div_of_nonneg_right (by nlinarith) hK0.le
    linarith
  simp only [hstep, ← Finset.mul_sum, Finset.sum_range_sub (f := f)]
  simp only [cdf, f]
  have e1 : a.lo + (K : ℝ) * (a.hi - a.lo) / K = a.hi := by field_simp; ring
  rw [e1, clamp_aux (le_refl a.lo) h]
  simp

/-- A sub-interval of a `Good` step with a controlled local height is `Good`. -/
lemma Good.of_sub {k : ℕ} {β B β' B' : ℝ} {a b : Step} (hb : b.Good k β B)
    (h1 : b.lo ≤ a.lo) (h2 : a.lo < a.hi) (h3 : a.hi ≤ b.hi)
    (hh1 : β' ≤ a.ht * √3 ^ k) (hh2 : a.ht * √3 ^ k ≤ B') : a.Good k β' B' :=
  ⟨hb.1.trans h1, h2, h3.trans hb.2.2.1, hh1, hh2⟩

lemma toAnn_good (s : Step) (k : ℕ) {β B : ℝ} (h1 : 1 ≤ s.lo) (h2 : s.lo < s.hi)
    (h3 : s.hi ≤ 3) (hβ : β ≤ s.ht) (hB : s.ht ≤ B) : (s.toAnn k).Good k β B := by
  have hp : (0 : ℝ) < 3 ^ k := by positivity
  have hs : √3 ^ k ≠ 0 := by positivity
  simp only [Good, toAnn, div_mul_cancel₀ _ hs]
  refine ⟨by nlinarith, by nlinarith, ?_, hβ, hB⟩
  rw [pow_succ]; nlinarith

end Step

/-! ## `rlConsts`, `cst`, `build` -/

theorem rlConsts_spec (hRL : RLProp) {R K : ℕ} {B0 β0 ξ : ℝ} (hR : 1 ≤ R) (hβ : 0 < β0)
    (hξ : 0 < ξ) :
    0 < (rlConsts hRL R K B0 β0 ξ).2.2.1 ∧
    ∀ (k0 k1 : ℕ) (nIn : ℕ → ℕ) (inp : (k : ℕ) → Fin (nIn k) → Step),
      (∀ k, nIn k ≤ K) → (∀ k, (k < k0 ∨ k1 ≤ k) → nIn k = 0) →
      (∀ k a, (inp k a).Good k β0 B0) →
      ∃ o : RLOut nIn, o.Spec inp R (rlConsts hRL R K B0 β0 ξ).1
        (rlConsts hRL R K B0 β0 ξ).2.1 (rlConsts hRL R K B0 β0 ξ).2.2.1 ξ
        (rlConsts hRL R K B0 β0 ξ).2.2.2 := by
  have h : 1 ≤ R ∧ 0 < β0 ∧ 0 < ξ := ⟨hR, hβ, hξ⟩
  simp only [rlConsts, dif_pos h]
  exact (hRL R K B0 β0 ξ h.1 h.2.1 h.2.2).choose_spec.choose_spec.choose_spec.choose_spec

/-- The constants of layer `i` are RL constants for its input bounds. -/
theorem cst_spec (hRL : RLProp) (p : Par) (hξ : ∀ i, 0 < p.ξ i) (i : ℕ)
    (hβ : 0 < (cst hRL p i).β0) :
    0 < (cst hRL p i).η ∧
    ∀ (k0 k1 : ℕ) (nIn : ℕ → ℕ) (inp : (k : ℕ) → Fin (nIn k) → Step),
      (∀ k, nIn k ≤ (cst hRL p i).K) → (∀ k, (k < k0 ∨ k1 ≤ k) → nIn k = 0) →
      (∀ k a, (inp k a).Good k (cst hRL p i).β0 (cst hRL p i).B0) →
      ∃ o : RLOut nIn, o.Spec inp (i + p.i0 + 5) (cst hRL p i).V (cst hRL p i).H
        (cst hRL p i).η (p.ξ i) (cst hRL p i).Nb := by
  cases i with
  | zero => rw [Nat.zero_add]; exact rlConsts_spec hRL (by omega) hβ (hξ 0)
  | succ i => exact rlConsts_spec hRL (by omega) hβ (hξ (i+1))

lemma cst_zero (hRL : RLProp) (p : Par) :
    (cst hRL p 0).K = (p.φ 0).n ∧ (cst hRL p 0).B0 = max 1 (p.φ 0).hi ∧
      (cst hRL p 0).β0 = (p.φ 0).lo := ⟨rfl, rfl, rfl⟩

lemma cst_succ (hRL : RLProp) (p : Par) (i : ℕ) :
    (cst hRL p (i+1)).K = max (p.φ (i+1)).n ((cst hRL p i).V * p.Kc i) ∧
    (cst hRL p (i+1)).B0 = max (max 1 (p.φ (i+1)).hi) (cst hRL p i).H ∧
    (cst hRL p (i+1)).β0 = min (p.φ (i+1)).lo (cst hRL p i).η := ⟨rfl, rfl, rfl⟩

/-- `build` keeps the given inputs; its output satisfies `Spec` whenever some output does. -/
theorem build_eq (R : ℕ) (c : Cst) (ξ : ℝ) (inp : (k : ℕ) → Σ n, (Fin n → Step)) :
    ∃ o : RLOut (fun k => (inp k).1),
      build R c ξ inp = ⟨fun k => (inp k).1, fun k => (inp k).2, o⟩ ∧
      ((∃ o' : RLOut (fun k => (inp k).1), o'.Spec (fun k => (inp k).2) R c.V c.H c.η ξ c.Nb) →
        o.Spec (fun k => (inp k).2) R c.V c.H c.η ξ c.Nb) := by
  by_cases h : ∃ o' : RLOut (fun k => (inp k).1), o'.Spec (fun k => (inp k).2) R c.V c.H c.η ξ c.Nb
  · exact ⟨h.choose, by simp only [build, dif_pos h], fun _ => h.choose_spec⟩
  · exact ⟨_, by simp only [build, dif_neg h]; rfl, fun h' => absurd h' h⟩

/-! ## Unfolding lemmas for the inputs -/

lemma lay_zero_eq (hRL : RLProp) (p : Par) (b : ℕ → ℕ) :
    ∃ o, lay hRL p b 0 = ⟨fun k => (firstIn p b k).1, fun k => (firstIn p b k).2, o⟩ :=
  ⟨_, (build_eq _ _ _ _).choose_spec.1⟩

lemma lay_succ_eq (hRL : RLProp) (p : Par) (b : ℕ → ℕ) (i : ℕ) :
    ∃ o, lay hRL p b (i+1) = ⟨fun k => (nextIn p b i (lay hRL p b i) k).1,
      fun k => (nextIn p b i (lay hRL p b i) k).2, o⟩ :=
  ⟨_, (build_eq _ _ _ _).choose_spec.1⟩

lemma lay_zero_nIn (hRL : RLProp) (p : Par) (b : ℕ → ℕ) (k : ℕ) :
    (lay hRL p b 0).nIn k = (firstIn p b k).1 := by
  obtain ⟨o, e⟩ := lay_zero_eq hRL p b; rw [e]

lemma lay_succ_nIn (hRL : RLProp) (p : Par) (b : ℕ → ℕ) (i k : ℕ) :
    (lay hRL p b (i+1)).nIn k = (nextIn p b i (lay hRL p b i) k).1 := by
  obtain ⟨o, e⟩ := lay_succ_eq hRL p b i; rw [e]

lemma nextIn_fst_B {p : Par} {b : ℕ → ℕ} {i k : ℕ} (L : Lay) (h : inB p b i k) :
    (nextIn p b i L k).1 = L.o.nOut k * p.Kc i := by
  unfold nextIn; rw [if_pos h]

lemma nextIn_fst_fresh {p : Par} {b : ℕ → ℕ} {i k : ℕ} (L : Lay) (h : ¬ inB p b i k)
    (h' : inΛ p b (i+1) k) : (nextIn p b i L k).1 = (p.φ (i+1)).n := by
  unfold nextIn; rw [if_neg h, if_pos h']

lemma nextIn_fst_out {p : Par} {b : ℕ → ℕ} {i k : ℕ} (L : Lay) (h : ¬ inB p b i k)
    (h' : ¬ inΛ p b (i+1) k) : (nextIn p b i L k).1 = 0 := by
  unfold nextIn; rw [if_neg h, if_neg h']

private lemma sigma_eq {n : ℕ} {f : Fin n → Step} {s : Σ n, (Fin n → Step)} (hs : s = ⟨n, f⟩) :
    ∃ e : s.1 = n, ∀ m : Fin s.1, s.2 m = f ⟨m.1, e ▸ m.2⟩ := by
  subst hs; exact ⟨rfl, fun _ => rfl⟩

/-- Inputs of layer `i+1` on the overlap `B i`: input `m` is piece `m % Kc i` of the layer-`i`
output vertex `⌊m / Kc i⌋`. -/
theorem lay_succ_inp_B (hRL : RLProp) (p : Par) (b : ℕ → ℕ) {i k : ℕ} (h : inB p b i k) :
    ∃ e : (lay hRL p b (i+1)).nIn k = (lay hRL p b i).o.nOut k * p.Kc i,
      ∀ m : Fin ((lay hRL p b (i+1)).nIn k), (lay hRL p b (i+1)).inp k m =
        ((lay hRL p b i).o.out k ⟨m.1 / p.Kc i, Nat.div_lt_of_lt_mul
          (lt_of_lt_of_eq (e ▸ m.2) (Nat.mul_comm _ _))⟩).piece (p.Kc i) (m.1 % p.Kc i) := by
  obtain ⟨o, e⟩ := lay_succ_eq hRL p b i
  rw [e]
  exact sigma_eq (f := fun m => ((lay hRL p b i).o.out k ⟨m.1 / p.Kc i, Nat.div_lt_of_lt_mul
    (lt_of_lt_of_eq m.2 (Nat.mul_comm _ _))⟩).piece (p.Kc i) (m.1 % p.Kc i))
    (by unfold nextIn; exact if_pos h)

/-- Inputs of layer `i+1` on `Λ (i+1) \ B i`: the fresh profile scaled to the annulus. -/
theorem lay_succ_inp_fresh (hRL : RLProp) (p : Par) (b : ℕ → ℕ) {i k : ℕ} (h : ¬ inB p b i k)
    (h' : inΛ p b (i+1) k) :
    ∃ e : (lay hRL p b (i+1)).nIn k = (p.φ (i+1)).n,
      ∀ m : Fin ((lay hRL p b (i+1)).nIn k),
        (lay hRL p b (i+1)).inp k m = ((p.φ (i+1)).st ⟨m.1, e ▸ m.2⟩).toAnn k := by
  obtain ⟨o, e⟩ := lay_succ_eq hRL p b i
  rw [e]
  exact sigma_eq (f := fun m => ((p.φ (i+1)).st m).toAnn k)
    (by unfold nextIn; rw [if_neg h, if_pos h'])

/-- Inputs of layer `0` on `Λ 0`. -/
theorem lay_zero_inp (hRL : RLProp) (p : Par) (b : ℕ → ℕ) {k : ℕ} (h : inΛ p b 0 k) :
    ∃ e : (lay hRL p b 0).nIn k = (p.φ 0).n,
      ∀ m : Fin ((lay hRL p b 0).nIn k),
        (lay hRL p b 0).inp k m = ((p.φ 0).st ⟨m.1, e ▸ m.2⟩).toAnn k := by
  obtain ⟨o, e⟩ := lay_zero_eq hRL p b
  rw [e]
  exact sigma_eq (f := fun m => ((p.φ 0).st m).toAnn k) (by unfold firstIn; rw [if_pos h])

/-! ## The specification -/

/-- Everything known about one layer `L` with constants `c`, horizon `R`, tolerance `ξ`,
annuli `[k0, k1)`. -/
structure LayOK (c : Cst) (R : ℕ) (ξ : ℝ) (k0 k1 : ℕ) (L : Lay) : Prop where
  β0_pos : 0 < c.β0
  η_pos : 0 < c.η
  card : ∀ k, L.nIn k ≤ c.K
  supp : ∀ k, (k < k0 ∨ k1 ≤ k) → L.nIn k = 0
  good : ∀ k a, (L.inp k a).Good k c.β0 c.B0
  spec : L.o.Spec L.inp R c.V c.H c.η ξ c.Nb

/-- Hypotheses on fresh profiles: steps of `[1,3]` with local heights in `[lo, hi]`, `lo > 0`. -/
def FreshOK (f : Fresh) : Prop :=
  0 < f.lo ∧ ∀ m, 1 ≤ (f.st m).lo ∧ (f.st m).lo < (f.st m).hi ∧ (f.st m).hi ≤ 3 ∧
    f.lo ≤ (f.st m).ht ∧ (f.st m).ht ≤ f.hi

private def GoodIn (k K : ℕ) (β0 B0 : ℝ) (s : Σ n, (Fin n → Step)) : Prop :=
  s.1 ≤ K ∧ ∀ a, (s.2 a).Good k β0 B0

private lemma fresh_goodIn {f : Fresh} (hf : FreshOK f) {k K : ℕ} {β0 B0 : ℝ}
    (hK : f.n ≤ K) (hβ : β0 ≤ f.lo) (hB : f.hi ≤ B0) :
    GoodIn k K β0 B0 ⟨f.n, fun m => (f.st m).toAnn k⟩ := by
  refine ⟨hK, fun m => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf.2 m
  exact Step.toAnn_good _ k h1 h2 h3 (hβ.trans h4) (h5.trans hB)

private lemma nextIn_goodIn {p : Par} {b : ℕ → ℕ} {i : ℕ} {L : Lay} {c : Cst} {R k0 k1 : ℕ}
    {ξ : ℝ} (hL : LayOK c R ξ k0 k1 L) (hKc : 1 ≤ p.Kc i) (hf : FreshOK (p.φ (i+1)))
    {K : ℕ} {β0 B0 : ℝ} (hK1 : (p.φ (i+1)).n ≤ K) (hK2 : c.V * p.Kc i ≤ K)
    (hβ1 : β0 ≤ (p.φ (i+1)).lo) (hβ2 : β0 ≤ c.η) (hB1 : (p.φ (i+1)).hi ≤ B0) (hB2 : c.H ≤ B0)
    (k : ℕ) : GoodIn k K β0 B0 (nextIn p b i L k) := by
  unfold nextIn
  split_ifs with h1 h2
  · refine ⟨(Nat.mul_le_mul_right _ (hL.spec.card k)).trans hK2, fun m => ?_⟩
    set x : Fin (L.o.nOut k) := ⟨m.1 / p.Kc i, Nat.div_lt_of_lt_mul
      (lt_of_lt_of_eq m.2 (Nat.mul_comm _ _))⟩
    obtain ⟨s1, s2, s3⟩ := hL.spec.sub k x
    obtain ⟨t1, t2⟩ := hL.spec.ht k x
    obtain ⟨q1, q2, q3, q4⟩ := Step.piece_sub (L.o.out k x) (Nat.mod_lt m.1 hKc) s2
    exact Step.Good.of_sub (hL.good k (L.o.par k x)) (s1.trans q1) q2 (q3.trans s3)
      (by rw [q4]; linarith) (by rw [q4]; linarith)
  · exact fresh_goodIn hf hK1 hβ1 hB1
  · exact ⟨Nat.zero_le _, fun a => a.elim0⟩

/-- **Layer specification.** Under natural hypotheses on the parameters, layer `i` gets inputs
satisfying the hypotheses of `RLProp` (constants `cst hRL p i`, annuli `[b i, b(i+1)+30(i+i0+1))`)
and its output satisfies `RLOut.Spec` with horizon `i + i0 + 5`. Only monotonicity of `b` is
needed (the blueprint's `b i + 200(i+i0+2) ≤ b (i+1)` implies it). -/
theorem lay_spec (hRL : RLProp) (p : Par) (hξ : ∀ i, 0 < p.ξ i) (hKc : ∀ i, 1 ≤ p.Kc i)
    (hφ : ∀ i, FreshOK (p.φ i)) (b : ℕ → ℕ) (hb : ∀ i, b i ≤ b (i+1)) :
    ∀ i, LayOK (cst hRL p i) (i + p.i0 + 5) (p.ξ i) (b i) (b (i+1) + 30 * (i + p.i0 + 1))
      (lay hRL p b i)
  | 0 => by
    have hβ : 0 < (cst hRL p 0).β0 := (hφ 0).1
    obtain ⟨ηp, hS⟩ := cst_spec hRL p hξ 0 hβ
    simp only [Nat.zero_add] at hS ⊢
    obtain ⟨o, e, hs⟩ := build_eq (p.i0 + 5) (cst hRL p 0) (p.ξ 0) (firstIn p b)
    have hg : ∀ k, GoodIn k (cst hRL p 0).K (cst hRL p 0).β0 (cst hRL p 0).B0 (firstIn p b k) := by
      intro k; unfold firstIn; split_ifs
      · exact fresh_goodIn (hφ 0) le_rfl le_rfl (le_max_right _ _)
      · exact ⟨Nat.zero_le _, fun a => a.elim0⟩
    have hz : ∀ k, (k < b 0 ∨ b 1 + 30 * (p.i0 + 1) ≤ k) → (firstIn p b k).1 = 0 := by
      intro k hk; unfold firstIn inΛ; rw [if_neg]; simp only [zero_add]; omega
    have e' : lay hRL p b 0 = ⟨_, _, o⟩ := e
    rw [e']
    exact ⟨hβ, ηp, fun k => (hg k).1, hz, fun k => (hg k).2,
      hs (hS _ _ _ _ (fun k => (hg k).1) hz (fun k => (hg k).2))⟩
  | i + 1 => by
    have ih := lay_spec hRL p hξ hKc hφ b hb i
    have hβ : 0 < (cst hRL p (i+1)).β0 := lt_min (hφ (i+1)).1 ih.η_pos
    obtain ⟨ηp, hS⟩ := cst_spec hRL p hξ (i+1) hβ
    obtain ⟨o, e, hs⟩ := build_eq (i + 1 + p.i0 + 5) (cst hRL p (i+1)) (p.ξ (i+1))
      (nextIn p b i (lay hRL p b i))
    have hg := nextIn_goodIn (b := b) (K := (cst hRL p (i+1)).K) (β0 := (cst hRL p (i+1)).β0)
      (B0 := (cst hRL p (i+1)).B0) ih (hKc i) (hφ (i+1)) (le_max_left _ _) (le_max_right _ _)
      (min_le_left _ _) (min_le_right _ _)
      (le_max_of_le_left (le_max_right _ _)) (le_max_right _ _)
    have hz : ∀ k, (k < b (i+1) ∨ b (i+1+1) + 30 * (i + 1 + p.i0 + 1) ≤ k) →
        (nextIn p b i (lay hRL p b i) k).1 = 0 := by
      intro k hk
      have := hb (i+1)
      exact nextIn_fst_out _ (by unfold inB; omega) (by unfold inΛ; omega)
    have e' : lay hRL p b (i+1) = ⟨_, _, o⟩ := e
    rw [e']
    exact ⟨hβ, ηp, fun k => (hg k).1, hz, fun k => (hg k).2,
      hs (hS _ _ _ _ (fun k => (hg k).1) hz (fun k => (hg k).2))⟩

end Basis
