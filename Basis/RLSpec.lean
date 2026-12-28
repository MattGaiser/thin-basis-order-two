import Basis.RLDep

/-! # The output of the replacement and its specification (b1). -/

noncomputable section
namespace Basis
namespace RL
namespace Cfg
open Classical
variable (c : Cfg)

lemma convK_symm (ω : c.Ω) (k l : ℕ) : c.convK ω k l = c.convK ω l k := by
  unfold convK perr
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro a _
  congr 1; funext s; congr 1
  rw [Step.conv_comm, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro x _
  exact Step.conv_comm _ _ _

lemma NE_symm (ω : c.Ω) (k l : ℕ) : c.NE ω k l = c.NE ω l k := by
  unfold NE
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro x _
  have : c.adj ω ⟨l, y⟩ ⟨k, x⟩ ↔ c.adj ω ⟨k, x⟩ ⟨l, y⟩ :=
    ⟨fun h => c.adj_symm ω h, fun h => c.adj_symm ω h⟩
  rw [if_congr this rfl rfl, mul_comm]

/-- the output structure -/
def out (ω : c.Ω) : RLOut c.nIn where
  nOut k := Fintype.card (c.Vtx k)
  out k i := c.vstep ω (c.dec k i)
  par k i := (c.dec k i).1.1
  adj v w := c.adj ω ⟨v.1, c.dec v.1 v.2⟩ ⟨w.1, c.dec w.1 w.2⟩
  bkt := c.bkt

lemma dec_inj (k : ℕ) : Function.Injective (c.dec k) := (Fintype.equivFin (c.Vtx k)).symm.injective

lemma decG_inj {v w : Σ k, Fin (Fintype.card (c.Vtx k))}
    (h : (⟨v.1, c.dec v.1 v.2⟩ : c.GV) = ⟨w.1, c.dec w.1 w.2⟩) : v = w := by
  obtain ⟨a, i⟩ := v
  obtain ⟨b, j⟩ := w
  simp only [Sigma.mk.inj_iff] at h
  obtain ⟨rfl, h2⟩ := h
  have := c.dec_inj a (eq_of_heq h2)
  rw [this]

lemma sum_dec (k : ℕ) (g : c.Vtx k → ℝ) :
    ∑ i : Fin (Fintype.card (c.Vtx k)), g (c.dec k i) = ∑ v : c.Vtx k, g v :=
  Equiv.sum_comp (Fintype.equivFin (c.Vtx k)).symm g

lemma sum_dec_filter {k : ℕ} (a : Fin (c.nIn k)) (g : c.Vtx k → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (c.Vtx k)) => (c.dec k i).1.1 = a),
      g (c.dec k i) = ∑ v ∈ c.ch a, g v := by
  rw [Finset.sum_filter]
  exact (c.sum_dec k (fun v => if v.1.1 = a then g v else 0)).trans (Finset.sum_filter _ _).symm

section SpecFields
variable (ω : c.Ω) {β0 B0 ξ : ℝ} (hβ : 0 < β0) (hgood : ∀ k a, (c.inp k a).Good k β0 B0)

lemma spec_card (k : ℕ) : (c.out ω).nOut k ≤ c.K * (2 * c.L) * c.t * c.n := by
  have := c.Vtx_card k
  show Fintype.card (c.Vtx k) ≤ _
  exact_mod_cast this

lemma spec_sub (k : ℕ) (i : Fin ((c.out ω).nOut k)) :
    (c.inp k ((c.out ω).par k i)).lo ≤ ((c.out ω).out k i).lo ∧
      ((c.out ω).out k i).lo < ((c.out ω).out k i).hi ∧
      ((c.out ω).out k i).hi ≤ (c.inp k ((c.out ω).par k i)).hi := by
  show (c.inp k (c.dec k i).1.1).lo ≤ (c.vstep ω (c.dec k i)).lo ∧ _ ∧ _
  set x := c.dec k i
  have hu := (c.used_iff x.1.1 x.1.2.1).1 x.2
  have h1 := c.vstep_lo_ge ω x
  have h2 := c.vstep_hi_le ω x
  have h3 := c.vstep_lo_lt_hi ω x
  simp only [xm] at hu
  push_cast at hu
  exact ⟨hu.1.trans h1, h3, h2.trans hu.2⟩

include hgood in
lemma spec_ht (k : ℕ) (i : Fin ((c.out ω).nOut k)) :
    β0 * c.Q / (c.n * c.t) ≤ ((c.out ω).out k i).ht * √3 ^ k ∧
      ((c.out ω).out k i).ht * √3 ^ k ≤ B0 * c.Q / (c.n * c.t) := by
  show β0 * c.Q / (c.n * c.t) ≤ (c.vstep ω (c.dec k i)).ht * √3 ^ k ∧
    (c.vstep ω (c.dec k i)).ht * √3 ^ k ≤ B0 * c.Q / (c.n * c.t)
  set x := c.dec k i
  obtain ⟨-, -, -, g1, g2⟩ := hgood k x.1.1
  have e : (c.vstep ω x).ht * √3 ^ k = ((c.inp k x.1.1).ht * √3 ^ k) * (c.Q / (c.n * c.t)) := by
    simp only [vstep, cell, vht]; ring
  rw [e]
  have hq : 0 ≤ (c.Q:ℝ) / (c.n * c.t) := by positivity
  constructor
  · calc β0 * c.Q / (c.n * c.t) = β0 * (c.Q / (c.n * c.t)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right g1 hq
  · calc _ ≤ B0 * (c.Q / (c.n * c.t)) := mul_le_mul_of_nonneg_right g2 hq
      _ = _ := by ring

include hβ hgood in
lemma spec_mass (k : ℕ) (a : Fin (c.nIn k)) :
    ∑ x ∈ Finset.univ.filter (fun x => (c.out ω).par k x = a), ((c.out ω).out k x).mass ≤
      (c.inp k a).mass := by
  obtain ⟨g0, g1, g2, -, -⟩ := hgood k a
  have := c.input_mass ω a g0 g1.le g2 (c.good_ht_nonneg (hgood k a) hβ)
  show ∑ i ∈ Finset.univ.filter (fun i => (c.dec k i).1.1 = a), (c.vstep ω (c.dec k i)).mass ≤ _
  rw [c.sum_dec_filter a (fun v => (c.vstep ω v).mass)]
  exact this

include hβ hgood in
lemma spec_cdf (hLc : 3 * c.K * B0 / c.L ≤ ξ) (hB0 : 0 ≤ B0) (k : ℕ) :
    ∃ ε : Fin (c.nIn k) → ℝ, (∑ a, ε a ≤ ξ * √3 ^ k) ∧ ∀ a x,
      |(c.inp k a).cdf x - ∑ i ∈ Finset.univ.filter (fun i => (c.out ω).par k i = a),
        ((c.out ω).out k i).cdf x| ≤ ε a := by
  have hL : (0:ℝ) < c.L := by exact_mod_cast c.hL
  refine ⟨fun a => 3 * (c.inp k a).ht * (3 ^ k / c.L), ?_, ?_⟩
  · calc ∑ a, 3 * (c.inp k a).ht * (3 ^ k / c.L) ≤ ∑ _a : Fin (c.nIn k), 3 * B0 * √3 ^ k / c.L := by
          apply Finset.sum_le_sum; intro a _
          have := c.good_pow_ht (hgood k a) hβ
          rw [show 3 * (c.inp k a).ht * (3 ^ k / c.L) = 3 * (3 ^ k * (c.inp k a).ht) / c.L by ring]
          exact div_le_div_of_nonneg_right (by linarith) hL.le
      _ = (c.nIn k : ℝ) * (3 * B0 * √3 ^ k / c.L) := by simp
      _ ≤ c.K * (3 * B0 * √3 ^ k / c.L) := by
          have : (c.nIn k : ℝ) ≤ c.K := by exact_mod_cast c.hnIn k
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = (3 * c.K * B0 / c.L) * √3 ^ k := by ring
      _ ≤ ξ * √3 ^ k := mul_le_mul_of_nonneg_right hLc (by positivity)
  · intro a x
    obtain ⟨g0, g1, g2, -, -⟩ := hgood k a
    show |(c.inp k a).cdf x - ∑ i ∈ Finset.univ.filter (fun i => (c.dec k i).1.1 = a),
      (c.vstep ω (c.dec k i)).cdf x| ≤ _
    rw [c.sum_dec_filter a (fun v => (c.vstep ω v).cdf x)]
    exact c.input_cdf_err ω a g0 g1.le g2 (c.good_ht_nonneg (hgood k a) hβ) x

lemma spec_conv_eq (k l : ℕ) :
    ∑ a : Fin (c.nIn k), ∑ b : Fin (c.nIn l), ∫ s, |(c.inp k a).conv (c.inp l b) s -
        ∑ x ∈ Finset.univ.filter (fun x => (c.out ω).par k x = a),
        ∑ y ∈ Finset.univ.filter (fun y => (c.out ω).par l y = b),
          ((c.out ω).out k x).conv ((c.out ω).out l y) s| = c.convK ω k l := by
  have key : ∀ (a : Fin (c.nIn k)) (b : Fin (c.nIn l)) (s : ℝ),
      ∑ x ∈ Finset.univ.filter (fun x => (c.out ω).par k x = a),
      ∑ y ∈ Finset.univ.filter (fun y => (c.out ω).par l y = b),
        ((c.out ω).out k x).conv ((c.out ω).out l y) s =
      ∑ x ∈ c.ch a, ∑ y ∈ c.ch b, (c.vstep ω x).conv (c.vstep ω y) s := by
    intro a b s
    show ∑ x ∈ Finset.univ.filter (fun i => (c.dec k i).1.1 = a),
        ∑ y ∈ Finset.univ.filter (fun j => (c.dec l j).1.1 = b),
          (c.vstep ω (c.dec k x)).conv (c.vstep ω (c.dec l y)) s = _
    rw [c.sum_dec_filter a (fun v => ∑ y ∈ Finset.univ.filter (fun j => (c.dec l j).1.1 = b),
      (c.vstep ω v).conv (c.vstep ω (c.dec l y)) s)]
    exact Finset.sum_congr rfl fun v _ =>
      c.sum_dec_filter b (fun w => (c.vstep ω v).conv (c.vstep ω w) s)
  simp only [key]
  rfl

lemma spec_NE_eq (k l : ℕ) :
    ∑ x : Fin ((c.out ω).nOut k), ∑ y : Fin ((c.out ω).nOut l),
      (if (c.out ω).adj ⟨k, x⟩ ⟨l, y⟩ then 0 else ((c.out ω).out k x).mass * ((c.out ω).out l y).mass)
      = c.NE ω k l := by
  show ∑ x : Fin (Fintype.card (c.Vtx k)), ∑ y : Fin (Fintype.card (c.Vtx l)),
    (if c.adj ω ⟨k, c.dec k x⟩ ⟨l, c.dec l y⟩ then 0 else
      (c.vstep ω (c.dec k x)).mass * (c.vstep ω (c.dec l y)).mass) = _
  rw [c.sum_dec k (fun v => ∑ y : Fin (Fintype.card (c.Vtx l)),
    (if c.adj ω ⟨k, v⟩ ⟨l, c.dec l y⟩ then 0 else (c.vstep ω v).mass * (c.vstep ω (c.dec l y)).mass))]
  unfold NE
  exact Finset.sum_congr rfl fun v _ => c.sum_dec l (fun w => (if c.adj ω ⟨k, v⟩ ⟨l, w⟩ then 0 else
      (c.vstep ω v).mass * (c.vstep ω w).mass))

lemma spec_symm (v w) (h : (c.out ω).adj v w) : (c.out ω).adj w v := by
  change c.adj ω ⟨v.1, c.dec v.1 v.2⟩ ⟨w.1, c.dec w.1 w.2⟩ at h
  exact c.adj_symm ω h

lemma spec_irrefl (v) : ¬ (c.out ω).adj v v := by
  change ¬ c.adj ω ⟨v.1, c.dec v.1 v.2⟩ ⟨v.1, c.dec v.1 v.2⟩
  exact c.adj_irrefl ω _

lemma spec_near (v w) (h : (c.out ω).adj v w) :
    (v.1 : ℤ) - w.1 ≤ c.R ∧ (w.1 : ℤ) - v.1 ≤ c.R := by
  change c.adj ω ⟨v.1, c.dec v.1 v.2⟩ ⟨w.1, c.dec w.1 w.2⟩ at h
  exact ⟨h.1.2.1, h.1.2.2.1⟩

lemma spec_bkt_edge (v w) (h : (c.out ω).adj v w) (s : ℝ)
    (h1 : ((c.out ω).st v).lo + ((c.out ω).st w).lo ≤ s)
    (h2 : s ≤ ((c.out ω).st v).hi + ((c.out ω).st w).hi) : (c.out ω).bkt s = (c.out ω).eb v w := by
  change c.adj ω ⟨v.1, c.dec v.1 v.2⟩ ⟨w.1, c.dec w.1 w.2⟩ at h
  exact c.bkt_edge ω h.1 s h1 h2

lemma spec_matching (v w w') (h : (c.out ω).adj v w) (h' : (c.out ω).adj v w')
    (he : (c.out ω).eb v w = (c.out ω).eb v w') : w = w' := by
  change c.adj ω ⟨v.1, c.dec v.1 v.2⟩ ⟨w.1, c.dec w.1 w.2⟩ at h
  change c.adj ω ⟨v.1, c.dec v.1 v.2⟩ ⟨w'.1, c.dec w'.1 w'.2⟩ at h'
  exact c.decG_inj (c.adj_matching ω h h' he)

lemma spec_common (v w v' w') (h : (c.out ω).adj v w) (h1 : (c.out ω).adj v w')
    (h2 : (c.out ω).adj w v') (he : (c.out ω).eb v w' = (c.out ω).eb w v') :
    (c.out ω).eb v w' = (c.out ω).eb v w := by
  change c.adj ω ⟨v.1, c.dec v.1 v.2⟩ ⟨w.1, c.dec w.1 w.2⟩ at h
  change c.adj ω ⟨v.1, c.dec v.1 v.2⟩ ⟨w'.1, c.dec w'.1 w'.2⟩ at h1
  change c.adj ω ⟨w.1, c.dec w.1 w.2⟩ ⟨v'.1, c.dec v'.1 v'.2⟩ at h2
  change c.ebk ω ⟨v.1, c.dec v.1 v.2⟩ ⟨w'.1, c.dec w'.1 w'.2⟩ =
    c.ebk ω ⟨w.1, c.dec w.1 w.2⟩ ⟨v'.1, c.dec v'.1 v'.2⟩ at he
  change c.ebk ω ⟨v.1, c.dec v.1 v.2⟩ ⟨w'.1, c.dec w'.1 w'.2⟩ =
    c.ebk ω ⟨v.1, c.dec v.1 v.2⟩ ⟨w.1, c.dec w.1 w.2⟩
  exact c.adj_common ω h h1 h2 he

lemma spec_bkt_count (n : ℕ) : ∃ B : Finset ℕ, B.card ≤ c.M ∧
    ∀ s, 0 < s → annulus s = n → (c.out ω).bkt s ∈ B := by
  refine ⟨Finset.Ico (n * c.M) (n * c.M + c.M), by simp, fun s hs hn => ?_⟩
  show c.bkt s ∈ _
  rw [Finset.mem_Ico, bkt_eq, hn]
  have := c.roff_lt s hs
  omega

end SpecFields

theorem out_spec (ω : c.Ω) {β0 B0 ξ : ℝ} (hβ : 0 < β0) (hB0 : 0 ≤ B0)
    (hgood : ∀ k a, (c.inp k a).Good k β0 B0) (hLc : 3 * c.K * B0 / c.L ≤ ξ)
    (hconv : ∀ k l, l ≤ k → k ≤ l + c.R → c.convK ω k l ≤ ξ * (√3 ^ k * √3 ^ l))
    (hNE : ∀ k l, l ≤ k → k ≤ l + c.R → c.NE ω k l ≤ ξ * (√3 ^ k * √3 ^ l)) :
    (c.out ω).Spec c.inp c.R (c.K * (2 * c.L) * c.t * c.n) (B0 * c.Q / (c.n * c.t))
      (β0 * c.Q / (c.n * c.t)) ξ c.M := by
  refine ⟨c.spec_card ω, c.spec_sub ω, c.spec_ht ω hgood, c.spec_mass ω hβ hgood,
    c.spec_cdf ω hβ hgood hLc hB0, ?_, c.spec_symm ω, c.spec_irrefl ω,
    c.spec_near ω, ?_, fun s t hs ht h => c.bkt_ann s t hs ht h, c.spec_bkt_count ω,
    c.spec_bkt_edge ω, c.spec_matching ω, c.spec_common ω⟩
  · intro k l h1 h2
    rw [c.spec_conv_eq ω k l, pow_add]
    rcases le_total l k with h | h
    · exact hconv k l h (by omega)
    · rw [c.convK_symm, mul_comm (√3 ^ k)]; exact hconv l k h (by omega)
  · intro k l h1 h2
    rw [c.spec_NE_eq ω k l, pow_add]
    rcases le_total l k with h | h
    · exact hNE k l h (by omega)
    · rw [c.NE_symm, mul_comm (√3 ^ k)]; exact hNE l k h (by omega)

end Cfg
end RL
end Basis
