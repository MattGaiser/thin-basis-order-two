import Basis.RLDefs

/-! # Deterministic properties of the replacement construction (b1). -/

open MeasureTheory

noncomputable section
namespace Basis

lemma annulus_lt (x : ℝ) (hx : 0 < x) : x < 3 ^ (annulus x + 1) := by
  unfold annulus
  rcases le_or_gt 0 (Real.logb 3 x) with h | h
  · have h1 := Nat.lt_floor_add_one (Real.logb 3 x)
    have : x = (3:ℝ) ^ (Real.logb 3 x) := (Real.rpow_logb (by norm_num) (by norm_num) hx).symm
    calc x = (3:ℝ) ^ (Real.logb 3 x) := this
      _ < (3:ℝ) ^ ((⌊Real.logb 3 x⌋₊ + 1 : ℕ) : ℝ) := by
          apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num); push_cast; exact h1
      _ = _ := Real.rpow_natCast _ _
  · have h0 : ⌊Real.logb 3 x⌋₊ = 0 := Nat.floor_eq_zero.2 (by linarith)
    rw [h0]
    have : x < 1 := by
      by_contra hc; push_neg at hc
      have := Real.logb_nonneg (b := 3) (by norm_num) hc
      linarith
    norm_num; linarith

lemma annulus_le (x : ℝ) (hx : 1 ≤ x) : (3:ℝ) ^ annulus x ≤ x := by
  unfold annulus
  have h0 : 0 ≤ Real.logb 3 x := Real.logb_nonneg (by norm_num) hx
  have h1 := Nat.floor_le h0
  have : x = (3:ℝ) ^ (Real.logb 3 x) := (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
  conv_rhs => rw [this]
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h1

lemma annulus_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) : annulus x ≤ annulus y := by
  have h1 := annulus_le x hx
  have h2 := annulus_lt y (by linarith)
  by_contra hc
  push_neg at hc
  have : (3:ℝ) ^ (annulus y + 1) ≤ 3 ^ annulus x := pow_le_pow_right₀ (by norm_num) hc
  linarith

namespace RL
namespace Cfg
open Classical
variable (c : Cfg)

/-- the in-annulus bucket offset -/
def roff (s : ℝ) : ℕ :=
  ⌊(s * c.L * c.Q - 3 ^ annulus s * c.L * c.Q) / (c.B * 3 ^ annulus s)⌋₊

lemma bkt_eq (s : ℝ) : c.bkt s = annulus s * c.M + c.roff s := rfl

lemma roff_lt (s : ℝ) (hs : 0 < s) : c.roff s < c.M := by
  unfold roff M
  have hB : (0:ℝ) < c.B := by exact_mod_cast c.hB
  have hL : (0:ℝ) < c.L := by exact_mod_cast c.hL
  have hQ : (0:ℝ) < c.Q := by exact_mod_cast c.hQ
  have h3 : (0:ℝ) < 3 ^ annulus s := by positivity
  have hlt := annulus_lt s hs
  rw [pow_succ] at hlt
  have key : (s * c.L * c.Q - 3 ^ annulus s * c.L * c.Q) / (c.B * 3 ^ annulus s) ≤
      ((2 * c.L * c.Q : ℕ) : ℝ) / c.B := by
    rw [div_le_div_iff₀ (by positivity) hB]
    push_cast
    have := mul_lt_mul_of_pos_right hlt (mul_pos hL hQ)
    have e : (s * c.L * c.Q - 3 ^ annulus s * c.L * c.Q) * c.B =
      c.B * (s * (c.L * c.Q)) - c.B * (3 ^ annulus s * c.L * c.Q) := by ring
    have e2 : (2:ℝ) * c.L * c.Q * (c.B * 3 ^ annulus s) = c.B * (3 ^ annulus s * 3 * (c.L * c.Q))
      - c.B * (3 ^ annulus s * c.L * c.Q) := by ring
    rw [e, e2]
    have := mul_lt_mul_of_pos_left this hB
    linarith
  have h1 := Nat.floor_mono key
  rw [Nat.floor_div_eq_div] at h1
  omega

lemma bkt_div (s : ℝ) (hs : 0 < s) : c.bkt s / c.M = annulus s := by
  rw [bkt_eq, Nat.add_comm, Nat.add_mul_div_right _ _ (show 0 < c.M from Nat.succ_pos _),
    Nat.div_eq_of_lt (c.roff_lt s hs), zero_add]

lemma bkt_ann (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (h : c.bkt s = c.bkt t) :
    annulus s = annulus t := by
  rw [← c.bkt_div s hs, ← c.bkt_div t ht, h]

lemma bkt_mono {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) : c.bkt s ≤ c.bkt t := by
  have ha := annulus_mono hs hst
  rcases Nat.lt_or_eq_of_le ha with h | h
  · have h1 := c.roff_lt s (by linarith)
    rw [bkt_eq, bkt_eq]
    have : annulus s * c.M + c.M ≤ annulus t * c.M := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
    omega
  · rw [bkt_eq, bkt_eq, h]
    apply Nat.add_le_add_left
    unfold roff
    rw [h]
    apply Nat.floor_mono
    apply div_le_div_of_nonneg_right _ (by have := c.hB; positivity)
    have : (0:ℝ) ≤ c.L * c.Q := by positivity
    nlinarith

/-- `Fin`-indexing of the vertices of annulus `k`. -/
def dec (k : ℕ) (i : Fin (Fintype.card (c.Vtx k))) : c.Vtx k := (Fintype.equivFin (c.Vtx k)).symm i

lemma vstep_lo_ge (ω : c.Ω) {k : ℕ} (x : c.Vtx k) : (3:ℝ) ^ k * (1 + (x.1.2.1 : ℝ) / c.L) ≤ (c.vstep ω x).lo := by
  have hL : (0:ℝ) < c.L := by exact_mod_cast c.hL
  have hQ : (0:ℝ) < c.Q := by exact_mod_cast c.hQ
  simp only [vstep, cell, vN, Ncoord]
  rw [le_div_iff₀ (by positivity)]
  push_cast
  have : (0:ℝ) ≤ (c.vidx ω x : ℝ) := Nat.cast_nonneg _
  have h3 : (0:ℝ) ≤ 3 ^ k := by positivity
  field_simp
  nlinarith

lemma vstep_hi_le (ω : c.Ω) {k : ℕ} (x : c.Vtx k) :
    (c.vstep ω x).hi ≤ (3:ℝ) ^ k * (1 + ((x.1.2.1 : ℝ) + 1) / c.L) := by
  have hL : (0:ℝ) < c.L := by exact_mod_cast c.hL
  have hQ : (0:ℝ) < c.Q := by exact_mod_cast c.hQ
  have hi : (c.vidx ω x : ℝ) + 1 ≤ c.Q := by exact_mod_cast c.idx_lt k _ _
  simp only [vstep, cell, vN, Ncoord]
  rw [← add_div, div_le_iff₀ (by positivity)]
  push_cast
  have h3 : (0:ℝ) ≤ 3 ^ k := by positivity
  field_simp
  nlinarith

lemma vstep_lo_lt_hi (ω : c.Ω) {k : ℕ} (x : c.Vtx k) : (c.vstep ω x).lo < (c.vstep ω x).hi := by
  simp only [vstep, cell]
  have : (0:ℝ) < 3 ^ k / (c.L * c.Q) := by have := c.hL; have := c.hQ; positivity
  linarith

lemma vstep_lo_ge_one (ω : c.Ω) {k : ℕ} (x : c.Vtx k) : 1 ≤ (c.vstep ω x).lo := by
  have h := c.vstep_lo_ge ω x
  have : (1:ℝ) ≤ 3 ^ k * (1 + (x.1.2.1 : ℝ) / c.L) := by
    have h1 : (1:ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
    have h2 : (0:ℝ) ≤ (x.1.2.1 : ℝ) / c.L := by positivity
    nlinarith
  linarith

lemma pre_symm (ω : c.Ω) {v w : c.GV} (h : c.pre ω v w) : c.pre ω w v := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨Ne.symm h1, h3, h2, ?_, ?_⟩
  · intro α' hα' β' hβ' hs
    have := h4 β' hβ' α' hα' (by rw [add_comm, hs, add_comm])
    exact ⟨this.2, this.1⟩
  · rw [add_comm, h5, add_comm]

lemma ebk_comm (ω : c.Ω) (v w : c.GV) : c.ebk ω v w = c.ebk ω w v := by
  unfold ebk; rw [add_comm]

lemma adj_symm (ω : c.Ω) {v w : c.GV} (h : c.adj ω v w) : c.adj ω w v := by
  refine ⟨c.pre_symm ω h.1, fun v'' w'' h1 h2 h3 => ?_⟩
  have := h.2 w'' v'' (c.pre_symm ω h2) (c.pre_symm ω h1)
    (by rw [c.ebk_comm ω v v'', ← h3, c.ebk_comm])
  exact ⟨this.2, this.1⟩

lemma adj_irrefl (ω : c.Ω) (v : c.GV) : ¬ c.adj ω v v := fun h => h.1.1 rfl

lemma adj_matching (ω : c.Ω) {v w w' : c.GV} (h : c.adj ω v w) (h' : c.adj ω v w')
    (he : c.ebk ω v w = c.ebk ω v w') : w = w' :=
  ((h.2 v w' h'.1 h.1 he.symm).2).symm

lemma adj_common (ω : c.Ω) {v w v' w' : c.GV} (h : c.adj ω v w) (h1 : c.adj ω v w')
    (h2 : c.adj ω w v') (he : c.ebk ω v w' = c.ebk ω w v') : c.ebk ω v w' = c.ebk ω v w := by
  have := h.2 v' w' h1.1 (c.pre_symm ω h2.1) (by rw [he, c.ebk_comm])
  rw [this.2]

lemma bkt_edge (ω : c.Ω) {v w : c.GV} (h : c.pre ω v w) (s : ℝ)
    (h1 : (c.vstep ω v.2).lo + (c.vstep ω w.2).lo ≤ s)
    (h2 : s ≤ (c.vstep ω v.2).hi + (c.vstep ω w.2).hi) : c.bkt s = c.ebk ω v w := by
  have hlo : 1 ≤ (c.vstep ω v.2).lo + (c.vstep ω w.2).lo := by
    have := c.vstep_lo_ge_one ω v.2; have := c.vstep_lo_ge_one ω w.2; linarith
  have a1 := c.bkt_mono hlo h1
  have a2 := c.bkt_mono (le_trans hlo h1) h2
  unfold ebk
  have := h.2.2.2.2
  omega

end Cfg
end RL
end Basis
