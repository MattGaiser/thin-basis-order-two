import Basis.RLEdge1
import Basis.RLConv

/-! # The nonedge estimate: deterministic witness analysis (b1). -/

noncomputable section
namespace Basis
namespace RL
namespace Cfg
open Classical
variable (c : Cfg)

/-- copy index of a vertex -/
def vci {k : ℕ} (x : c.Vtx k) : c.ι := c.cidx x.1.1 x.1.2.1 x.1.2.2.1

lemma vci_fst {k : ℕ} (x : c.Vtx k) : ((c.vci x).1 : ℕ) = k := rfl

lemma vtr_eq' (ω : c.Ω) {k : ℕ} (x : c.Vtx k) : c.vtr ω x = ω (c.vci x) := c.tr_eq _ _ _ ω

lemma vN_cast (ω : c.Ω) {k : ℕ} (x : c.Vtx k) :
    ((c.vN ω x : ℕ) : ZMod c.Q) = c.valpha x + 3 ^ k * ω (c.vci x) := by
  unfold vN vidx; rw [Ncoord_cast_mod, vtr_eq']

lemma vstep_lo (ω : c.Ω) {k : ℕ} (x : c.Vtx k) : (c.vstep ω x).lo = (c.vN ω x : ℝ) / (c.L * c.Q) := rfl

lemma vN_dvd (ω : c.Ω) {k : ℕ} (x : c.Vtx k) : 3 ^ k ∣ c.vN ω x := ⟨_, rfl⟩

lemma vstep_lo_lt (ω : c.Ω) {k : ℕ} (x : c.Vtx k) : (c.vstep ω x).lo < 3 ^ (k + 1) := by
  have h1 := c.vstep_lo_lt_hi ω x
  have h2 := c.vstep_hi_le ω x
  have hL : (0:ℝ) < c.L := by exact_mod_cast c.hL
  have : ((x.1.2.1 : ℕ) : ℝ) + 1 ≤ 2 * c.L := by
    have := x.1.2.1.2; exact_mod_cast (by omega : (x.1.2.1 : ℕ) + 1 ≤ 2 * c.L)
  have h3 : (3:ℝ) ^ k * (1 + ((x.1.2.1 : ℝ) + 1) / c.L) ≤ 3 ^ (k + 1) := by
    rw [pow_succ]
    have : ((x.1.2.1 : ℝ) + 1) / c.L ≤ 2 := by rw [div_le_iff₀ hL]; linarith
    have : (0:ℝ) < 3 ^ k := by positivity
    nlinarith
  linarith

lemma vstep_lo_ge' (ω : c.Ω) {k : ℕ} (x : c.Vtx k) : (3:ℝ) ^ k ≤ (c.vstep ω x).lo := by
  have h := c.vstep_lo_ge ω x
  have : (0:ℝ) ≤ (x.1.2.1 : ℝ) / c.L := by positivity
  have h3 : (0:ℝ) < 3 ^ k := by positivity
  nlinarith

/-- vertex determined by copy and element -/
lemma vtx_eq_of {k : ℕ} {x x' : c.Vtx k} (h1 : c.vci x = c.vci x') (h2 : c.valpha x = c.valpha x') :
    x = x' := by
  obtain ⟨⟨a, m, j, i⟩, hx⟩ := x
  obtain ⟨⟨a', m', j', i'⟩, hx'⟩ := x'
  simp only [vci, cidx, Prod.mk.injEq] at h1
  obtain ⟨-, hs, hm, hj⟩ := h1
  have ha := c.slot_inj hs
  subst ha hm hj
  simp only [valpha, vlab] at h2
  have := c.elt_inj _ h2
  subst this
  rfl

lemma gv_eq_of {v v' : c.GV} (h1 : c.vci v.2 = c.vci v'.2) (h2 : c.valpha v.2 = c.valpha v'.2) :
    v = v' := by
  obtain ⟨k, x⟩ := v
  obtain ⟨k', x'⟩ := v'
  have hk : k = k' := by
    have := congrArg (fun z : c.ι => (z.1 : ℕ)) h1
    simpa [vci_fst] using this
  subst hk
  have := c.vtx_eq_of (x := x) (x' := x') h1 h2
  rw [this]

lemma vcopy_ne_iff {k l : ℕ} (x : c.Vtx k) (y : c.Vtx l) :
    c.vcopy x = c.vcopy y ↔ c.vci x = c.vci y := by
  unfold vcopy vci cidx
  constructor
  · intro h; simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨Fin.ext h1, h2, h3, h4⟩
  · intro h; simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨congrArg Fin.val h1, h2, h3, h4⟩

/-- A deletion witness forces a short integer relation between the four left ends. -/
lemma witness_rel (ω : c.Ω) {k l : ℕ} (x : c.Vtx k) (y : c.Vtx l) (hkl : k ≤ l + c.R)
    (v' w' : c.GV) (h1 : c.pre ω ⟨k, x⟩ w') (h2 : c.pre ω v' ⟨l, y⟩)
    (h3 : c.ebk ω ⟨k, x⟩ w' = c.ebk ω v' ⟨l, y⟩) :
    ∃ δ : ℤ, |δ| < c.B * 3 ^ (3 * c.R + 1) ∧
      ((c.vN ω x : ℤ) + c.vN ω w'.2 - c.vN ω v'.2 - c.vN ω y) =
        3 ^ (min (min k l) (min v'.1 w'.1)) * δ := by
  set J := min (min k l) (min v'.1 w'.1)
  have hL : (0:ℝ) < c.L := by exact_mod_cast c.hL
  have hQ : (0:ℝ) < c.Q := by exact_mod_cast c.hQ
  set D : ℤ := (c.vN ω x : ℤ) + c.vN ω w'.2 - c.vN ω v'.2 - c.vN ω y
  -- divisibility
  have hdvd : (3:ℤ) ^ J ∣ D := by
    have d1 : ∀ {k' : ℕ} (z : c.Vtx k'), J ≤ k' → (3:ℤ) ^ J ∣ (c.vN ω z : ℤ) := by
      intro k' z hJ
      have := c.vN_dvd ω z
      exact (pow_dvd_pow 3 hJ).trans (by exact_mod_cast this)
    have hJx : J ≤ k := by simp only [J]; omega
    have hJy : J ≤ l := by simp only [J]; omega
    have hJv : J ≤ v'.1 := by simp only [J]; omega
    have hJw : J ≤ w'.1 := by simp only [J]; omega
    exact dvd_sub (dvd_sub (dvd_add (d1 x hJx) (d1 w'.2 hJw)) (d1 v'.2 hJv)) (d1 y hJy)
  obtain ⟨δ, hδ⟩ := hdvd
  refine ⟨δ, ?_, hδ⟩
  -- size
  set s1 := (c.vstep ω x).lo + (c.vstep ω w'.2).lo
  set s2 := (c.vstep ω v'.2).lo + (c.vstep ω y).lo
  have hs1 : 1 ≤ s1 := by have := c.vstep_lo_ge_one ω x; have := c.vstep_lo_ge_one ω w'.2; linarith
  have hs2 : 1 ≤ s2 := by have := c.vstep_lo_ge_one ω v'.2; have := c.vstep_lo_ge_one ω y; linarith
  obtain ⟨-, hclose⟩ := c.bkt_close hs1 hs2 h3
  have hD : |s1 - s2| * c.L * c.Q = |(D : ℝ)| := by
    simp only [s1, s2, vstep_lo, D]
    push_cast
    rw [show ((c.vN ω x : ℝ) / (c.L * c.Q) + c.vN ω w'.2 / (c.L * c.Q) -
      (c.vN ω v'.2 / (c.L * c.Q) + c.vN ω y / (c.L * c.Q))) =
      ((c.vN ω x : ℝ) + c.vN ω w'.2 - c.vN ω v'.2 - c.vN ω y) / (c.L * c.Q) by ring]
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < c.L * c.Q)]
    field_simp
  -- annulus of s1
  have hn1 := h1.2.1
  have hn2 := h1.2.2.1
  have hv1 := h2.2.1
  have hv2 := h2.2.2.1
  simp only at hn1 hn2 hv1 hv2
  have hj : annulus s1 ≤ J + 3 * c.R + 1 := by
    have h4 := annulus_le s1 hs1
    have hx := c.vstep_lo_lt ω x
    have hw := c.vstep_lo_lt ω w'.2
    have hwk : w'.1 ≤ k + c.R := by omega
    have hlt : s1 < 3 ^ (k + c.R + 2) := by
      have a1 : (3:ℝ) ^ (k + 1) ≤ 3 ^ (k + c.R + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have a2 : (3:ℝ) ^ (w'.1 + 1) ≤ 3 ^ (k + c.R + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have : (3:ℝ) ^ (k + c.R + 2) = 3 * 3 ^ (k + c.R + 1) := by ring
      have : (0:ℝ) < 3 ^ (k + c.R + 1) := by positivity
      linarith
    have : annulus s1 < k + c.R + 2 := by
      by_contra hc; push_neg at hc
      have : (3:ℝ) ^ (k + c.R + 2) ≤ 3 ^ annulus s1 := pow_le_pow_right₀ (by norm_num) hc
      linarith
    have hJ : k ≤ J + 2 * c.R := by simp only [J]; omega
    omega
  have hB : (0:ℝ) < c.B := by exact_mod_cast c.hB
  have hlt : |(D : ℝ)| < c.B * 3 ^ (J + 3 * c.R + 1) := by
    rw [← hD]
    refine hclose.trans_le ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) hB.le
  rw [hδ] at hlt
  push_cast at hlt
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 3 ^ J)] at hlt
  have e : (3:ℝ) ^ (J + 3 * c.R + 1) = 3 ^ J * 3 ^ (3 * c.R + 1) := by ring
  rw [e] at hlt
  have h3J : (0:ℝ) < 3 ^ J := by positivity
  have : |(δ : ℝ)| < c.B * 3 ^ (3 * c.R + 1) := by nlinarith
  exact_mod_cast this

end Cfg
end RL
end Basis
