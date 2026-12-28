import Basis.RLEdge2

/-! # Nonedge estimate: probabilities (b1). -/

noncomputable section
namespace Basis
namespace RL
open Classical
open scoped Pointwise

/-- A coordinate with unit coefficient makes membership in a fixed set rare. -/
lemma prob_unit {ι : Type} [Fintype ι] [DecidableEq ι] {Q : ℕ} [NeZero Q] (i0 : ι) (u : ZMod Q)
    (hu : IsUnit u) (G : (ι → ZMod Q) → ZMod Q)
    (hG : ∀ ω ω', (∀ i, i ≠ i0 → ω i = ω' i) → G ω = G ω') (T : Finset (ZMod Q)) :
    avg (fun ω : ι → ZMod Q => if u * ω i0 + G ω ∈ T then (1:ℝ) else 0) = T.card / Q := by
  have := avg_shift_coord_zmod Q i0 (fun x ω => if u * x + G ω ∈ T then (1:ℝ) else 0) (fun _ => 0)
    (fun x ω ω' h => by simp only [hG ω ω' h]) (fun _ _ _ => rfl)
  simp only [add_zero] at this
  rw [this]
  have hc : ∀ ω : ι → ZMod Q, ∑ x : ZMod Q, (if u * x + G ω ∈ T then (1:ℝ) else 0) = T.card := by
    intro ω
    rw [Finset.sum_boole]
    congr 1
    obtain ⟨v, rfl⟩ := hu
    apply Finset.card_nbij' (fun x => (v : ZMod Q) * x + G ω) (fun y => (↑v⁻¹ : ZMod Q) * (y - G ω))
    · intro x hx; simpa using hx
    · intro y hy; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      rw [← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]; exact hy
    · intro x _; simp [← mul_assoc]
    · intro y _; simp [← mul_assoc]
  simp_rw [hc, avg_const]

namespace Cfg
variable (c : Cfg)

lemma vstep_eq' (ω : c.Ω) {k : ℕ} (x : c.Vtx k) :
    c.vstep ω x = ⟨c.xm k x.1.2.1 + (c.inv3 ^ k * c.valpha x + ω (c.vci x)).val * c.wk k,
      c.xm k x.1.2.1 + (c.inv3 ^ k * c.valpha x + ω (c.vci x)).val * c.wk k + c.wk k,
      (c.inp k x.1.1).ht * c.Q / (c.n * c.t)⟩ := by
  rw [vstep_eq]; rfl

lemma vstep_dep (ω ω' : c.Ω) {k : ℕ} (x : c.Vtx k) (h : ω (c.vci x) = ω' (c.vci x)) :
    c.vstep ω x = c.vstep ω' x := by
  rw [vstep_eq', vstep_eq', h]

/-- Straddling a bucket boundary is rare. -/
lemma straddle_prob {k l : ℕ} (x : c.Vtx k) (y : c.Vtx l) (hlk : l ≤ k) (hne : c.vci x ≠ c.vci y) :
    avg (fun ω : c.Ω => if c.bkt ((c.vstep ω x).lo + (c.vstep ω y).lo) ≠
      c.bkt ((c.vstep ω x).hi + (c.vstep ω y).hi) then (1:ℝ) else 0) ≤ 4 / c.B + 4 / c.Q := by
  have hL : (0:ℝ) < c.L := by exact_mod_cast c.hL
  have hQ : (0:ℝ) < c.Q := by exact_mod_cast c.hQ
  have hB : (0:ℝ) < c.B := by exact_mod_cast c.hB
  set w := c.wk k
  set X0 := c.xm k x.1.2.1
  set hh : ZMod c.Q → c.Ω → ℝ := fun z ω =>
    if c.bkt (X0 + z.val * w + (c.vstep ω y).lo) ≠ c.bkt (X0 + z.val * w + w + (c.vstep ω y).hi)
    then 1 else 0
  have hdep : ∀ z (ω ω' : c.Ω), (∀ i, i ≠ c.vci x → ω i = ω' i) → hh z ω = hh z ω' := by
    intro z ω ω' h
    simp only [hh, c.vstep_dep ω ω' y (h _ (Ne.symm hne))]
  have e : (fun ω : c.Ω => if c.bkt ((c.vstep ω x).lo + (c.vstep ω y).lo) ≠
      c.bkt ((c.vstep ω x).hi + (c.vstep ω y).hi) then (1:ℝ) else 0) =
      fun ω => hh (ω (c.vci x) + c.inv3 ^ k * c.valpha x) ω := by
    funext ω; simp only [hh, vstep_eq']; rw [add_comm (ω (c.vci x))]
  rw [e, avg_shift_coord_zmod c.Q (c.vci x) hh (fun _ => c.inv3 ^ k * c.valpha x) hdep
    (fun _ _ _ => rfl)]
  apply avg_le_of_le
  intro ω
  rw [div_le_iff₀ hQ]
  set p0 := X0 + (c.vstep ω y).lo
  have hw : 0 < w := c.wk_pos k
  have hwl : c.wk l ≤ w := by
    simp only [w, wk]; gcongr; norm_num
  have hylen : (c.vstep ω y).hi = (c.vstep ω y).lo + c.wk l := by rw [vstep_eq']
  have hX0 : (3:ℝ) ^ k ≤ X0 := by
    simp only [X0, xm]; have : (0:ℝ) ≤ (x.1.2.1 : ℝ) / c.L := by positivity
    have : (0:ℝ) < 3 ^ k := by positivity
    nlinarith
  have hp0 : 1 ≤ p0 := by
    have := c.vstep_lo_ge_one ω y
    have : (1:ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
    simp only [p0]; linarith
  have hsum : ∑ z : ZMod c.Q, hh z ω ≤
      (((Finset.range c.Q).filter (fun i : ℕ => c.bkt (p0 + (i:ℝ) * w) <
        c.bkt (p0 + ((i:ℝ) + 2) * w))).card : ℝ) := by
    rw [sum_zmod_val (Q := c.Q) (fun i : ℕ =>
      if c.bkt (X0 + (i:ℝ) * w + (c.vstep ω y).lo) ≠ c.bkt (X0 + (i:ℝ) * w + w + (c.vstep ω y).hi)
      then (1:ℝ) else 0), Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso; apply h2
      have hlo1 : 1 ≤ X0 + (i:ℝ) * w + (c.vstep ω y).lo := by
        have : (0:ℝ) ≤ (i:ℝ) * w := by positivity
        linarith
      have m1 := c.bkt_mono hlo1 (show X0 + (i:ℝ) * w + (c.vstep ω y).lo ≤
        X0 + (i:ℝ) * w + w + (c.vstep ω y).hi by rw [hylen]; linarith [c.wk_pos l])
      have m2 := c.bkt_mono (le_trans hlo1 (show X0 + (i:ℝ) * w + (c.vstep ω y).lo ≤
        X0 + (i:ℝ) * w + w + (c.vstep ω y).hi by rw [hylen]; linarith [c.wk_pos l]))
        (show X0 + (i:ℝ) * w + w + (c.vstep ω y).hi ≤ p0 + ((i:ℝ) + 2) * w by
          rw [hylen]; simp only [p0]; linarith)
      have e1 : p0 + (i:ℝ) * w = X0 + (i:ℝ) * w + (c.vstep ω y).lo := by simp only [p0]; ring
      rw [e1]; omega
    · exact zero_le_one
    · exact le_rfl
  have hcnt := c.straddle_count p0 w hp0 hw (by
      simp only [w, wk]
      have : (3:ℝ) ^ k ≤ 3 ^ annulus p0 := by
        apply pow_le_pow_right₀ (by norm_num)
        by_contra hc; push_neg at hc
        have h1 := annulus_lt p0 (by linarith)
        have : (3:ℝ) ^ (annulus p0 + 1) ≤ 3 ^ k := pow_le_pow_right₀ (by norm_num) hc
        have : (3:ℝ) ^ k ≤ p0 := by have := c.vstep_lo_ge_one ω y; simp only [p0]; linarith
        linarith
      rw [div_mul_cancel₀ _ (by positivity)]; exact this)
    (by
      simp only [w, wk]
      have h1 : ((c.Q:ℝ) + 1) * (3 ^ k / (c.L * c.Q)) ≤ 2 * 3 ^ k := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        have h1 : (1:ℝ) ≤ c.L := by exact_mod_cast c.hL
        have h2 : (1:ℝ) ≤ c.Q := by exact_mod_cast c.hQ
        have h3 : (0:ℝ) < 3 ^ k := by positivity
        have h4 : (c.Q:ℝ) + 1 ≤ 2 * (c.L * c.Q) := by nlinarith
        nlinarith
      have : (3:ℝ) ^ k ≤ p0 := by have := c.vstep_lo_ge_one ω y; simp only [p0]; linarith
      linarith)
  calc ∑ z : ZMod c.Q, hh z ω ≤ 2 * (c.Q + 1) / c.B + 4 := hsum.trans hcnt
    _ ≤ (4 / c.B + 4 / c.Q) * c.Q := by
        rw [add_mul, div_mul_cancel₀ _ hQ.ne']
        have : (1:ℝ) ≤ c.Q := by exact_mod_cast c.hQ
        have : 2 * ((c.Q:ℝ) + 1) / c.B ≤ 4 / c.B * c.Q := by
          rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hB]; linarith
        linarith

/-- label and annulus of a copy -/
def clab (C : c.ι) : Fin c.tl := c.lab C.1 C.2.1 C.2.2.1 C.2.2.2
def ann (C : c.ι) : ℕ := C.1

lemma vlab_eq {k : ℕ} (x : c.Vtx k) : c.vlab x = c.clab (c.vci x) := rfl

lemma three_pow_unit (m : ℕ) : IsUnit ((3 : ZMod c.Q) ^ m) :=
  (isUnit_iff_exists_inv.2 ⟨c.inv3, c.three_mul_inv3⟩).pow m

/-- the residue forced by a witness with copies `C', D'` and shift `δ` -/
def Zw (ω : c.Ω) {k l : ℕ} (x : c.Vtx k) (y : c.Vtx l) (C' D' : c.ι) (δ : ℤ) : ZMod c.Q :=
  c.valpha x + 3 ^ k * ω (c.vci x) + 3 ^ c.ann D' * ω D' - 3 ^ c.ann C' * ω C' - c.valpha y -
    3 ^ l * ω (c.vci y) - 3 ^ (min (min k l) (min (c.ann C') (c.ann D'))) * (δ : ZMod c.Q)

lemma E_prob {k l : ℕ} (x : c.Vtx k) (y : c.Vtx l) (C' D' : c.ι) (δ : ℤ)
    (hxy : c.vci x ≠ c.vci y) (hC : C' ≠ c.vci y) (hD : D' ≠ c.vci x)
    (hp : (C', D') ≠ (c.vci x, c.vci y)) :
    avg (fun ω : c.Ω => if c.Zw ω x y C' D' δ ∈ c.S (c.clab C') - c.S (c.clab D') then (1:ℝ) else 0)
      = ((c.S (c.clab C') - c.S (c.clab D')).card : ℝ) / c.Q := by
  by_cases hCx : C' = c.vci x
  · -- free variable: D'
    have hDy : D' ≠ c.vci y := fun h => hp (by rw [hCx, h])
    have hann : c.ann C' = k := by rw [hCx]; rfl
    have e : ∀ ω, c.Zw ω x y C' D' δ = 3 ^ c.ann D' * ω D' + (c.valpha x - c.valpha y -
        3 ^ l * ω (c.vci y) - 3 ^ (min (min k l) (min (c.ann C') (c.ann D'))) * (δ : ZMod c.Q)) := by
      intro ω; unfold Zw; rw [hann, hCx]; ring
    simp_rw [e]
    exact prob_unit D' _ (c.three_pow_unit _) _ (fun ω ω' h => by rw [h _ hDy.symm]) _
  · have e : ∀ ω, c.Zw ω x y C' D' δ = 3 ^ k * ω (c.vci x) + (c.valpha x + 3 ^ c.ann D' * ω D' -
        3 ^ c.ann C' * ω C' - c.valpha y - 3 ^ l * ω (c.vci y) -
        3 ^ (min (min k l) (min (c.ann C') (c.ann D'))) * (δ : ZMod c.Q)) := by
      intro ω; unfold Zw; ring
    simp_rw [e]
    exact prob_unit (c.vci x) _ (c.three_pow_unit _) _ (fun ω ω' h => by
      rw [h _ hD, h _ hCx, h _ (Ne.symm hxy)]) _

/-- window of copies near annulus `k` excluding one copy -/
def W (k : ℕ) (e : c.ι) : Finset c.ι :=
  Finset.univ.filter (fun C => C ≠ e ∧ k ≤ c.ann C + c.R ∧ c.ann C ≤ k + c.R)

def H0 : ℕ := c.B * 3 ^ (3 * c.R + 1)

/-- Domination of a nonedge by elementary bad events. -/
lemma nonadj_cases (ω : c.Ω) {k l : ℕ} (x : c.Vtx k) (y : c.Vtx l) (hlk : l ≤ k) (hkl : k ≤ l + c.R)
    (h : ¬ c.adj ω ⟨k, x⟩ ⟨l, y⟩) :
    c.vci x = c.vci y ∨
    (c.vci x ≠ c.vci y ∧ ¬ c.retained (c.vlab x) (c.vlab y) (c.valpha x) (c.valpha y)) ∨
    (c.vci x ≠ c.vci y ∧ c.bkt ((c.vstep ω x).lo + (c.vstep ω y).lo) ≠
      c.bkt ((c.vstep ω x).hi + (c.vstep ω y).hi)) ∨
    (∃ C' ∈ c.W l (c.vci y), ∃ D' ∈ c.W k (c.vci x), (C', D') ≠ (c.vci x, c.vci y) ∧
      ∃ δ ∈ Finset.Icc (-(c.H0 : ℤ)) c.H0,
        c.Zw ω x y C' D' δ ∈ c.S (c.clab C') - c.S (c.clab D')) ∨
    (c.vci x ≠ c.vci y ∧ ∃ δ ∈ Finset.Icc (-(c.H0 : ℤ)) c.H0, δ ≠ 0 ∧
      c.valpha x - c.valpha y - 3 ^ l * (δ : ZMod c.Q) ∈ c.S (c.vlab x) - c.S (c.vlab y)) := by
  by_cases hxy : c.vci x = c.vci y
  · exact Or.inl hxy
  right
  have hcop : c.vcopy x ≠ c.vcopy y := fun e => hxy ((c.vcopy_ne_iff x y).1 e)
  by_cases hret : c.retained (c.vlab x) (c.vlab y) (c.valpha x) (c.valpha y)
  swap
  · exact Or.inl ⟨hxy, hret⟩
  right
  by_cases hst : c.bkt ((c.vstep ω x).lo + (c.vstep ω y).lo) =
      c.bkt ((c.vstep ω x).hi + (c.vstep ω y).hi)
  swap
  · exact Or.inl ⟨hxy, hst⟩
  right
  have hpre : c.pre ω ⟨k, x⟩ ⟨l, y⟩ :=
    ⟨hcop, by simp only; omega, by simp only; omega, hret, hst⟩
  -- a witness exists
  have hw : ∃ v' w', c.pre ω ⟨k, x⟩ w' ∧ c.pre ω v' ⟨l, y⟩ ∧ c.ebk ω ⟨k, x⟩ w' = c.ebk ω v' ⟨l, y⟩ ∧
      ¬ (v' = ⟨k, x⟩ ∧ w' = ⟨l, y⟩) := by
    by_contra hn
    push_neg at hn
    exact h ⟨hpre, fun v' w' h1 h2 h3 => hn v' w' h1 h2 h3⟩
  obtain ⟨v', w', h1, h2, h3, h4⟩ := hw
  obtain ⟨δ, hδ, hrel⟩ := c.witness_rel ω x y hkl v' w' h1 h2 h3
  have hH : δ ∈ Finset.Icc (-(c.H0 : ℤ)) c.H0 := by
    rw [Finset.mem_Icc]; unfold H0; push_cast
    constructor <;> [have := neg_abs_le δ; have := le_abs_self δ] <;> linarith
  -- cast the relation mod Q
  have hmod := congrArg (fun z : ℤ => (z : ZMod c.Q)) hrel
  simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, vN_cast] at hmod
  set C' := c.vci v'.2
  set D' := c.vci w'.2
  have hannC : c.ann C' = v'.1 := rfl
  have hannD : c.ann D' = w'.1 := rfl
  have hZ : c.Zw ω x y C' D' δ = c.valpha v'.2 - c.valpha w'.2 := by
    unfold Zw; rw [hannC, hannD]; linear_combination hmod
  have hmem : c.valpha v'.2 - c.valpha w'.2 ∈ c.S (c.clab C') - c.S (c.clab D') :=
    Finset.sub_mem_sub (c.elt_mem _ _) (c.elt_mem _ _)
  have hCy : C' ≠ c.vci y := fun e => h2.1 ((c.vcopy_ne_iff v'.2 y).2 e)
  have hDx : D' ≠ c.vci x := fun e => h1.1 (((c.vcopy_ne_iff x w'.2).2 e.symm))
  by_cases hp : (C', D') = (c.vci x, c.vci y)
  swap
  · left
    refine ⟨C', ?_, D', ?_, hp, δ, hH, by rw [hZ]; exact hmem⟩
    · simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, hannC]
      exact ⟨hCy, by have := h2.2.2.1; simp only at this; omega,
        by have := h2.2.1; simp only at this; omega⟩
    · simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, hannD]
      exact ⟨hDx, by have := h1.2.1; simp only at this; omega,
        by have := h1.2.2.1; simp only at this; omega⟩
  right
  obtain ⟨hC, hD⟩ := Prod.mk.inj hp
  have hk' : v'.1 = k := by rw [← hannC, hC]; rfl
  have hl' : w'.1 = l := by rw [← hannD, hD]; rfl
  have hJ : min (min k l) (min v'.1 w'.1) = l := by rw [hk', hl']; omega
  have hlabv : c.vlab v'.2 = c.vlab x := by rw [vlab_eq, vlab_eq]; exact congrArg c.clab hC
  have hlabw : c.vlab w'.2 = c.vlab y := by rw [vlab_eq, vlab_eq]; exact congrArg c.clab hD
  have hrel' : c.valpha x - c.valpha y - 3 ^ l * (δ : ZMod c.Q) = c.valpha v'.2 - c.valpha w'.2 := by
    have e1 : (3 : ZMod c.Q) ^ v'.1 * ω C' = 3 ^ k * ω (c.vci x) := by rw [hk', hC]
    have e2 : (3 : ZMod c.Q) ^ w'.1 * ω D' = 3 ^ l * ω (c.vci y) := by rw [hl', hD]
    rw [hJ] at hmod
    linear_combination hmod + e1 - e2
  refine ⟨hxy, δ, hH, ?_, ?_⟩
  · intro hδ0
    subst hδ0
    apply h4
    simp only [Int.cast_zero, mul_zero, sub_zero] at hrel'
    have hsum : c.valpha v'.2 + c.valpha y = c.valpha x + c.valpha w'.2 := by
      linear_combination -hrel'
    have hv : c.valpha v'.2 ∈ c.S (c.vlab x) := hlabv ▸ c.elt_mem _ _
    have hyw : c.valpha y ∈ c.S (c.vlab w'.2) := by rw [hlabw]; exact c.elt_mem _ _
    obtain ⟨e1, e2⟩ := h1.2.2.2.1 _ hv _ hyw hsum
    constructor
    · exact c.gv_eq_of (v := v') (v' := ⟨k, x⟩) hC e1
    · exact (c.gv_eq_of (v := ⟨l, y⟩) (v' := w') hD.symm e2).symm
  · rw [hrel', ← hlabv, ← hlabw]
    exact Finset.sub_mem_sub (c.elt_mem _ _) (c.elt_mem _ _)

end Cfg
end RL
end Basis
