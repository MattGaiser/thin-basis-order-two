import Basis.Asm.Layers

/-! # Assembly stage C: eligibility and the available density `G` (proof.md §3, Lemma 3.8) — b2

Internal layer `i` = true layer `I = i + i0`. Primary range of layer `i`:
`Π i = [b i + 15 I, b (i+1) + 15 (I+1))`. -/

namespace Basis
open Classical MeasureTheory

variable (hRL : RLProp) (p : Par) (b : ℕ → ℕ)

/-- true layer index -/
def Par.I (p : Par) (i : ℕ) : ℕ := i + p.i0

/-- local profile `ψ_loc(z) = √(2/π)/√z` -/
noncomputable def psiLoc (z : ℝ) : ℝ := Real.sqrt (2 / Real.pi) / Real.sqrt z

/-- The fresh profile of layer `i` is the grid step approximation with `n` equal cells of `[1,3]`
and uniform error `ξ i`. -/
def Par.FreshOK (p : Par) : Prop :=
  ∀ i, 1 ≤ (p.φ i).n ∧ 0 < (p.φ i).lo ∧ ∀ m : Fin (p.φ i).n,
    ((p.φ i).st m).lo = 1 + 2 * (m : ℝ) / (p.φ i).n ∧
    ((p.φ i).st m).hi = 1 + 2 * ((m : ℝ) + 1) / (p.φ i).n ∧
    (p.φ i).lo ≤ ((p.φ i).st m).ht ∧ ((p.φ i).st m).ht ≤ (p.φ i).hi ∧
    ∀ z, ((p.φ i).st m).lo ≤ z → z ≤ ((p.φ i).st m).hi → |((p.φ i).st m).ht - psiLoc z| ≤ p.ξ i

/-- Vertices of layer `i`. -/
abbrev LV (i : ℕ) := (lay hRL p b i).o.V

/-- The parent (layer `i`) of a layer-`(i+1)` vertex in an annulus of `B i`. -/
noncomputable def parentV (i : ℕ) (v : LV hRL p b (i+1)) (hv : inB p b i v.1) : LV hRL p b i :=
  ⟨v.1, ⟨((lay hRL p b (i+1)).o.par v.1 v.2).1 / p.Kc i, by
    have h := ((lay hRL p b (i+1)).o.par v.1 v.2).2
    simp only [lay, build] at h ⊢
    split_ifs at h ⊢ <;>
    · simp only [nextIn, if_pos hv] at h
      exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq h (Nat.mul_comm _ _))⟩⟩

/-- Finite set of vertices of layer `i` (annuli below `b (i+1) + 30 (I+1)`). -/
noncomputable def vset (i : ℕ) : Finset (LV hRL p b i) :=
  (Finset.range (b (i+1) + 30 * (p.I i + 1))).sigma (fun _ => Finset.univ)

/-- (E3) parent test. -/
def ParentOK : (i : ℕ) → LV hRL p b i → LV hRL p b i → Prop
  | 0, _, _ => True
  | i' + 1, v, w => ∀ (hv : inB p b i' v.1) (hw : inB p b i' w.1),
      (lay hRL p b i').o.adj (parentV hRL p b i' v hv) (parentV hRL p b i' w hw)

/-- Eligibility of the ordered pair `(v, w)` of layer `i` for sum annulus `n` (E1–E3). -/
def Elig (i n : ℕ) (v w : LV hRL p b i) : Prop :=
  (lay hRL p b i).o.adj v w ∧
  (3:ℝ) ^ n ≤ ((lay hRL p b i).o.st v).lo + ((lay hRL p b i).o.st w).lo ∧
  ((lay hRL p b i).o.st v).hi + ((lay hRL p b i).o.st w).hi < (3:ℝ) ^ (n+1) ∧
  (v.1 : ℤ) - w.1 ≤ p.I i ∧ (w.1 : ℤ) - v.1 ≤ p.I i ∧ ParentOK hRL p b i v w

/-- `G_n(s)`: half ordered sum over eligible pairs of the step convolutions. -/
noncomputable def Gd (i n : ℕ) (s : ℝ) : ℝ :=
  ∑ v ∈ vset hRL p b i, ∑ w ∈ vset hRL p b i,
    if Elig hRL p b i n v w then
      ((lay hRL p b i).o.st v).conv ((lay hRL p b i).o.st w) s / 2 else 0

/-- primary range -/
def Prim (i n : ℕ) : Prop := b i + 15 * p.I i ≤ n ∧ n < b (i+1) + 15 * (p.I i + 1)

/-- Hypotheses on parameters used by the density lemma. -/
structure DensHyp : Prop where
  ξpos : ∀ i, 0 < p.ξ i
  ξsmall : ∀ i, p.ξ i ≤ 1
  Kc : ∀ i, 1 ≤ p.Kc i
  fresh : p.FreshOK
  i0 : 100 ≤ p.i0
  gap : ∀ i, b i + 200 * (p.I i + 2) ≤ b (i+1)
  b0 : 10 ≤ b 0
  spec : ∀ i, (lay hRL p b i).o.Spec (lay hRL p b i).inp (p.I i + 5) (cst hRL p i).V
    (cst hRL p i).H (cst hRL p i).η (p.ξ i) (cst hRL p i).Nb

/-- **Lemma 3.8** (target of stage C). -/
def DensityProp : Prop :=
  ∃ C1 : ℝ, ∀ (hRL : RLProp) (p : Par) (b : ℕ → ℕ), DensHyp hRL p b → ∀ i n, Prim p b i n →
    ∫ s in Set.Ico ((3:ℝ) ^ n) ((3:ℝ) ^ (n+1)), |Gd hRL p b i n s - 1| ≤
      C1 * ((√3)⁻¹ ^ p.I i + p.I i * √3 ^ p.I i * (p.ξ i + p.ξ (i - 1))) * 3 ^ n

end Basis
