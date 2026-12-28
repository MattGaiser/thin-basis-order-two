import Basis.Interfaces

/-! # Assembly stage A/B: the layer recursion (BLUEPRINT.md A, B; simplification S1) — b2

Generic in the parameters: `ξ i` (tolerances), `Kc i` (uniform cut counts), the fresh profile
`φ i` (steps of `[1,3)` in local coordinates), and the layer starts `b`. Constants of layer `i` are
computed WITHOUT `b` (function `cst`), the layers themselves for a given `b`.

Layer `i` acts on annuli `Λ i = [b i, b (i+1) + 30(i+1))`, horizon `i+5`; overlap
`B i = [b (i+1), b (i+1) + 30(i+1))`. Layers are numbered from `0` here (shift `i0` externally:
use `b`, `ξ` etc. already shifted, with `R i = i + i0 + 5`). -/

namespace Basis
open Classical

/-- Fresh profile of one layer: `nφ` steps of `[1,3]` (local coordinates). -/
structure Fresh where
  n : ℕ
  st : Fin n → Step
  lo : ℝ
  hi : ℝ

/-- Scale a local step on `[1,3]` to annulus `k`. -/
noncomputable def Step.toAnn (a : Step) (k : ℕ) : Step :=
  ⟨a.lo * 3 ^ k, a.hi * 3 ^ k, a.ht / √3 ^ k⟩

/-- `m`-th of `K` equal sub-steps of `a`. -/
noncomputable def Step.piece (a : Step) (K m : ℕ) : Step :=
  ⟨a.lo + m * (a.hi - a.lo) / K, a.lo + (m + 1) * (a.hi - a.lo) / K, a.ht⟩

/-- Parameters of the assembly. -/
structure Par where
  i0 : ℕ
  ξ : ℕ → ℝ
  Kc : ℕ → ℕ
  φ : ℕ → Fresh

/-- Constants of layer `i`: input bounds `(K, B0, β0)` and RL constants `(V, H, η, Nb)`. -/
structure Cst where
  K : ℕ
  B0 : ℝ
  β0 : ℝ
  V : ℕ
  H : ℝ
  η : ℝ
  Nb : ℕ

/-- RL constants chosen from `hRL` (default values if hypotheses fail). -/
noncomputable def rlConsts (hRL : RLProp) (R K : ℕ) (B0 β0 ξ : ℝ) : ℕ × ℝ × ℝ × ℕ :=
  if h : 1 ≤ R ∧ 0 < β0 ∧ 0 < ξ then
    let e := hRL R K B0 β0 ξ h.1 h.2.1 h.2.2
    (e.choose, e.choose_spec.choose, e.choose_spec.choose_spec.choose,
      e.choose_spec.choose_spec.choose_spec.choose)
  else (0, 0, 0, 0)

/-- Constants by recursion on the layer (independent of `b`). -/
noncomputable def cst (hRL : RLProp) (p : Par) : ℕ → Cst
  | 0 =>
    let K := (p.φ 0).n; let B0 := max 1 (p.φ 0).hi; let β0 := (p.φ 0).lo
    let r := rlConsts hRL (p.i0 + 5) K B0 β0 (p.ξ 0)
    ⟨K, B0, β0, r.1, r.2.1, r.2.2.1, r.2.2.2⟩
  | i + 1 =>
    let c := cst hRL p i
    let K := max (p.φ (i+1)).n (c.V * p.Kc i)
    let B0 := max (max 1 (p.φ (i+1)).hi) c.H
    let β0 := min (p.φ (i+1)).lo c.η
    let r := rlConsts hRL (i + 1 + p.i0 + 5) K B0 β0 (p.ξ (i+1))
    ⟨K, B0, β0, r.1, r.2.1, r.2.2.1, r.2.2.2⟩

/-- One built layer. -/
structure Lay where
  nIn : ℕ → ℕ
  inp : (k : ℕ) → Fin (nIn k) → Step
  o : RLOut nIn

/-- overlap test: `k ∈ B i` (length `30(I+1)`, true layer `I = i + i0`) -/
def inB (p : Par) (b : ℕ → ℕ) (i k : ℕ) : Prop := b (i+1) ≤ k ∧ k < b (i+1) + 30 * (i + p.i0 + 1)
/-- `k ∈ Λ i` -/
def inΛ (p : Par) (b : ℕ → ℕ) (i k : ℕ) : Prop := b i ≤ k ∧ k < b (i+1) + 30 * (i + p.i0 + 1)

/-- Inputs of layer `i+1` from layer `i` (fresh outside `B i`, cut parents on `B i`). -/
noncomputable def nextIn (p : Par) (b : ℕ → ℕ) (i : ℕ) (L : Lay) : (k : ℕ) → Σ n, (Fin n → Step) :=
  fun k =>
    if inB p b i k then ⟨L.o.nOut k * p.Kc i, fun m =>
        (L.o.out k ⟨m.1 / p.Kc i, by
          have h := m.2; exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq h (Nat.mul_comm _ _))⟩).piece
          (p.Kc i) (m.1 % p.Kc i)⟩
    else if inΛ p b (i+1) k then ⟨(p.φ (i+1)).n, fun m => ((p.φ (i+1)).st m).toAnn k⟩
    else ⟨0, Fin.elim0⟩

/-- Inputs of layer `0`. -/
noncomputable def firstIn (p : Par) (b : ℕ → ℕ) : (k : ℕ) → Σ n, (Fin n → Step) :=
  fun k => if inΛ p b 0 k then ⟨(p.φ 0).n, fun m => ((p.φ 0).st m).toAnn k⟩ else ⟨0, Fin.elim0⟩

/-- Build a layer from inputs, using `hRL` (garbage if hypotheses fail). -/
noncomputable def build (R : ℕ) (c : Cst) (ξ : ℝ) (inp : (k : ℕ) → Σ n, (Fin n → Step)) :
    Lay :=
  let nIn := fun k => (inp k).1
  let inpf : (k : ℕ) → Fin (nIn k) → Step := fun k => (inp k).2
  if h : (∃ o : RLOut nIn, o.Spec inpf R c.V c.H c.η ξ c.Nb) then ⟨nIn, inpf, h.choose⟩
  else ⟨nIn, inpf, ⟨fun _ => 0, fun _ => Fin.elim0, fun _ => Fin.elim0, fun _ _ => False, fun _ => 0⟩⟩

/-- The layers for given `b`. -/
noncomputable def lay (hRL : RLProp) (p : Par) (b : ℕ → ℕ) : ℕ → Lay
  | 0 => build (p.i0 + 5) (cst hRL p 0) (p.ξ 0) (firstIn p b)
  | i + 1 => build (i + 1 + p.i0 + 5) (cst hRL p (i+1)) (p.ξ (i+1)) (nextIn p b i (lay hRL p b i))

end Basis
