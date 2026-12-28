import Mathlib

/-! # Interfaces between the big components (b2). Statements only, as `Prop`s.

* `RLProp`     — the replacement lemma (layers.md "Claim", proof.md Lemma RL).
* `SparseProp` — the sparse cyclic sets (sparse.md + shift.md), input of `RLProp`'s proof.

Conventions: annuli `D k = [3^k, 3^(k+1))`, `k : ℕ`; physical height `ht`, local height
`ht * √3^k`; local mass = mass / `√3^k`. -/

namespace Basis

open MeasureTheory Classical
open scoped Pointwise

/-- A step: the closed interval `[lo, hi]` carrying constant density `ht`. -/
structure Step where
  lo : ℝ
  hi : ℝ
  ht : ℝ

namespace Step
/-- total mass -/
def mass (a : Step) : ℝ := a.ht * (a.hi - a.lo)
/-- mass of `(-∞, c]` -/
noncomputable def cdf (a : Step) (c : ℝ) : ℝ := a.ht * max 0 (min a.hi c - a.lo)
/-- density at `s` of the convolution of two steps: `ht ht' |[lo,hi] ∩ [s-hi', s-lo']|` -/
noncomputable def conv (a b : Step) (s : ℝ) : ℝ :=
  a.ht * b.ht * max 0 (min a.hi (s - b.lo) - max a.lo (s - b.hi))
/-- `a` lies in annulus `k` with local height in `[β0, B0]` -/
def Good (k : ℕ) (β0 B0 : ℝ) (a : Step) : Prop :=
  (3:ℝ) ^ k ≤ a.lo ∧ a.lo < a.hi ∧ a.hi ≤ (3:ℝ) ^ (k + 1) ∧
  β0 ≤ a.ht * √3 ^ k ∧ a.ht * √3 ^ k ≤ B0
end Step

/-- The annulus index of a positive real (`D k ∋ x`). -/
noncomputable def annulus (x : ℝ) : ℕ := Nat.floor (Real.logb 3 x)

/-- Output data of the replacement lemma on one string, for given input family. -/
structure RLOut (nIn : ℕ → ℕ) where
  nOut : ℕ → ℕ
  out : (k : ℕ) → Fin (nOut k) → Step
  par : (k : ℕ) → Fin (nOut k) → Fin (nIn k)
  adj : (Σ k, Fin (nOut k)) → (Σ k, Fin (nOut k)) → Prop
  bkt : ℝ → ℕ

/-- Vertices of an output. -/
abbrev RLOut.V {nIn : ℕ → ℕ} (o : RLOut nIn) := Σ k, Fin (o.nOut k)
def RLOut.st {nIn : ℕ → ℕ} (o : RLOut nIn) (v : o.V) : Step := o.out v.1 v.2
/-- bucket of the (closed) sum interval of `v,w` -/
def RLOut.eb {nIn : ℕ → ℕ} (o : RLOut nIn) (v w : o.V) : ℕ := o.bkt ((o.st v).lo + (o.st w).lo)

/-- The properties required of an output (proof.md Lemma RL 1–5). -/
structure RLOut.Spec {nIn : ℕ → ℕ} (inp : (k : ℕ) → Fin (nIn k) → Step) (o : RLOut nIn)
    (R V : ℕ) (H η ξ : ℝ) (Nb : ℕ) : Prop where
  card : ∀ k, o.nOut k ≤ V
  sub : ∀ k (x : Fin (o.nOut k)), (inp k (o.par k x)).lo ≤ (o.out k x).lo ∧
      (o.out k x).lo < (o.out k x).hi ∧ (o.out k x).hi ≤ (inp k (o.par k x)).hi
  ht : ∀ k (x : Fin (o.nOut k)), η ≤ (o.out k x).ht * √3 ^ k ∧ (o.out k x).ht * √3 ^ k ≤ H
  mass : ∀ k (a : Fin (nIn k)),
      ∑ x ∈ Finset.univ.filter (fun x => o.par k x = a), (o.out k x).mass ≤ (inp k a).mass
  cdf : ∀ k, ∃ ε : Fin (nIn k) → ℝ, (∑ a, ε a ≤ ξ * √3 ^ k) ∧ ∀ a c,
      |(inp k a).cdf c - ∑ x ∈ Finset.univ.filter (fun x => o.par k x = a), (o.out k x).cdf c|
        ≤ ε a
  conv : ∀ k l : ℕ, (k : ℤ) - l ≤ R → (l : ℤ) - k ≤ R →
      ∑ a : Fin (nIn k), ∑ b : Fin (nIn l), ∫ s, |(inp k a).conv (inp l b) s -
        ∑ x ∈ Finset.univ.filter (fun x => o.par k x = a),
        ∑ y ∈ Finset.univ.filter (fun y => o.par l y = b), (o.out k x).conv (o.out l y) s|
        ≤ ξ * √3 ^ (k + l)
  symm : ∀ v w, o.adj v w → o.adj w v
  irrefl : ∀ v, ¬ o.adj v v
  near : ∀ v w, o.adj v w → (v.1 : ℤ) - w.1 ≤ R ∧ (w.1 : ℤ) - v.1 ≤ R
  nonedge : ∀ k l : ℕ, (k : ℤ) - l ≤ R → (l : ℤ) - k ≤ R →
      ∑ x : Fin (o.nOut k), ∑ y : Fin (o.nOut l),
        (if o.adj ⟨k, x⟩ ⟨l, y⟩ then 0 else (o.out k x).mass * (o.out l y).mass)
        ≤ ξ * √3 ^ (k + l)
  bkt_ann : ∀ s t, 0 < s → 0 < t → o.bkt s = o.bkt t → annulus s = annulus t
  bkt_count : ∀ n, ∃ B : Finset ℕ, B.card ≤ Nb ∧
      ∀ s, 0 < s → annulus s = n → o.bkt s ∈ B
  bkt_edge : ∀ v w, o.adj v w → ∀ s, (o.st v).lo + (o.st w).lo ≤ s →
      s ≤ (o.st v).hi + (o.st w).hi → o.bkt s = o.eb v w
  matching : ∀ v w w', o.adj v w → o.adj v w' → o.eb v w = o.eb v w' → w = w'
  common : ∀ v w v' w', o.adj v w → o.adj v w' → o.adj w v' → o.eb v w' = o.eb w v' →
      o.eb v w' = o.eb v w

/-- **Replacement lemma** (layers.md Claim; proof.md Lemma RL). Constants depend only on
`R, K, B0, β0, ξ`; inputs live on annuli `[k0, k1)` (empty elsewhere). -/
def RLProp : Prop :=
  ∀ (R K : ℕ) (B0 β0 ξ : ℝ), 1 ≤ R → 0 < β0 → 0 < ξ →
  ∃ (V : ℕ) (H η : ℝ) (Nb : ℕ), 0 < η ∧
  ∀ (k0 k1 : ℕ) (nIn : ℕ → ℕ) (inp : (k : ℕ) → Fin (nIn k) → Step),
    (∀ k, nIn k ≤ K) → (∀ k, (k < k0 ∨ k1 ≤ k) → nIn k = 0) →
    (∀ k a, (inp k a).Good k β0 B0) →
    ∃ o : RLOut nIn, o.Spec inp R V H η ξ Nb

/-- **Sparse cyclic sets** (sparse.md + shift.md), quantitative form used in layers.md.
(S1) equal sizes `n` with `Q ≤ 2n²`; (S2) sums of distinct labels recover the pair except for
`≤ εn²` pairs; (S3) all difference sets `≤ εQ`; (S4) shifted differences by `u*h`
(`u` a unit, `0<|h|≤H0`) are rare. -/
def SparseProp : Prop :=
  ∀ (t : ℕ), 4 ≤ t → ∀ (ε : ℝ), 0 < ε → ∀ (H0 Q0 : ℕ),
  ∃ (Q n : ℕ) (_ : NeZero Q), Q0 ≤ Q ∧ Nat.Coprime 3 Q ∧ Q ≤ 2 * n ^ 2 ∧
  ∃ S : Fin t → Finset (ZMod Q),
    (∀ i, (S i).card = n) ∧
    (∀ i j, i ≠ j → ((((S i) ×ˢ (S j)).filter (fun p => ∃ q ∈ (S i) ×ˢ (S j),
        q ≠ p ∧ q.1 + q.2 = p.1 + p.2)).card : ℝ) ≤ ε * n ^ 2) ∧
    (∀ i j, (((S i) - (S j)).card : ℝ) ≤ ε * Q) ∧
    (∀ i j, i ≠ j → ∀ (u : (ZMod Q)ˣ) (h : ℤ), 0 < |h| → |h| ≤ H0 →
      ((((S i) ×ˢ (S j)).filter (fun p => p.1 - p.2 + (u : ZMod Q) * h ∈ (S i) - (S j))).card
        : ℝ) ≤ ε * n ^ 2)

end Basis
