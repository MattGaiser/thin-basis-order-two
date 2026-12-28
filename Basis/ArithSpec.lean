import Mathlib

/-! # Abstract arithmetic covering (basis.md §7 + GAP.md G2) — statement (b2)

Final vertices are indexed by `ℕ`. Vertex `x`: interval `[lo x, hi x]`, target density `t x`,
chunk extension `ext x`, class (last layer) `cls x`, product of prescribed primes `P x`, chunks
`[chlo x i, chhi x i]` with residues `res x i` (mod `P x`), used-graph neighbours `nbr x`.
The common modulus of an edge is `gcd (P x) (P y)`. -/

namespace Basis

structure CovSys where
  lo : ℕ → ℝ
  hi : ℕ → ℝ
  t : ℕ → ℝ
  ext : ℕ → ℝ
  cls : ℕ → ℕ
  P : ℕ → ℕ
  nch : ℕ → ℕ
  chlo : (x : ℕ) → Fin (nch x) → ℝ
  chhi : (x : ℕ) → Fin (nch x) → ℝ
  res : (x : ℕ) → Fin (nch x) → ℤ
  nbr : ℕ → Finset ℕ

namespace CovSys

/-- common modulus of `x, y` -/
def M (S : CovSys) (x y : ℕ) : ℕ := Nat.gcd (S.P x) (S.P y)

/-- `s` is demanded through the oriented edge `x → y` with left interval `[α, β]` (proof.md (10)). -/
def Demand (S : CovSys) (s : ℤ) (x y : ℕ) (α β : ℝ) : Prop :=
  y ∈ S.nbr x ∧ S.lo x ≤ α ∧ β ≤ S.hi x ∧ (s : ℝ) - S.hi y ≤ α ∧ β ≤ (s : ℝ) - S.lo y ∧
  1 / ((S.M x y : ℝ) * S.t x * S.t y) < β - α ∧
  (∀ i, S.chlo x i < β → α < S.chhi x i → S.res x i ≡ s [ZMOD (S.M x y)]) ∧
  (∀ j, S.res y j ≡ 0 [ZMOD (S.M x y)])

/-- Local bounds, all depending only on the class. -/
structure Bounds (S : CovSys) (Δ : ℕ → ℕ) (Pm κ ρ0 : ℕ → ℝ) : Prop where
  t_pos : ∀ x, 0 < S.t x
  ext_pos : ∀ x, 0 < S.ext x
  lo_hi : ∀ x, S.lo x < S.hi x
  P_pos : ∀ x, 0 < S.P x
  P_sqfree : ∀ x, Squarefree (S.P x)
  P_le : ∀ x, (S.P x : ℝ) ≤ Pm (S.cls x)
  cover : ∀ x z, S.lo x ≤ z → z ≤ S.hi x → ∃ i, S.chlo x i ≤ z ∧ z ≤ S.chhi x i
  symm : ∀ x y, y ∈ S.nbr x → x ∈ S.nbr y
  irrefl : ∀ x, x ∉ S.nbr x
  deg : ∀ x, (S.nbr x).card ≤ Δ (S.cls x)
  cls_nbr : ∀ x y, y ∈ S.nbr x → S.cls y ≤ S.cls x + 1 ∧ S.cls x ≤ S.cls y + 1
  comp : ∀ x y, y ∈ S.nbr x → 1 / (S.t y * S.P y) ≤ κ (S.cls x) * (1 / (S.t x * S.P x))
  rho : ∀ x y, y ∈ S.nbr x → ρ0 (S.cls x) ≤ S.ext x * S.M x y * S.t x * S.t y
  rho_pos : ∀ j, 0 < ρ0 j

end CovSys

/-- **Arithmetic covering theorem** (to be proved: basis.md §7 with the PNT-free auxiliary
factors of GAP.md G2). There is a size threshold `Φ` (depending only on the bound functions) such
that, if every `1/(t x · P x) ≥ Φ (cls x)`, progressions with steps `a x ∈ [(1−τ)/t, 1/t]` and
chunk representatives `c x i ≡ res x i (mod P x)` exist so that every demanded `s` is `X + (s−X)`
with `X` on a progression point of a chunk of `x` (within `ext x` of the chunk) and `s − X` likewise
for `y`. -/
def ArithCoverProp : Prop :=
  ∀ (Δ : ℕ → ℕ) (Pm κ ρ0 τ : ℕ → ℝ), (∀ j, 0 < τ j ∧ τ j < 1) →
  ∃ Φ : ℕ → ℝ, ∀ S : CovSys, S.Bounds Δ Pm κ ρ0 →
    (∀ x, Φ (S.cls x) ≤ 1 / (S.t x * S.P x)) →
    ∃ (a : ℕ → ℕ) (c : (x : ℕ) → Fin (S.nch x) → ℤ),
      (∀ x, (1 - τ (S.cls x)) / S.t x ≤ a x ∧ (a x : ℝ) ≤ 1 / S.t x) ∧
      (∀ x i, c x i ≡ S.res x i [ZMOD (S.P x)]) ∧
      ∀ s x y α β, S.Demand s x y α β →
        ∃ (X : ℤ) (i : Fin (S.nch x)) (j : Fin (S.nch y)),
          X ≡ c x i [ZMOD (a x)] ∧ S.chlo x i - S.ext x ≤ X ∧ (X : ℝ) ≤ S.chhi x i + S.ext x ∧
          s - X ≡ c y j [ZMOD (a y)] ∧ S.chlo y j - S.ext y ≤ ((s - X : ℤ) : ℝ) ∧
          ((s - X : ℤ) : ℝ) ≤ S.chhi y j + S.ext y

end Basis
