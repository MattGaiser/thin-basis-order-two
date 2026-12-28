import Mathlib

/-! # Inputs of the sparse-set construction (proof.md §S, (S-A), (S-B)) — statements (b2). -/

namespace Basis

/-- (S-A) integral matrices `C_i` (i < t) with `C_i` and `C_i − C_j` (i ≠ j) unimodular. -/
def SparseAlgebraProp : Prop :=
  ∀ t : ℕ, 4 ≤ t → ∃ d : ℕ, 1 ≤ d ∧ ∃ C : Fin t → Matrix (Fin d) (Fin d) ℤ,
    (∀ i, IsUnit (C i).det) ∧ ∀ i j, i ≠ j → IsUnit (C i - C j).det

/-- (S-B) clusters of primes `≡ 2 (mod 3)`: `κu` of them in `[P, P(1 + 2/u³)]`, `P ≥ u⁸`. -/
def PrimeClusterProp : Prop :=
  ∀ κ u0 : ℕ, ∃ u ≥ u0, ∃ P : ℕ, u ^ 8 ≤ P ∧ ∃ F : Finset ℕ, κ * u ≤ F.card ∧
    ∀ p ∈ F, p.Prime ∧ p % 3 = 2 ∧ P ≤ p ∧ p * u ^ 3 ≤ P * (u ^ 3 + 2)

end Basis
