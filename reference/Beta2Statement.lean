import Mathlib

/-!
# Reference statement: Nathanson's constant `β₂` equals `√(8/π)`

`A ⊆ ℕ` is a basis of order two if every natural number (including `0`) is a sum of two, not
necessarily distinct, elements of `A`. `A(X) = #(A ∩ [1, X])` counts positive members only.
`β₂` is the infimum over all such bases of `limsup_{X→∞} A(X)/√X`, both computed in `EReal`
(so bases with unbounded `A(X)/√X` have limsup `+∞` and do not affect the infimum).
-/

open Filter Topology

noncomputable section
namespace Basis

/-- A basis of order two in Nathanson's sense: every natural number (including `0`) is a sum of
two, not necessarily distinct, elements of `A`. -/
def IsBasisOrderTwo (A : Set ℕ) : Prop := ∀ n : ℕ, ∃ a ∈ A, ∃ b ∈ A, a + b = n

/-- `limsup_{X → ∞} #(A ∩ [1, X]) / √X`, computed in `EReal` (may be `+∞`). -/
def limsupRatio (A : Set ℕ) : EReal :=
  limsup (fun X : ℕ => ((((A ∩ Set.Icc 1 X).ncard : ℝ) / Real.sqrt X : ℝ) : EReal)) atTop

/-- Nathanson's constant `β₂`. -/
def beta2 : EReal := ⨅ (A : Set ℕ) (_ : IsBasisOrderTwo A), limsupRatio A

/-- Main theorem: `β₂ = √(8/π)`. -/
theorem beta2_eq : beta2 = ((Real.sqrt (8 / Real.pi) : ℝ) : EReal) := by
  sorry

/-- The infimum defining `β₂` is attained. -/
theorem beta2_attained : ∃ A : Set ℕ, IsBasisOrderTwo A ∧ limsupRatio A = beta2 := by
  sorry

end Basis
