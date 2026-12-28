import Mathlib

/-!
# A thin basis of order two at Stöhr's constant

`A` is a set of positive integers. Every sufficiently large natural number is a sum of
two (not necessarily distinct) elements of `A`, and the number of elements of `A`
up to `X`, divided by `√X`, tends to `√(8/π)`.
-/

open Filter Topology

/-- Main theorem: there is a set `A` of positive integers with `A + A ⊇ [N₀, ∞)` for some `N₀`
and `#(A ∩ [1, X]) / √X → √(8/π)` as `X → ∞`. -/
theorem thin_basis_order_two :
    ∃ A : Set ℕ, 0 ∉ A ∧
      (∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ a ∈ A, ∃ b ∈ A, a + b = n) ∧
      Tendsto (fun X : ℕ => ((A ∩ Set.Icc 1 X).ncard : ℝ) / Real.sqrt X)
        atTop (𝓝 (Real.sqrt (8 / Real.pi))) := by
  sorry
