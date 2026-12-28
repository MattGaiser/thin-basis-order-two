import Mathlib

open Filter Topology

/-- Finite-basis corollary: `n(2,k) ≥ (π/8 - o(1)) k²`. -/
theorem finite_basis_order_two (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ S : Finset ℕ, S.card ≤ k ∧
      ∀ n : ℕ, (n : ℝ) ≤ (Real.pi / 8 - ε) * k ^ 2 → ∃ a ∈ S, ∃ b ∈ S, a + b = n := by
  sorry
