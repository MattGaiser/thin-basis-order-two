import Basis.Reduction
import Basis.Patch
import Basis.Corollary
import Basis.Final

/-! # Main theorem (statement identical to `Statement.lean`) and the finite corollary. -/

open Filter Topology

theorem thin_basis_order_two :
    ∃ A : Set ℕ, 0 ∉ A ∧
      (∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ a ∈ A, ∃ b ∈ A, a + b = n) ∧
      Tendsto (fun X : ℕ => ((A ∩ Set.Icc 1 X).ncard : ℝ) / Real.sqrt X)
        atTop (𝓝 (Real.sqrt (8 / Real.pi))) := by
  obtain ⟨B, hB0, hup, E, hE, hsmall⟩ := Basis.construction_proved
  obtain ⟨A, hA0, ⟨N₀, hcov⟩, hupA⟩ := Basis.patch B hB0 hup E hE hsmall
  exact ⟨A, hA0, ⟨N₀, hcov⟩, Basis.reduction A hA0 N₀ hcov hupA⟩

theorem finite_basis_order_two (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ S : Finset ℕ, S.card ≤ k ∧
      ∀ n : ℕ, (n : ℝ) ≤ (Real.pi / 8 - ε) * k ^ 2 → ∃ a ∈ S, ∃ b ∈ S, a + b = n := by
  obtain ⟨A, _, ⟨N₀, hcov⟩, hlim⟩ := thin_basis_order_two
  exact Basis.finite_of_thin A N₀ hcov hlim ε hε

#print axioms thin_basis_order_two
#print axioms finite_basis_order_two
