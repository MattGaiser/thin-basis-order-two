import Basis.Asm.Final5
import Basis.Asm.Params1
import Basis.Asm.Assign
import Basis.Arith.Main
import Basis.Sparse.Main
import Basis.SparseAlgebra
import Basis.PrimeCluster
import Basis.RLMain

/-! # Theorem C, proved (b1 + b2). -/

open Filter Topology Real

namespace Basis

theorem construction_proved : ∃ B : Set ℕ, 0 ∉ B ∧
    (∀ ε > 0, ∃ C : ℝ, ∀ X : ℕ, (cnt B X : ℝ) ≤ (√(8 / π) + ε) * √(X : ℝ) + C) ∧
    ∃ E : ℕ → Finset (ℕ × ℕ),
      (∀ᶠ n in atTop, ∀ s, 3 ^ n ≤ s → s < 3 ^ (n + 1) →
        (¬ ∃ a ∈ B, ∃ b ∈ B, a + b = s) → ∃ p ∈ E n, p.1 ≤ s ∧ s ≤ p.2) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ((E n).card : ℝ) ≤ ε * √((3:ℝ) ^ n) ∧
        (∑ p ∈ E n, ((p.2 - p.1 : ℕ) : ℝ)) ≤ ε * 3 ^ n) := by
  have hRL : RLProp := RL.rl_of_sparse (sparse_of sparseAlgebra primeCluster)
  exact construction_of hRL arithCover assign density (params1 hRL)

end Basis
