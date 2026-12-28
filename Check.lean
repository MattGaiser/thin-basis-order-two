import Basis.Main

/-!
# Independent check of the main result

Run with `lake env lean Check.lean` after `lake build`.

1. The two `example`s below restate the theorems *verbatim* (copied from
   `reference/Statement.lean` and `reference/Corollary.lean`, the statements that were reviewed
   before the proof was written) and close them with the proved theorems. If this file compiles,
   the proved theorems have exactly these statements.
2. `#print axioms` lists every axiom the proofs depend on. Expected output for both theorems:
   `[propext, Classical.choice, Quot.sound]` (Lean's three standard axioms; no `sorryAx`).
-/

open Filter Topology

example :
    ∃ A : Set ℕ, 0 ∉ A ∧
      (∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ a ∈ A, ∃ b ∈ A, a + b = n) ∧
      Tendsto (fun X : ℕ => ((A ∩ Set.Icc 1 X).ncard : ℝ) / Real.sqrt X)
        atTop (𝓝 (Real.sqrt (8 / Real.pi))) :=
  thin_basis_order_two

example (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ S : Finset ℕ, S.card ≤ k ∧
      ∀ n : ℕ, (n : ℝ) ≤ (Real.pi / 8 - ε) * k ^ 2 → ∃ a ∈ S, ∃ b ∈ S, a + b = n :=
  finite_basis_order_two ε hε

#print axioms thin_basis_order_two
#print axioms finite_basis_order_two
