import Basis.Beta2

/-!
# Independent check of `β₂ = √(8/π)`

Run with `lake env lean CheckBeta2.lean` after `lake build`.

The definitions below are restated verbatim from `reference/Beta2Statement.lean` under fresh
names, proved equal to the library definitions by `rfl`, and the theorems are restated in terms
of the fresh names and closed with the proved theorems. `#print axioms` should show only
`[propext, Classical.choice, Quot.sound]`.
-/

open Filter Topology

namespace CheckBeta2

def IsBasisOrderTwo (A : Set ℕ) : Prop := ∀ n : ℕ, ∃ a ∈ A, ∃ b ∈ A, a + b = n

noncomputable def limsupRatio (A : Set ℕ) : EReal :=
  limsup (fun X : ℕ => ((((A ∩ Set.Icc 1 X).ncard : ℝ) / Real.sqrt X : ℝ) : EReal)) atTop

noncomputable def beta2 : EReal := ⨅ (A : Set ℕ) (_ : IsBasisOrderTwo A), limsupRatio A

example : IsBasisOrderTwo = Basis.IsBasisOrderTwo := rfl
example : limsupRatio = Basis.limsupRatio := rfl
example : beta2 = Basis.beta2 := rfl

example : beta2 = ((Real.sqrt (8 / Real.pi) : ℝ) : EReal) := Basis.beta2_eq

example : ∃ A : Set ℕ, IsBasisOrderTwo A ∧ limsupRatio A = beta2 := Basis.beta2_attained

/-- Stöhr's lower bound, stated without `limsup` or `EReal`. -/
example (A : Set ℕ) (N₀ : ℕ) (hcov : ∀ n ≥ N₀, ∃ a ∈ A, ∃ b ∈ A, a + b = n) {c : ℝ}
    (hc : c < Real.sqrt (8 / Real.pi)) :
    ∃ᶠ X : ℕ in atTop, c * Real.sqrt (X : ℝ) < ((A ∩ Set.Icc 1 X).ncard : ℝ) :=
  Basis.stohr_frequently A N₀ hcov hc

end CheckBeta2

#print axioms Basis.stohr_frequently
#print axioms Basis.stohr_limsup
#print axioms Basis.stohr_le_of_bound
#print axioms Basis.beta2_eq
#print axioms Basis.beta2_attained
#print axioms Basis.limsupRatio_eq_real
#print axioms Basis.beta2_eq_real
