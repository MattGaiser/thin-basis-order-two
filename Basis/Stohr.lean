import Basis.Reduction

/-!
# Stöhr's lower bound for asymptotic bases of order two

For every set `A ⊆ ℕ` such that every sufficiently large natural number is a sum of two
(not necessarily distinct) elements of `A` (`0 ∈ A` is allowed), the counting function
`A(X) = #(A ∩ [1, X])` (positive members only) satisfies, for every `c < √(8/π)`,
`A(X) > c √X` for infinitely many `X`. Equivalently `limsup A(X)/√X ≥ √(8/π)` (in `EReal`,
so no boundedness assumption is needed).

The proof is the argument of `Basis.reduction` (`Basis/Reduction.lean`), reused through
`Basis.key_ineq`: if `A(X) ≤ c √X` eventually with `c < √(8/π)`, then counting ordered pairs
gives `2X - O(√X) ≤ c² (π/4) X + O(√X)`, impossible since `c² π/4 < 2`. A basis containing
`0` is first translated by one (`a ↦ a + 1`), which changes the counting function by at most
one.
-/

open Filter Topology Real

noncomputable section
namespace Basis

section
open Classical

lemma cnt_le_self (A : Set ℕ) (X : ℕ) : cnt A X ≤ X := by
  calc cnt A X ≤ (Finset.Icc 1 X).card := Finset.card_filter_le _ _
    _ = X := by simp

/-- Core case: `0 ∉ A`. -/
lemma stohr_frequently_of_zero_not_mem (A : Set ℕ) (h0 : 0 ∉ A) (N₀ : ℕ)
    (hcov : ∀ n ≥ N₀, ∃ a ∈ A, ∃ b ∈ A, a + b = n) {c : ℝ} (hc : 0 < c)
    (hcc : c < √(8 / π)) :
    ∃ᶠ X : ℕ in atTop, c * √(X : ℝ) < (cnt A X : ℝ) := by
  set c0 := √(8 / π) with hc0
  by_contra hev
  rw [not_frequently] at hev
  simp only [not_lt] at hev
  obtain ⟨M, hM⟩ := eventually_atTop.1 hev
  -- a global bound `cnt A t ≤ c √t + M`
  have H : ∀ t : ℕ, (cnt A t : ℝ) ≤ c * √(t : ℝ) + M := by
    intro t
    rcases le_or_gt M t with h | h
    · have := hM t h
      have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      linarith
    · have h1 : (cnt A t : ℝ) ≤ t := by exact_mod_cast cnt_le_self A t
      have h2 : (t : ℝ) ≤ M := by exact_mod_cast h.le
      have : 0 ≤ c * √(t : ℝ) := by positivity
      linarith
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  set C : ℝ := (M : ℝ) with hCdef
  set δ : ℝ := 2 - c ^ 2 * (π / 4) with hδ
  have hδpos : 0 < δ := by
    have hpi := c0_sq_pi
    have hcsq : c ^ 2 < c0 ^ 2 := by
      have : 0 ≤ c0 := Real.sqrt_nonneg _
      nlinarith
    have : c ^ 2 * (π / 4) < c0 ^ 2 * (π / 4) :=
      mul_lt_mul_of_pos_right hcsq (by positivity)
    rw [hδ]; linarith
  set K : ℝ := c * ⌈C⌉₊ + (C + 1) * c
  have hK : 0 ≤ K := by positivity
  obtain ⟨X, hX⟩ := (eventually_lt_sqrt (2 * N₀ + K) δ hδpos).and
    (eventually_ge_atTop (max (max N₀ 1) M)) |>.exists
  obtain ⟨hXs, hXge⟩ := hX
  have hX1 : 1 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hXge
  have hXN0 : N₀ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hXge
  have hXM : M ≤ X := le_trans (le_max_right _ _) hXge
  have hsX : 0 < √(X : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hX1)
  have hsX1 : 1 ≤ √(X : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hX1)
  have hkey := key_ineq hc hM0 H N₀ hcov h0 X hX1 hXN0
  set s := (cnt A X : ℝ) / (c * √(X : ℝ))
  have hs0 : 0 ≤ s := by positivity
  have hΦ : Φ s ≤ π / 4 := Φ_le hs0
  have hcntX : (cnt A X : ℝ) ≤ c * √(X : ℝ) := hM X hXM
  have hXr : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hsq : (X : ℝ) = √(X : ℝ) * √(X : ℝ) := (Real.mul_self_sqrt hXr).symm
  have h3 : c * (c * X * Φ s) ≤ c ^ 2 * (π / 4) * X := by
    have e : c * (c * X * Φ s) = c ^ 2 * Φ s * X := by ring
    rw [e]
    apply mul_le_mul_of_nonneg_right _ hXr
    exact mul_le_mul_of_nonneg_left hΦ (by positivity)
  have h4 : δ * X ≤ 2 * N₀ + K * √(X : ℝ) := by
    have : (C + 1) * (cnt A X : ℝ) ≤ (C + 1) * (c * √(X : ℝ)) :=
      mul_le_mul_of_nonneg_left hcntX (by positivity)
    have e1 : c * (↑⌈C⌉₊ * √(X : ℝ) + c * X * Φ s) =
        c * ⌈C⌉₊ * √(X : ℝ) + c * (c * X * Φ s) := by ring
    have eK : K * √(X : ℝ) = c * ⌈C⌉₊ * √(X : ℝ) + (C + 1) * (c * √(X : ℝ)) := by
      simp only [K]; ring
    rw [e1] at hkey
    have e2 : δ * (X : ℝ) = 2 * X - c ^ 2 * (π / 4) * X := by rw [hδ]; ring
    linarith
  have h6 : δ * √(X : ℝ) * √(X : ℝ) ≤ 2 * N₀ + K * √(X : ℝ) := by
    rw [mul_assoc, ← hsq]; exact h4
  have h7 : (2 * N₀ + K) * √(X : ℝ) < δ * √(X : ℝ) * √(X : ℝ) :=
    mul_lt_mul_of_pos_right hXs hsX
  have h8 : (2 * (N₀ : ℝ)) ≤ 2 * N₀ * √(X : ℝ) := by
    have : (0 : ℝ) ≤ 2 * N₀ := by positivity
    nlinarith
  have e3 : (2 * N₀ + K) * √(X : ℝ) = 2 * N₀ * √(X : ℝ) + K * √(X : ℝ) := by ring
  linarith

/-- Translation by one: `A ↦ {a + 1 : a ∈ A}` changes the counting function by at most one. -/
lemma cnt_shift_le (A : Set ℕ) (X : ℕ) :
    cnt {n | 1 ≤ n ∧ n - 1 ∈ A} X ≤ cnt A X + 1 := by
  have hsub : S {n | 1 ≤ n ∧ n - 1 ∈ A} X ⊆ (insert 0 (S A X)).image (· + 1) := by
    intro b hb
    obtain ⟨hb1, hbX, hbB⟩ := mem_S.1 hb
    obtain ⟨_, hbA⟩ := hbB
    refine Finset.mem_image.2 ⟨b - 1, ?_, Nat.sub_add_cancel hb1⟩
    rcases Nat.eq_zero_or_pos (b - 1) with h | h
    · rw [h]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (mem_S.2 ⟨h, by omega, hbA⟩)
  calc cnt {n | 1 ≤ n ∧ n - 1 ∈ A} X ≤ ((insert 0 (S A X)).image (· + 1)).card :=
        Finset.card_le_card hsub
    _ ≤ (insert 0 (S A X)).card := Finset.card_image_le
    _ ≤ (S A X).card + 1 := Finset.card_insert_le _ _
    _ = cnt A X + 1 := rfl

end

/-- **Stöhr's lower bound** (frequently form). Let `A ⊆ ℕ` (`0 ∈ A` allowed) be an asymptotic
basis of order two: every `n ≥ N₀` is `a + b` with `a, b ∈ A`. Then for every `c < √(8/π)`,
`#(A ∩ [1, X]) > c √X` for infinitely many `X`. No upper bound on `A` is assumed. -/
theorem stohr_frequently (A : Set ℕ) (N₀ : ℕ)
    (hcov : ∀ n ≥ N₀, ∃ a ∈ A, ∃ b ∈ A, a + b = n) {c : ℝ} (hc : c < √(8 / π)) :
    ∃ᶠ X : ℕ in atTop, c * √(X : ℝ) < ((A ∩ Set.Icc 1 X).ncard : ℝ) := by
  classical
  set c0 := √(8 / π) with hc0
  have hc0pos : 0 < c0 := Real.sqrt_pos.2 (by positivity)
  -- choose `c' ∈ (max c (c0/2), c0)`, positive
  set c₁ := max c (c0 / 2) with hc₁
  have hc₁lt : c₁ < c0 := max_lt hc (by linarith)
  set c' := (c₁ + c0) / 2 with hc'
  have hc'pos : 0 < c' := by
    have : c0 / 2 ≤ c₁ := le_max_right _ _
    rw [hc']; linarith
  have hc'lt : c' < c0 := by rw [hc']; linarith
  have hcc' : c₁ < c' := by rw [hc']; linarith
  -- translated set
  set B : Set ℕ := {n | 1 ≤ n ∧ n - 1 ∈ A} with hB
  have hB0 : 0 ∉ B := by simp [hB]
  have hBcov : ∀ n ≥ N₀ + 2, ∃ a ∈ B, ∃ b ∈ B, a + b = n := by
    intro n hn
    obtain ⟨a, ha, b, hb, hab⟩ := hcov (n - 2) (by omega)
    exact ⟨a + 1, ⟨by omega, by simpa using ha⟩, b + 1, ⟨by omega, by simpa using hb⟩, by omega⟩
  have hfreq := stohr_frequently_of_zero_not_mem B hB0 (N₀ + 2) hBcov hc'pos hc'lt
  -- `(c' - c₁) √X ≥ 1` eventually
  have hev := eventually_lt_sqrt 1 (c' - c₁) (by linarith)
  refine (hfreq.and_eventually hev).mono ?_
  rintro X ⟨h1, h2⟩
  rw [ncard_eq_cnt]
  have h3 : (cnt B X : ℝ) ≤ cnt A X + 1 := by exact_mod_cast cnt_shift_le A X
  have h4 : c * √(X : ℝ) ≤ c₁ * √(X : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  have e : (c' - c₁) * √(X : ℝ) = c' * √(X : ℝ) - c₁ * √(X : ℝ) := by ring
  linarith

/-- The normalised counting function `#(A ∩ [1, X]) / √X`, as an extended real. -/
def ratioE (A : Set ℕ) (X : ℕ) : EReal :=
  (((A ∩ Set.Icc 1 X).ncard : ℝ) / √(X : ℝ) : ℝ)

/-- **Stöhr's lower bound** (limsup form, in `EReal`, so `A(X)/√X` may be unbounded). -/
theorem stohr_limsup (A : Set ℕ) (N₀ : ℕ)
    (hcov : ∀ n ≥ N₀, ∃ a ∈ A, ∃ b ∈ A, a + b = n) :
    ((√(8 / π) : ℝ) : EReal) ≤ limsup (ratioE A) atTop := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨x, hx1, hx2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  have hxc : x < √(8 / π) := EReal.coe_lt_coe_iff.1 hx2
  have hfreq := stohr_frequently A N₀ hcov hxc
  have hle : ((x : ℝ) : EReal) ≤ limsup (ratioE A) atTop := by
    refine Filter.le_limsup_of_frequently_le ?_ (Filter.isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
    refine (hfreq.and_eventually (eventually_ge_atTop 1)).mono ?_
    rintro X ⟨h, hX1⟩
    have hsX : 0 < √(X : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hX1)
    unfold ratioE
    rw [EReal.coe_le_coe_iff, le_div_iff₀ hsX]
    exact h.le
  exact absurd hx1 (not_lt.2 hle)

/-- `EReal`-free corollary: if `#(A ∩ [1, X]) ≤ c √X + C` for all `X` then `c ≥ √(8/π)`. -/
theorem stohr_le_of_bound (A : Set ℕ) (N₀ : ℕ)
    (hcov : ∀ n ≥ N₀, ∃ a ∈ A, ∃ b ∈ A, a + b = n) {c C : ℝ}
    (hbound : ∀ᶠ X : ℕ in atTop, ((A ∩ Set.Icc 1 X).ncard : ℝ) ≤ c * √(X : ℝ) + C) :
    √(8 / π) ≤ c := by
  by_contra hlt
  rw [not_le] at hlt
  set ε := (√(8 / π) - c) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  have hfreq := stohr_frequently A N₀ hcov (c := c + ε) (by rw [hε]; linarith)
  obtain ⟨X, h1, h2, h3⟩ :=
    (hfreq.and_eventually (hbound.and (eventually_lt_sqrt C ε hεpos))).exists
  have e : (c + ε) * √(X : ℝ) = c * √(X : ℝ) + ε * √(X : ℝ) := by ring
  linarith

end Basis
