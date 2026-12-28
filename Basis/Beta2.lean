import Basis.Main
import Basis.Stohr

/-!
# Nathanson's constant `β₂` equals `√(8/π)`

**Nathanson's definition** (M. B. Nathanson, *Elementary Methods in Number Theory* and the
"thin bases" papers). A set `A ⊆ ℕ₀` is a *basis of order `h`* if `hA = ℕ₀`, i.e. every
non-negative integer is a sum of exactly `h` elements of `A`, repetitions allowed (this forces
`0 ∈ A`). With `A(x) = #{a ∈ A : 1 ≤ a ≤ x}` (positive members only),
`β_h = inf { limsup_{x→∞} A(x) / x^{1/h} : A a basis of order h }`.

**Formalisation choices** (all faithful, see the comments):
* `IsBasisOrderTwo A` is literally `∀ n : ℕ, ∃ a ∈ A, ∃ b ∈ A, a + b = n` (`A + A = ℕ`; the
  inclusion `A + A ⊆ ℕ` is automatic). `a = b` is allowed.
* `A(X) = (A ∩ [1, X]).ncard`: positive members only, `0` is not counted.
* The limsup is taken in `EReal` (`[-∞, +∞]`), a complete lattice, so bases with unbounded
  `A(X)/√X` get limsup `+∞` and simply do not affect the infimum; no boundedness side conditions
  or junk values are involved. The infimum is also taken in `EReal`.
* The limsup runs over integers `X → ∞`. This equals the limsup over real `x → ∞`, because
  `A(x) = A(⌊x⌋)` and `√x ≥ √⌊x⌋`, so `A(x)/√x ≤ A(⌊x⌋)/√⌊x⌋` with equality at integers;
  this is proved below as `limsupRatio_eq_real`, and `beta2_eq_real` restates the main theorem
  with the real-variable limsup. (At
  `X = 0` Lean's `t / 0 = 0` convention applies; a single term never affects a limsup.)
-/

open Filter Topology Real

noncomputable section
namespace Basis

/-- A basis of order two in Nathanson's sense: every natural number (including `0`) is a sum of
two, not necessarily distinct, elements of `A`. -/
def IsBasisOrderTwo (A : Set ℕ) : Prop := ∀ n : ℕ, ∃ a ∈ A, ∃ b ∈ A, a + b = n

/-- `limsup_{X → ∞} #(A ∩ [1, X]) / √X`, computed in `EReal` (may be `+∞`). -/
def limsupRatio (A : Set ℕ) : EReal :=
  limsup (fun X : ℕ => ((((A ∩ Set.Icc 1 X).ncard : ℝ) / Real.sqrt X : ℝ) : EReal)) atTop

/-- The same limsup over **real** `x → ∞`, with `A(x) = #(A ∩ [1, ⌊x⌋])`, as in Nathanson. -/
def limsupRatioReal (A : Set ℕ) : EReal :=
  limsup (fun x : ℝ => ((((A ∩ Set.Icc 1 ⌊x⌋₊).ncard : ℝ) / Real.sqrt x : ℝ) : EReal)) atTop

/-- Taking the limsup over integers or over reals gives the same value. -/
theorem limsupRatio_eq_real (A : Set ℕ) : limsupRatio A = limsupRatioReal A := by
  set u : ℕ → EReal :=
    fun X => ((((A ∩ Set.Icc 1 X).ncard : ℝ) / Real.sqrt X : ℝ) : EReal) with hu
  set v : ℝ → EReal :=
    fun x => ((((A ∩ Set.Icc 1 ⌊x⌋₊).ncard : ℝ) / Real.sqrt x : ℝ) : EReal) with hv
  have hvu : v ∘ (Nat.cast : ℕ → ℝ) = u := by
    funext X; simp [hu, hv, Nat.floor_natCast]
  apply le_antisymm
  · -- integers are among the reals
    change limsup u atTop ≤ limsup v atTop
    rw [← hvu, Filter.limsup_comp (u := v) (v := (Nat.cast : ℕ → ℝ))]
    exact Filter.limsup_le_limsup_of_le tendsto_natCast_atTop_atTop
  · -- `A(x)/√x ≤ A(⌊x⌋)/√⌊x⌋`
    change limsup v atTop ≤ limsup u atTop
    have hle : v ≤ᶠ[atTop] u ∘ (Nat.floor : ℝ → ℕ) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hfl : 1 ≤ ⌊x⌋₊ := Nat.one_le_floor_iff _ |>.2 hx
      have hpos : 0 < Real.sqrt (⌊x⌋₊ : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hfl)
      simp only [hu, hv, Function.comp_apply, EReal.coe_le_coe_iff]
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos
      exact Real.sqrt_le_sqrt (Nat.floor_le (by linarith))
    calc limsup v atTop ≤ limsup (u ∘ (Nat.floor : ℝ → ℕ)) atTop := Filter.limsup_le_limsup hle
      _ = limsup u (map (Nat.floor : ℝ → ℕ) atTop) := Filter.limsup_comp _ _ _
      _ ≤ limsup u atTop := Filter.limsup_le_limsup_of_le tendsto_nat_floor_atTop

/-- **Nathanson's constant `β₂`**: the infimum, over all bases `A` of order two, of
`limsup_{X→∞} #(A ∩ [1, X]) / √X`. -/
def beta2 : EReal := ⨅ (A : Set ℕ) (_ : IsBasisOrderTwo A), limsupRatio A

section
open Classical

/-- Adding `[0, N₀]` to a thin asymptotic basis gives a basis with the same asymptotic. -/
lemma exists_basis_tendsto :
    ∃ A : Set ℕ, IsBasisOrderTwo A ∧
      Tendsto (fun X : ℕ => ((A ∩ Set.Icc 1 X).ncard : ℝ) / Real.sqrt X)
        atTop (𝓝 (Real.sqrt (8 / Real.pi))) := by
  obtain ⟨A, _, ⟨N₀, hcov⟩, hlim⟩ := thin_basis_order_two
  refine ⟨A ∪ Set.Iic N₀, ?_, ?_⟩
  · intro n
    rcases le_or_gt N₀ n with h | h
    · obtain ⟨a, ha, b, hb, hab⟩ := hcov n h
      exact ⟨a, Or.inl ha, b, Or.inl hb, hab⟩
    · exact ⟨n, Or.inr (Set.mem_Iic.2 h.le), 0, Or.inr (Set.mem_Iic.2 (Nat.zero_le _)), by simp⟩
  · set A' := A ∪ Set.Iic N₀
    have hlow : ∀ X : ℕ, cnt A X ≤ cnt A' X := by
      intro X
      apply Finset.card_le_card
      intro a ha
      obtain ⟨h1, h2, h3⟩ := mem_S.1 ha
      exact mem_S.2 ⟨h1, h2, Or.inl h3⟩
    have hup : ∀ X : ℕ, cnt A' X ≤ cnt A X + N₀ := by
      intro X
      have hsub : S A' X ⊆ S A X ∪ Finset.Icc 1 N₀ := by
        intro a ha
        obtain ⟨h1, h2, h3⟩ := mem_S.1 ha
        rcases h3 with h3 | h3
        · exact Finset.mem_union_left _ (mem_S.2 ⟨h1, h2, h3⟩)
        · exact Finset.mem_union_right _ (Finset.mem_Icc.2 ⟨h1, Set.mem_Iic.1 h3⟩)
      calc cnt A' X ≤ (S A X ∪ Finset.Icc 1 N₀).card := Finset.card_le_card hsub
        _ ≤ (S A X).card + (Finset.Icc 1 N₀).card := Finset.card_union_le _ _
        _ = cnt A X + N₀ := by simp [cnt]
    have hsqrt : Tendsto (fun X : ℕ => Real.sqrt (X : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hzero : Tendsto (fun X : ℕ => (N₀ : ℝ) / Real.sqrt X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt
    have hupper := hlim.add hzero
    rw [add_zero] at hupper
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim hupper ?_ ?_
    · intro X
      simp only [ncard_eq_cnt]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hlow X) (Real.sqrt_nonneg _)
    · intro X
      simp only [ncard_eq_cnt]
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hup X) (Real.sqrt_nonneg _)

end

/-- (a) Every basis of order two has `limsup ≥ √(8/π)` (Stöhr). -/
theorem le_limsupRatio_of_isBasis (A : Set ℕ) (hA : IsBasisOrderTwo A) :
    ((Real.sqrt (8 / Real.pi) : ℝ) : EReal) ≤ limsupRatio A :=
  stohr_limsup A 0 (fun n _ => hA n)

/-- (b) Some basis of order two has `limsup = √(8/π)` (indeed the ratio converges). -/
theorem exists_basis_limsupRatio_eq :
    ∃ A : Set ℕ, IsBasisOrderTwo A ∧ limsupRatio A = ((Real.sqrt (8 / Real.pi) : ℝ) : EReal) := by
  obtain ⟨A, hA, hlim⟩ := exists_basis_tendsto
  exact ⟨A, hA, ((continuous_coe_real_ereal.tendsto _).comp hlim).limsup_eq⟩

/-- **Main theorem.** Nathanson's constant `β₂` equals `√(8/π)`. -/
theorem beta2_eq : beta2 = ((Real.sqrt (8 / Real.pi) : ℝ) : EReal) := by
  apply le_antisymm
  · obtain ⟨A, hA, h⟩ := exists_basis_limsupRatio_eq
    exact (iInf₂_le A hA).trans h.le
  · exact le_iInf₂ fun A hA => le_limsupRatio_of_isBasis A hA

/-- The infimum defining `β₂` is attained. -/
theorem beta2_attained : ∃ A : Set ℕ, IsBasisOrderTwo A ∧ limsupRatio A = beta2 := by
  obtain ⟨A, hA, h⟩ := exists_basis_limsupRatio_eq
  exact ⟨A, hA, h.trans beta2_eq.symm⟩

/-- The main theorem with Nathanson's real-variable limsup. -/
theorem beta2_eq_real :
    ⨅ (A : Set ℕ) (_ : IsBasisOrderTwo A), limsupRatioReal A =
      ((Real.sqrt (8 / Real.pi) : ℝ) : EReal) := by
  simp_rw [← limsupRatio_eq_real]
  exact beta2_eq

end Basis
