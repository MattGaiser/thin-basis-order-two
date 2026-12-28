import Basis.Patch

/-! # Counting progression points annulus by annulus (b1, BLUEPRINT E4). -/

open Filter Topology Real

noncomputable section
namespace Basis
open Classical

/-- `∫_{D_k ∩ (-∞, c]} ψ` in closed form. -/
def Ψk (k : ℕ) (c : ℝ) : ℝ := √(8 / π) * (√(max ((3:ℝ) ^ k) (min c (3 ^ (k + 1)))) - √((3:ℝ) ^ k))

lemma sqrt_pow3 (k : ℕ) : √((3:ℝ) ^ k) = √3 ^ k := by
  have : (3:ℝ) ^ k = (√3 ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  rw [this, Real.sqrt_sq (by positivity)]

lemma Ψk_telescope (X : ℝ) (hX : 1 ≤ X) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (√(max ((3:ℝ) ^ k) (min X (3 ^ (k + 1)))) - √((3:ℝ) ^ k)) =
      √(max 1 (min X (3 ^ (N + 1)))) - 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    rcases le_total X (3 ^ (N + 1)) with h | h
    · have h1 : min X ((3:ℝ) ^ (N + 1 + 1)) = X := min_eq_left (h.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
      rw [min_eq_left h, h1, max_eq_left (le_trans h (le_refl _)) |>.symm.symm.trans rfl |> fun _ =>
        max_eq_left (show (3:ℝ) ^ (N + 1) ≥ X from h)]
      ring
    · have h3 : (1:ℝ) ≤ 3 ^ (N + 1) := one_le_pow₀ (by norm_num)
      rw [min_eq_right h, max_eq_right h3]
      have h4 : (3:ℝ) ^ (N + 1) ≤ min X (3 ^ (N + 1 + 1)) :=
        le_min h (pow_le_pow_right₀ (by norm_num) (by omega))
      rw [max_eq_right h4, max_eq_right (h3.trans h4)]
      ring

/-- Points of a residue class in a real interval. -/
lemma ap_count (r : ℤ) (a : ℕ) (ha : 0 < a) (A U : ℝ) (T : Finset ℕ)
    (hT : ∀ x ∈ T, (x : ℤ) ≡ r [ZMOD a] ∧ A ≤ x ∧ (x : ℝ) ≤ U) :
    (T.card : ℝ) ≤ max 0 (U - A) / a + 1 := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  set q : ℕ → ℤ := fun x => ((x : ℤ) - r) / a
  have hq : ∀ x ∈ T, ((x : ℤ) - r) = a * q x := by
    intro x hx
    have hd : (a : ℤ) ∣ (x : ℤ) - r := (Int.ModEq.dvd (hT x hx).1.symm)
    exact (Int.mul_ediv_cancel' hd).symm
  have hmem : ∀ x ∈ T, q x ∈ Finset.Icc ⌈(A - r) / a⌉ ⌊(U - r) / a⌋ := by
    intro x hx
    obtain ⟨-, h1, h2⟩ := hT x hx
    have e : ((x : ℤ) : ℝ) - r = a * q x := by exact_mod_cast hq x hx
    push_cast at e
    rw [Finset.mem_Icc]
    constructor
    · apply Int.ceil_le.2
      rw [div_le_iff₀ ha']; linarith
    · apply Int.le_floor.2
      rw [le_div_iff₀ ha']; linarith
  have hinj : Set.InjOn q T := by
    intro x hx y hy h
    have e1 := hq x hx; have e2 := hq y hy
    have : (x : ℤ) = y := by rw [h] at e1; linarith
    exact_mod_cast this
  have h1 := Finset.card_le_card_of_injOn q hmem hinj
  rw [Int.card_Icc] at h1
  set u := (U - r) / a
  set v := (A - r) / a
  have huv : u - v = (U - A) / a := by simp only [u, v]; ring
  have h2 : ((⌊u⌋ + 1 - ⌈v⌉ : ℤ) : ℝ) ≤ u - v + 1 := by
    push_cast; linarith [Int.floor_le u, Int.le_ceil v]
  have h3 : ((T.card : ℤ) : ℝ) ≤ max 0 (U - A) / a + 1 := by
    have : (T.card : ℤ) ≤ (⌊u⌋ + 1 - ⌈v⌉).toNat := by exact_mod_cast h1
    rcases le_or_gt 0 (⌊u⌋ + 1 - ⌈v⌉) with h | h
    · rw [Int.toNat_of_nonneg h] at this
      have : ((T.card : ℤ) : ℝ) ≤ ((⌊u⌋ + 1 - ⌈v⌉ : ℤ) : ℝ) := by exact_mod_cast this
      have h4 : (U - A) / a ≤ max 0 (U - A) / a :=
        div_le_div_of_nonneg_right (le_max_right _ _) ha'.le
      linarith
    · rw [Int.toNat_of_nonpos h.le] at this
      have : ((T.card : ℤ) : ℝ) ≤ 0 := by exact_mod_cast this
      have : 0 ≤ max 0 (U - A) / a := div_nonneg (le_max_left _ _) ha'.le
      linarith
  exact_mod_cast h3

/-- **Counting (BLUEPRINT E4).** A set of positive integers covered, annulus by annulus, by
progressions whose density cdf follows `ψ` up to `δ k √3^k`, with at most `δ k √3^k`
progressions and `δ k → 0`, has the asymptotic upper bound. -/
theorem count_of_annuli (B : Set ℕ) (I : ℕ → Type) [∀ k, Fintype (I k)]
    (r : ∀ k, I k → ℤ) (a : ∀ k, I k → ℕ) (L U : ∀ k, I k → ℝ) (ha : ∀ k i, 0 < a k i)
    (hcov : ∀ x ∈ B, 1 ≤ x → ∃ k i, (x : ℤ) ≡ r k i [ZMOD a k i] ∧ L k i ≤ x ∧ (x : ℝ) ≤ U k i)
    (hlow : ∀ k i, (3:ℝ) ^ k ≤ 2 * L k i)
    (δ : ℕ → ℝ) (hδ : ∀ η > 0, ∀ᶠ k in atTop, δ k ≤ η)
    (hdens : ∀ k (c : ℝ), ∑ i, max 0 (min (U k i) c - L k i) / a k i ≤ Ψk k c + δ k * √3 ^ k)
    (hnum : ∀ k, (Fintype.card (I k) : ℝ) ≤ δ k * √3 ^ k) :
    ∀ ε > 0, ∃ C : ℝ, ∀ X : ℕ, (cnt B X : ℝ) ≤ (√(8 / π) + ε) * √(X : ℝ) + C := by
  intro ε hε
  have hδ0 : ∀ k, 0 ≤ δ k := fun k => by
    have := hnum k
    have h3 : 0 < √3 ^ k := by positivity
    by_contra h; push_neg at h
    have : δ k * √3 ^ k < 0 := mul_neg_of_neg_of_pos h h3
    linarith [(Nat.cast_nonneg _ : (0:ℝ) ≤ Fintype.card (I k))]
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hδ (ε / 9) (by positivity))
  set C : ℝ := ∑ k ∈ Finset.range k₀, 2 * δ k * √3 ^ k
  refine ⟨C, fun X => ?_⟩
  rcases Nat.eq_zero_or_pos X with hX | hX
  · subst hX
    have : cnt B 0 = 0 := by
      unfold cnt; rw [Finset.card_eq_zero]; ext x; simp [mem_S]; omega
    rw [this]; simp only [CharP.cast_eq_zero, Real.sqrt_zero, mul_zero, zero_add]
    exact Finset.sum_nonneg fun k _ => by have := hδ0 k; positivity
  have hX1 : (1:ℝ) ≤ X := by exact_mod_cast hX
  set N := Nat.log 3 (2 * X)
  have hN : 3 ^ N ≤ 2 * X := Nat.pow_log_le_self 3 (by omega)
  have hN' : 2 * X < 3 ^ (N + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  -- covering of S B X
  set T : (k : ℕ) → I k → Finset ℕ := fun k i => (S B X).filter (fun x =>
    (x : ℤ) ≡ r k i [ZMOD a k i] ∧ L k i ≤ x ∧ (x : ℝ) ≤ U k i)
  have hsub : S B X ⊆ (Finset.range (N + 1)).biUnion (fun k =>
      (Finset.univ : Finset (I k)).biUnion (fun i => T k i)) := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := mem_S.1 hx
    obtain ⟨k, i, hr, hL, hU⟩ := hcov x h3 h1
    rw [Finset.mem_biUnion]
    refine ⟨k, ?_, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨hx, hr, hL, hU⟩⟩⟩
    rw [Finset.mem_range]
    by_contra hk; push_neg at hk
    have h4 := hlow k i
    have h5 : (3:ℝ) ^ (N + 1) ≤ 3 ^ k := pow_le_pow_right₀ (by norm_num) hk
    have h6 : ((2 * X : ℕ) : ℝ) < 3 ^ (N + 1) := by exact_mod_cast hN'
    have h7 : (x : ℝ) ≤ X := by exact_mod_cast h2
    push_cast at h6
    linarith
  have hcard : (cnt B X : ℝ) ≤ ∑ k ∈ Finset.range (N + 1), ∑ i, ((T k i).card : ℝ) := by
    have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ∀ k, ((Finset.univ : Finset (I k)).biUnion (fun i => T k i)).card ≤ ∑ i, (T k i).card :=
      fun k => Finset.card_biUnion_le
    have : cnt B X ≤ ∑ k ∈ Finset.range (N + 1), ∑ i, (T k i).card :=
      this.trans (Finset.sum_le_sum fun k _ => h2 k)
    exact_mod_cast this
  have hT : ∀ k i, ((T k i).card : ℝ) ≤ max 0 (min (U k i) X - L k i) / a k i + 1 := by
    intro k i
    apply ap_count (r k i) (a k i) (ha k i) (L k i) (min (U k i) X)
    intro x hx
    obtain ⟨hxS, hr, hL, hU⟩ := Finset.mem_filter.1 hx
    have := (mem_S.1 hxS).2.1
    exact ⟨hr, hL, le_min hU (by exact_mod_cast this)⟩
  have hk : ∀ k, ∑ i, ((T k i).card : ℝ) ≤ Ψk k X + 2 * δ k * √3 ^ k := by
    intro k
    calc ∑ i, ((T k i).card : ℝ) ≤ ∑ i, (max 0 (min (U k i) X - L k i) / a k i + 1) :=
          Finset.sum_le_sum fun i _ => hT k i
      _ = ∑ i, max 0 (min (U k i) X - L k i) / a k i + Fintype.card (I k) := by
          rw [Finset.sum_add_distrib]; simp
      _ ≤ _ := by have := hdens k X; have := hnum k; linarith
  have htel := Ψk_telescope X hX1 N
  have hΨ : ∑ k ∈ Finset.range (N + 1), Ψk k X ≤ √(8 / π) * √(X : ℝ) := by
    unfold Ψk
    rw [← Finset.mul_sum, htel]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    have : √(max 1 (min (X : ℝ) (3 ^ (N + 1)))) ≤ √(X : ℝ) :=
      Real.sqrt_le_sqrt (max_le hX1 (min_le_left _ _))
    linarith
  have hδsum : ∑ k ∈ Finset.range (N + 1), 2 * δ k * √3 ^ k ≤ C + ε * √(X : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (fun k => k < k₀)]
    have h1 : ∑ k ∈ (Finset.range (N + 1)).filter (fun k => k < k₀), 2 * δ k * √3 ^ k ≤ C := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; exact hk.2
      · intro k _ _; have := hδ0 k; positivity
    have h2 : ∑ k ∈ (Finset.range (N + 1)).filter (fun k => ¬ k < k₀), 2 * δ k * √3 ^ k ≤
        ∑ k ∈ Finset.range (N + 1), 2 * (ε / 9) * √3 ^ k := by
      calc _ ≤ ∑ k ∈ (Finset.range (N + 1)).filter (fun k => ¬ k < k₀), 2 * (ε / 9) * √3 ^ k := by
            apply Finset.sum_le_sum; intro k hk
            simp only [Finset.mem_filter] at hk
            have := hk₀ k (by omega)
            have : 0 ≤ √3 ^ k := by positivity
            nlinarith
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
    have hgeo := sum_sqrt_pow_three N
    have h3 : √((3:ℝ) ^ N) ≤ √2 * √(X : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
    have h4 : √(2:ℝ) ≤ 3 / 2 := by
      rw [show (3 / 2 : ℝ) = √((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h5 : ∑ k ∈ Finset.range (N + 1), 2 * (ε / 9) * √((3:ℝ) ^ k) ≤ ε * √(X : ℝ) := by
      rw [← Finset.mul_sum]
      calc 2 * (ε / 9) * ∑ k ∈ Finset.range (N + 1), √((3:ℝ) ^ k) ≤
            2 * (ε / 9) * (3 * (√2 * √(X : ℝ))) := by gcongr; linarith
        _ ≤ 2 * (ε / 9) * (3 * (3 / 2 * √(X : ℝ))) := by gcongr
        _ = ε * √(X : ℝ) := by ring
    simp_rw [sqrt_pow3] at h5
    linarith
  calc (cnt B X : ℝ) ≤ ∑ k ∈ Finset.range (N + 1), ∑ i, ((T k i).card : ℝ) := hcard
    _ ≤ ∑ k ∈ Finset.range (N + 1), (Ψk k X + 2 * δ k * √3 ^ k) := Finset.sum_le_sum fun k _ => hk k
    _ = ∑ k ∈ Finset.range (N + 1), Ψk k X + ∑ k ∈ Finset.range (N + 1), 2 * δ k * √3 ^ k :=
        Finset.sum_add_distrib
    _ ≤ _ := by linarith

end Basis
