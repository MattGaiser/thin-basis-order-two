import Basis.Reduction

/-! # Finite-basis corollary from the main theorem -/

open Filter Topology Real

noncomputable section
namespace Basis
open Classical

lemma cnt_le_self (A : Set ℕ) (Y : ℕ) : cnt A Y ≤ Y := by
  have : S A Y ⊆ Finset.Icc 1 Y := Finset.filter_subset _ _
  simpa [cnt] using Finset.card_le_card this

lemma sqrt_c0_pi : √(8 / π) * √(π / 8) = 1 := by
  rw [← Real.sqrt_mul (by positivity)]
  rw [show 8 / π * (π / 8) = 1 by field_simp]
  simp

theorem finite_of_thin (A : Set ℕ) (N₀ : ℕ)
    (hcov : ∀ n ≥ N₀, ∃ a ∈ A, ∃ b ∈ A, a + b = n)
    (hlim : Tendsto (fun X : ℕ => ((A ∩ Set.Icc 1 X).ncard : ℝ) / √(X : ℝ))
      atTop (𝓝 (√(8 / π))))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ T : Finset ℕ, T.card ≤ k ∧
      ∀ n : ℕ, (n : ℝ) ≤ (π / 8 - ε) * k ^ 2 → ∃ a ∈ T, ∃ b ∈ T, a + b = n := by
  set c0 := √(8 / π)
  set θ := max (π / 8 - ε) 0 with hθ
  have hθ0 : 0 ≤ θ := le_max_right _ _
  have hθlt : θ < π / 8 := max_lt (by linarith) (by positivity)
  have hsθ : √θ < √(π / 8) := Real.sqrt_lt_sqrt hθ0 hθlt
  have hc0pos : 0 < c0 := Real.sqrt_pos.2 (by positivity)
  set γ := 1 - c0 * √θ with hγ
  have hγpos : 0 < γ := by
    have := mul_lt_mul_of_pos_left hsθ hc0pos
    rw [sqrt_c0_pi] at this
    linarith
  set δ := γ / (2 * (√θ + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  have hδθ : δ * √θ ≤ γ / 2 := by
    rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : 0 ≤ √θ := Real.sqrt_nonneg _
    nlinarith
  -- uniform upper bound on the counting function
  simp_rw [ncard_eq_cnt] at hlim
  have hev := (tendsto_order.1 hlim).2 (c0 + δ) (by linarith)
  obtain ⟨Y0, hY0⟩ := eventually_atTop.1 hev
  have hbound : ∀ Y : ℕ, (cnt A Y : ℝ) ≤ (c0 + δ) * √(Y : ℝ) + Y0 := by
    intro Y
    rcases lt_or_ge Y Y0 with h | h
    · have : (cnt A Y : ℝ) ≤ Y0 := by exact_mod_cast (cnt_le_self A Y).trans h.le
      have : 0 ≤ (c0 + δ) * √(Y : ℝ) := by positivity
      linarith
    · have hr := hY0 Y h
      rcases Nat.eq_zero_or_pos Y with hY | hY
      · subst hY; simp [cnt_le_self]
        have := cnt_le_self A 0
        have : cnt A 0 = 0 := by omega
        simp [this]
      · have hs : 0 < √(Y : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hY)
        rw [div_lt_iff₀ hs] at hr
        have : (0:ℝ) ≤ Y0 := Nat.cast_nonneg _
        linarith
  set M : ℝ := N₀ + 1 + Y0
  filter_upwards [eventually_gt_atTop ⌈2 * M / γ⌉₊] with k hk
  have hk' : 2 * M / γ < k := Nat.lt_of_ceil_lt hk
  set Y := ⌊(π / 8 - ε) * k ^ 2⌋₊
  refine ⟨Finset.range (N₀ + 1) ∪ S A Y, ?_, ?_⟩
  · -- cardinality
    have h1 := Finset.card_union_le (Finset.range (N₀ + 1)) (S A Y)
    rw [Finset.card_range] at h1
    have hY : (Y : ℝ) ≤ θ * k ^ 2 := by
      rcases le_or_gt (π / 8 - ε) 0 with h | h
      · have : Y = 0 := Nat.floor_eq_zero.2 (by nlinarith [sq_nonneg (k:ℝ)])
        rw [this]; simp; positivity
      · calc (Y : ℝ) ≤ (π / 8 - ε) * k ^ 2 := Nat.floor_le (by positivity)
          _ ≤ θ * k ^ 2 := by gcongr; exact le_max_left _ _
    have hsY : √(Y : ℝ) ≤ √θ * k := by
      calc √(Y : ℝ) ≤ √(θ * k ^ 2) := Real.sqrt_le_sqrt hY
        _ = √θ * k := by rw [Real.sqrt_mul hθ0, Real.sqrt_sq (Nat.cast_nonneg k)]
    have hc := hbound Y
    have h2 : (cnt A Y : ℝ) ≤ (1 - γ / 2) * k + Y0 := by
      have : (c0 + δ) * √(Y : ℝ) ≤ (c0 + δ) * (√θ * k) :=
        mul_le_mul_of_nonneg_left hsY (by positivity)
      have e : (c0 + δ) * (√θ * k) = (c0 * √θ) * k + (δ * √θ) * k := by ring
      have : (δ * √θ) * k ≤ (γ / 2) * k := mul_le_mul_of_nonneg_right hδθ (Nat.cast_nonneg k)
      have e2 : (1 - γ / 2) * (k:ℝ) = (c0 * √θ) * k + (γ / 2) * k := by rw [hγ]; ring
      linarith
    have h3 : 2 * M < γ * k := by rw [div_lt_iff₀ hγpos] at hk'; linarith
    have h4 : ((Finset.range (N₀ + 1) ∪ S A Y).card : ℝ) ≤ N₀ + 1 + cnt A Y := by
      rw [cnt]; exact_mod_cast h1
    have : ((Finset.range (N₀ + 1) ∪ S A Y).card : ℝ) ≤ k := by
      simp only [M] at h3
      linarith
    exact_mod_cast this
  · -- coverage
    intro n hn
    have hnY : n ≤ Y := Nat.le_floor hn
    rcases lt_or_ge n (N₀ + 1) with h | h
    · refine ⟨0, Finset.mem_union_left _ (by simp), n, Finset.mem_union_left _ (by simpa using h), by simp⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := hcov n (by omega)
      by_cases ha0 : a = 0
      · refine ⟨0, Finset.mem_union_left _ (by simp), n, ?_, by simp⟩
        exact Finset.mem_union_right _ (mem_S.2 ⟨by omega, hnY, by subst ha0; simpa [← hab] using hb⟩)
      by_cases hb0 : b = 0
      · refine ⟨n, ?_, 0, Finset.mem_union_left _ (by simp), by simp⟩
        exact Finset.mem_union_right _ (mem_S.2 ⟨by omega, hnY, by subst hb0; simpa [← hab] using ha⟩)
      exact ⟨a, Finset.mem_union_right _ (mem_S.2 ⟨by omega, by omega, ha⟩),
        b, Finset.mem_union_right _ (mem_S.2 ⟨by omega, by omega, hb⟩), hab⟩

end Basis
