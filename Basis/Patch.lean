import Basis.Reduction

/-! # Patch: covering the exceptional sums by an elementary set (basis.md §9) -/

open Filter Topology Real

noncomputable section
namespace Basis
open Classical

/-- Nat division: `(a+b)/q ≤ a/q + b/q + 1`. -/
lemma add_div_le (a b q : ℕ) (hq : 0 < q) : (a + b) / q ≤ a / q + b / q + 1 := by
  have h1 : a < a / q * q + q := Nat.lt_div_mul_add hq
  have h2 : b < b / q * q + q := Nat.lt_div_mul_add hq
  have : (a + b) / q < a / q + b / q + 2 := by
    rw [Nat.div_lt_iff_lt_mul hq]
    nlinarith
  omega

/-- The elementary cover of the integers of `[N,3N)` lying in the intervals of `E`. -/
def coverSet (N q : ℕ) (E : Finset (ℕ × ℕ)) : Finset ℕ :=
  Finset.Ico (N / 4) (N / 4 + q) ∪
    E.biUnion (fun p => ((Finset.Icc p.1 p.2) ∩ Finset.Ico N (3 * N)).image
      (fun s => q * ((s - N / 4) / q)))

lemma coverSet_bounds {N q : ℕ} {E : Finset (ℕ × ℕ)} (hq : 1 ≤ q) (hqN : 8 * q ≤ N) :
    ∀ x ∈ coverSet N q E, N ≤ 8 * x ∧ x ≤ 3 * N := by
  intro x hx
  rcases Finset.mem_union.1 hx with h | h
  · rw [Finset.mem_Ico] at h; omega
  · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.1 h
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hp
    rw [Finset.mem_inter, Finset.mem_Ico] at hs
    have h1 : q * ((s - N / 4) / q) ≤ s - N / 4 := Nat.mul_div_le _ _
    have h2 : s - N / 4 < q * ((s - N / 4) / q) + q := by
      have := Nat.lt_div_mul_add (a := s - N / 4) (by omega : 0 < q)
      linarith [mul_comm q ((s - N / 4) / q)]
    omega

lemma coverSet_covers {N q : ℕ} {E : Finset (ℕ × ℕ)} (hq : 1 ≤ q) (s : ℕ) (hs1 : N ≤ s)
    (hs2 : s < 3 * N) (hsE : ∃ p ∈ E, p.1 ≤ s ∧ s ≤ p.2) :
    ∃ a ∈ coverSet N q E, ∃ b ∈ coverSet N q E, a + b = s := by
  obtain ⟨p, hp, hp1, hp2⟩ := hsE
  refine ⟨N / 4 + (s - N / 4) % q, ?_, q * ((s - N / 4) / q), ?_, ?_⟩
  · apply Finset.mem_union_left
    rw [Finset.mem_Ico]
    have := Nat.mod_lt (s - N / 4) (by omega : q > 0)
    omega
  · apply Finset.mem_union_right
    refine Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_image.2 ⟨s, ?_, rfl⟩⟩
    rw [Finset.mem_inter, Finset.mem_Icc, Finset.mem_Ico]
    exact ⟨⟨hp1, hp2⟩, hs1, hs2⟩
  · have := Nat.mod_add_div (s - N / 4) q
    omega

lemma coverSet_card {N q : ℕ} {E : Finset (ℕ × ℕ)} (hq : 1 ≤ q) :
    ((coverSet N q E).card : ℝ) ≤ q + ∑ p ∈ E, (((p.2 - p.1 : ℕ) : ℝ) / q + 2) := by
  have hq0 : 0 < q := hq
  have h1 := Finset.card_union_le (Finset.Ico (N / 4) (N / 4 + q))
    (E.biUnion (fun p => ((Finset.Icc p.1 p.2) ∩ Finset.Ico N (3 * N)).image
      (fun s => q * ((s - N / 4) / q))))
  have h2 := Finset.card_biUnion_le (s := E) (t := fun p => ((Finset.Icc p.1 p.2) ∩
    Finset.Ico N (3 * N)).image (fun s => q * ((s - N / 4) / q)))
  rw [Nat.card_Ico, Nat.add_sub_cancel_left] at h1
  have h3 : ∀ p ∈ E, ((((Finset.Icc p.1 p.2) ∩ Finset.Ico N (3 * N)).image
      (fun s => q * ((s - N / 4) / q))).card : ℝ) ≤ ((p.2 - p.1 : ℕ) : ℝ) / q + 2 := by
    intro p _
    set l := p.1; set r := p.2
    have hsub : (((Finset.Icc l r) ∩ Finset.Ico N (3 * N)).image
        (fun s => q * ((s - N / 4) / q))) ⊆
        (Finset.Icc ((l - N / 4) / q) ((r - N / 4) / q)).image (fun t => q * t) := by
      intro x hx
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
      rw [Finset.mem_inter, Finset.mem_Icc] at hs
      refine Finset.mem_image.2 ⟨(s - N / 4) / q, ?_, rfl⟩
      rw [Finset.mem_Icc]
      exact ⟨Nat.div_le_div_right (by omega), Nat.div_le_div_right (by omega)⟩
    have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Nat.card_Icc] at hc
    have hk : (r - N / 4) / q ≤ (l - N / 4) / q + (r - l) / q + 1 := by
      have : r - N / 4 ≤ (l - N / 4) + (r - l) := by omega
      calc (r - N / 4) / q ≤ ((l - N / 4) + (r - l)) / q := Nat.div_le_div_right this
        _ ≤ _ := add_div_le _ _ _ hq0
    have hc' : ((((Finset.Icc l r) ∩ Finset.Ico N (3 * N)).image
        (fun s => q * ((s - N / 4) / q))).card) ≤ (r - l) / q + 2 := by
      generalize (l - N / 4) / q = u at hc hk
      generalize (r - N / 4) / q = v at hc hk
      generalize (r - l) / q = w at hc hk ⊢
      omega
    have hdiv : (((r - l) / q : ℕ) : ℝ) ≤ ((r - l : ℕ) : ℝ) / q := Nat.cast_div_le
    have : ((((Finset.Icc l r) ∩ Finset.Ico N (3 * N)).image
        (fun s => q * ((s - N / 4) / q))).card : ℝ) ≤ (((r - l) / q : ℕ) : ℝ) + 2 := by
      exact_mod_cast hc'
    linarith
  have h4 : (((E.biUnion (fun p => ((Finset.Icc p.1 p.2) ∩ Finset.Ico N (3 * N)).image
      (fun s => q * ((s - N / 4) / q)))).card : ℕ) : ℝ) ≤
      ∑ p ∈ E, (((p.2 - p.1 : ℕ) : ℝ) / q + 2) := by
    calc _ ≤ ((∑ p ∈ E, (((Finset.Icc p.1 p.2) ∩ Finset.Ico N (3 * N)).image
          (fun s => q * ((s - N / 4) / q))).card : ℕ) : ℝ) := by exact_mod_cast h2
      _ = ∑ p ∈ E, ((((Finset.Icc p.1 p.2) ∩ Finset.Ico N (3 * N)).image
          (fun s => q * ((s - N / 4) / q))).card : ℝ) := by push_cast; rfl
      _ ≤ _ := Finset.sum_le_sum h3
  have h5 : ((coverSet N q E).card : ℝ) ≤ (q : ℝ) + ((E.biUnion (fun p => ((Finset.Icc p.1 p.2) ∩
      Finset.Ico N (3 * N)).image (fun s => q * ((s - N / 4) / q)))).card : ℝ) := by
    rw [coverSet]; exact_mod_cast h1
  linarith

/-- Partial sums of `√(3^n)` are at most `3 √(3^m)`. -/
lemma sum_sqrt_pow_three (m : ℕ) :
    ∑ n ∈ Finset.range (m + 1), √((3:ℝ) ^ n) ≤ 3 * √((3:ℝ) ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h3 : (3 / 2 : ℝ) ≤ √3 := by
      rw [show (3 / 2 : ℝ) = √((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have e : √((3:ℝ) ^ (m + 1)) = √3 * √((3:ℝ) ^ m) := by
      rw [pow_succ, Real.sqrt_mul (by positivity), mul_comm]
    rw [e]
    have : 0 ≤ √((3:ℝ) ^ m) := Real.sqrt_nonneg _
    nlinarith

/-- A union of blocks `P n ⊆ [3^n/8, ∞)` with `|P n| = o(3^{n/2})` has counting function `o(√X)`. -/
lemma union_count (P : ℕ → Finset ℕ) (hP : ∀ n, ∀ x ∈ P n, 3 ^ n ≤ 8 * x)
    (hsize : ∀ η > 0, ∀ᶠ n in atTop, ((P n).card : ℝ) ≤ η * √((3:ℝ) ^ n)) :
    ∀ ε > 0, ∃ C : ℝ, ∀ X : ℕ,
      (({x | ∃ n, x ∈ P n} ∩ Set.Icc 1 X).ncard : ℝ) ≤ ε * √(X : ℝ) + C := by
  intro ε hε
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 (hsize (ε / 9) (by positivity))
  refine ⟨∑ n ∈ Finset.range n₂, ((P n).card : ℝ), fun X => ?_⟩
  rcases Nat.eq_zero_or_pos X with hX | hX
  · subst hX
    have : ({x | ∃ n, x ∈ P n} ∩ Set.Icc 1 0) = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]; omega
    rw [this]; simp; positivity
  set M := Nat.log 3 (8 * X)
  have hM : 3 ^ M ≤ 8 * X := Nat.pow_log_le_self 3 (by omega)
  have hsub : {x | ∃ n, x ∈ P n} ∩ Set.Icc 1 X ⊆ ↑((Finset.range (M + 1)).biUnion P) := by
    rintro x ⟨⟨n, hn⟩, hx⟩
    simp only [Finset.coe_biUnion, Finset.coe_range, Set.mem_Iio, Set.mem_iUnion, Finset.mem_coe]
    refine ⟨n, ?_, hn⟩
    have h1 := hP n x hn
    have : 3 ^ n ≤ 8 * X := h1.trans (by have := hx.2; omega)
    have := Nat.le_log_of_pow_le (by norm_num) this
    omega
  have hc1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hc1
  have hc2 := hc1.trans Finset.card_biUnion_le
  have hc3 : (({x | ∃ n, x ∈ P n} ∩ Set.Icc 1 X).ncard : ℝ) ≤
      ∑ n ∈ Finset.range (M + 1), ((P n).card : ℝ) := by exact_mod_cast hc2
  refine hc3.trans ?_
  -- split the sum at n₂
  have hsplit : ∑ n ∈ Finset.range (M + 1), ((P n).card : ℝ) ≤
      ∑ n ∈ Finset.range n₂, ((P n).card : ℝ) +
        ∑ n ∈ Finset.range (M + 1), ε / 9 * √((3:ℝ) ^ n) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (M + 1)) (fun n => n < n₂)]
    gcongr
    · intro n hn; simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢; exact hn.2
    · calc _ ≤ ∑ n ∈ (Finset.range (M + 1)).filter (fun n => ¬ n < n₂), ε / 9 * √((3:ℝ) ^ n) := by
            apply Finset.sum_le_sum
            intro n hn
            simp only [Finset.mem_filter] at hn
            exact hn₂ n (by omega)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
  refine hsplit.trans ?_
  rw [← Finset.mul_sum]
  have hgeo := sum_sqrt_pow_three M
  have hsq : √((3:ℝ) ^ M) ≤ √8 * √(X : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hM)
  have h8 : √(8:ℝ) ≤ 3 := by
    rw [show (3:ℝ) = √(3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have : ε / 9 * ∑ n ∈ Finset.range (M + 1), √((3:ℝ) ^ n) ≤ ε * √(X : ℝ) := by
    calc ε / 9 * ∑ n ∈ Finset.range (M + 1), √((3:ℝ) ^ n) ≤ ε / 9 * (3 * (√8 * √(X : ℝ))) := by
          gcongr; exact hgeo.trans (by linarith)
      _ ≤ ε / 9 * (3 * (3 * √(X : ℝ))) := by gcongr
      _ = ε * √(X : ℝ) := by ring
  linarith

/-- **Patch.** A set `B` with the asymptotic upper bound whose uncovered sums in each annulus
`[3^n, 3^{n+1})` lie in `o(3^{n/2})` integer intervals of total length `o(3^n)` can be enlarged,
keeping the upper bound, to a set covering all large integers. -/
theorem patch (B : Set ℕ) (h0 : 0 ∉ B)
    (hup : ∀ ε > 0, ∃ C : ℝ, ∀ X : ℕ, (cnt B X : ℝ) ≤ (√(8 / π) + ε) * √(X : ℝ) + C)
    (E : ℕ → Finset (ℕ × ℕ))
    (hE : ∀ᶠ n in atTop, ∀ s, 3 ^ n ≤ s → s < 3 ^ (n + 1) →
        (¬ ∃ a ∈ B, ∃ b ∈ B, a + b = s) → ∃ p ∈ E n, p.1 ≤ s ∧ s ≤ p.2)
    (hsmall : ∀ ε > 0, ∀ᶠ n in atTop, ((E n).card : ℝ) ≤ ε * √((3:ℝ) ^ n) ∧
        (∑ p ∈ E n, ((p.2 - p.1 : ℕ) : ℝ)) ≤ ε * 3 ^ n) :
    ∃ A : Set ℕ, 0 ∉ A ∧ (∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ a ∈ A, ∃ b ∈ A, a + b = n) ∧
      ∀ ε > 0, ∃ C : ℝ, ∀ X : ℕ,
        ((A ∩ Set.Icc 1 X).ncard : ℝ) ≤ (√(8 / π) + ε) * √(X : ℝ) + C := by
  set L : ℕ → ℝ := fun n => ∑ p ∈ E n, ((p.2 - p.1 : ℕ) : ℝ) with hL
  set q : ℕ → ℕ := fun n => ⌊√(L n)⌋₊ + 1 with hq
  set P : ℕ → Finset ℕ := fun n =>
    if 8 * q n ≤ 3 ^ n then coverSet (3 ^ n) (q n) (E n) else ∅ with hPdef
  have hL0 : ∀ n, 0 ≤ L n := fun n => Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hq1 : ∀ n, 1 ≤ q n := fun n => by simp [hq]
  have hqle : ∀ n, (q n : ℝ) ≤ √(L n) + 1 := by
    intro n; simp only [hq]; push_cast
    linarith [Nat.floor_le (Real.sqrt_nonneg (L n))]
  have hqgt : ∀ n, √(L n) ≤ q n := by
    intro n; simp only [hq]; push_cast
    linarith [Nat.lt_floor_add_one (√(L n))]
  have hP : ∀ n, ∀ x ∈ P n, 3 ^ n ≤ 8 * x := by
    intro n x hx
    simp only [hPdef] at hx
    split_ifs at hx with h
    · exact (coverSet_bounds (hq1 n) h x hx).1
    · simp at hx
  have hPcard : ∀ n, ((P n).card : ℝ) ≤ 2 * √(L n) + 1 + 2 * (E n).card := by
    intro n
    simp only [hPdef]
    split_ifs with h
    · refine (coverSet_card (hq1 n)).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]
      have hq0 : (0:ℝ) < q n := by exact_mod_cast hq1 n
      have : L n / q n ≤ √(L n) := by
        rw [div_le_iff₀ hq0]
        calc L n = √(L n) * √(L n) := (Real.mul_self_sqrt (hL0 n)).symm
          _ ≤ √(L n) * q n := mul_le_mul_of_nonneg_left (hqgt n) (Real.sqrt_nonneg _)
      have := hqle n
      simp only [hL] at *
      linarith
    · simp; positivity
  have hsize : ∀ η > 0, ∀ᶠ n in atTop, ((P n).card : ℝ) ≤ η * √((3:ℝ) ^ n) := by
    intro η hη
    set ε' := min (η / 6) ((η / 4) ^ 2) with hε'
    have hε'pos : 0 < ε' := by positivity
    have hsε : √ε' ≤ η / 4 := by
      rw [← Real.sqrt_sq (by positivity : (0:ℝ) ≤ η / 4)]
      exact Real.sqrt_le_sqrt (min_le_right _ _)
    have hε6 : ε' ≤ η / 6 := min_le_left _ _
    have hgrow : ∀ᶠ n : ℕ in atTop, (1:ℝ) ≤ ε' * √((3:ℝ) ^ n) := by
      have := eventually_lt_sqrt 1 ε' hε'pos
      have h3 : Tendsto (fun n : ℕ => 3 ^ n) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      filter_upwards [h3.eventually this] with n hn
      push_cast at hn
      exact hn.le
    filter_upwards [hsmall ε' hε'pos, hgrow] with n hn h1
    have hsL : √(L n) ≤ √ε' * √((3:ℝ) ^ n) := by
      rw [← Real.sqrt_mul hε'pos.le]
      exact Real.sqrt_le_sqrt hn.2
    have hs3 : 0 ≤ √((3:ℝ) ^ n) := Real.sqrt_nonneg _
    have := hPcard n
    have h2 : √ε' * √((3:ℝ) ^ n) ≤ η / 4 * √((3:ℝ) ^ n) := mul_le_mul_of_nonneg_right hsε hs3
    have h3 : ε' * √((3:ℝ) ^ n) ≤ η / 6 * √((3:ℝ) ^ n) := mul_le_mul_of_nonneg_right hε6 hs3
    have := hn.1
    nlinarith
  -- eventually the block condition holds
  have hbig : ∀ᶠ n in atTop, 8 * q n ≤ 3 ^ n := by
    have h4 : ∀ᶠ n : ℕ in atTop, (4:ℝ) ≤ √((3:ℝ) ^ n) := by
      filter_upwards [eventually_ge_atTop 3] with n hn
      rw [show (4:ℝ) = √(4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      apply Real.sqrt_le_sqrt
      calc (4:ℝ) ^ 2 ≤ 3 ^ 3 := by norm_num
        _ ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) hn
    filter_upwards [hsmall (1 / 64) (by norm_num), h4] with n hn h4n
    have hsL : √(L n) ≤ √(1 / 64) * √((3:ℝ) ^ n) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt hn.2
    have h64 : √(1 / 64 : ℝ) = 1 / 8 := by
      rw [show (1 / 64 : ℝ) = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h64] at hsL
    have hsq : ((3:ℝ) ^ n) = √((3:ℝ) ^ n) * √((3:ℝ) ^ n) :=
      (Real.mul_self_sqrt (by positivity)).symm
    have : (8 * q n : ℝ) ≤ 3 ^ n := by
      have := hqle n
      nlinarith
    exact_mod_cast this
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hE.and hbig)
  set Q : Set ℕ := {x | ∃ n, x ∈ P n}
  refine ⟨B ∪ Q, ?_, ⟨3 ^ n₁, ?_⟩, ?_⟩
  · rintro (h | ⟨n, hn⟩)
    · exact h0 h
    · have := hP n 0 hn; simp at this
  · intro s hs
    set n := Nat.log 3 s
    have hs0 : s ≠ 0 := by have := Nat.one_le_pow n₁ 3 (by norm_num); omega
    have hn : n₁ ≤ n := Nat.le_log_of_pow_le (by norm_num) hs
    have hlo : 3 ^ n ≤ s := Nat.pow_log_le_self 3 hs0
    have hhi : s < 3 ^ (n + 1) := Nat.lt_pow_succ_log_self (by norm_num) s
    obtain ⟨hEn, hbn⟩ := hn₁ n hn
    by_cases hcov : ∃ a ∈ B, ∃ b ∈ B, a + b = s
    · obtain ⟨a, ha, b, hb, hab⟩ := hcov
      exact ⟨a, Or.inl ha, b, Or.inl hb, hab⟩
    · obtain ⟨p, hp, hp1⟩ := hEn s hlo hhi hcov
      have hhi' : s < 3 * 3 ^ n := by rw [← pow_succ']; exact hhi
      obtain ⟨a, ha, b, hb, hab⟩ := coverSet_covers (E := E n) (hq1 n) s hlo hhi' ⟨p, hp, hp1⟩
      have hPn : P n = coverSet (3 ^ n) (q n) (E n) := by simp only [hPdef, if_pos hbn]
      exact ⟨a, Or.inr ⟨n, hPn ▸ ha⟩, b, Or.inr ⟨n, hPn ▸ hb⟩, hab⟩
  · intro ε hε
    obtain ⟨C1, hC1⟩ := hup (ε / 2) (by positivity)
    obtain ⟨C2, hC2⟩ := union_count P hP hsize (ε / 2) (by positivity)
    refine ⟨C1 + C2, fun X => ?_⟩
    have h1 : ((B ∪ Q) ∩ Set.Icc 1 X).ncard ≤ (B ∩ Set.Icc 1 X).ncard + (Q ∩ Set.Icc 1 X).ncard := by
      rw [Set.union_inter_distrib_right]; exact Set.ncard_union_le _ _
    have h2 : (((B ∪ Q) ∩ Set.Icc 1 X).ncard : ℝ) ≤
        (B ∩ Set.Icc 1 X).ncard + (Q ∩ Set.Icc 1 X).ncard := by exact_mod_cast h1
    rw [ncard_eq_cnt B X] at h2
    have := hC1 X
    have := hC2 X
    have : (√(8 / π) + ε) * √(X : ℝ) = (√(8 / π) + ε / 2) * √(X : ℝ) + ε / 2 * √(X : ℝ) := by ring
    linarith

end Basis
