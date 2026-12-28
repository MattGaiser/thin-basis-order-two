import Basis.SparseInputs

/-! # (S-B) clusters of primes `≡ 2 (mod 3)` (proof.md §S), via Dirichlet's divergence
`ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div`.
If every window `[P, P + u⁵)`, `P ≥ u⁸`, held `< κu` such primes, then each block
`[u⁸, 256u⁸)` (`u = 2^k`) would contribute `≤ 4080κ/u³` to `∑ log p / p`, which would converge. -/

namespace Basis

open Finset

private noncomputable def gPC (n : ℕ) : ℝ := if n.Prime ∧ n % 3 = 2 then Real.log n / n else 0

private lemma gPC_nonneg (n : ℕ) : 0 ≤ gPC n := by
  unfold gPC; split_ifs
  · exact div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg n)
  · exact le_rfl

private lemma not_summable_gPC : ¬ Summable gPC := by
  have h := ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div (q := 3) (a := 2)
    (IsUnit.of_mul_eq_one (2 : ZMod 3) (by decide))
  convert h using 2
  funext n
  unfold gPC
  have hz : ((n : ℕ) : ZMod 3) = 2 ↔ n % 3 = 2 := by
    rw [show (2 : ZMod 3) = ((2 : ℕ) : ZMod 3) by rfl, ZMod.natCast_eq_natCast_iff']
  by_cases hp : n.Prime
  · by_cases h3 : n % 3 = 2
    · simp [hp, h3, hz, ArithmeticFunction.vonMangoldt.residueClass,
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [hp, h3, hz, ArithmeticFunction.vonMangoldt.residueClass]
  · simp [hp]

private lemma sum_Ico_blocks (f : ℕ → ℝ) (a L : ℕ) : ∀ M : ℕ,
    ∑ n ∈ Ico a (a + M * L), f n = ∑ j ∈ range M, ∑ n ∈ Ico (a + j * L) (a + j * L + L), f n
  | 0 => by simp
  | M + 1 => by
    rw [sum_range_succ, ← sum_Ico_blocks f a L M, show a + (M + 1) * L = a + M * L + L by ring,
      sum_Ico_consecutive _ (Nat.le_add_right _ _) (Nat.le_add_right _ _)]

private lemma block_bound (κ u : ℕ) (hu : 1 ≤ u)
    (hcard : ∀ P, u ^ 8 ≤ P →
      ((Ico P (P + u ^ 5)).filter (fun n => n.Prime ∧ n % 3 = 2)).card < κ * u)
    (hlog : ∀ n ∈ Ico (u ^ 8) (256 * u ^ 8), Real.log n ≤ 16 * (u : ℝ)) :
    ∑ n ∈ Ico (u ^ 8) (256 * u ^ 8), gPC n ≤ 4080 * κ / (u : ℝ) ^ 3 := by
  have hupos : (0 : ℝ) < u := by exact_mod_cast hu
  set c : ℝ := 16 * u / (u : ℝ) ^ 8 with hc
  have hc0 : 0 ≤ c := by positivity
  have h2 : 256 * u ^ 8 = u ^ 8 + (255 * u ^ 3) * u ^ 5 := by ring
  calc ∑ n ∈ Ico (u ^ 8) (256 * u ^ 8), gPC n
      ≤ ∑ n ∈ Ico (u ^ 8) (256 * u ^ 8), (if n.Prime ∧ n % 3 = 2 then c else 0) := by
        apply sum_le_sum
        intro n hn
        have hn' := mem_Ico.mp hn
        unfold gPC
        split_ifs
        · exact div_le_div₀ (by positivity) (hlog n hn) (by positivity) (by exact_mod_cast hn'.1)
        · exact le_rfl
    _ = ∑ j ∈ range (255 * u ^ 3), ∑ n ∈ Ico (u ^ 8 + j * u ^ 5) (u ^ 8 + j * u ^ 5 + u ^ 5),
          (if n.Prime ∧ n % 3 = 2 then c else 0) := by rw [h2, sum_Ico_blocks]
    _ ≤ ∑ j ∈ range (255 * u ^ 3), ((κ * u : ℕ) : ℝ) * c := by
        apply sum_le_sum
        intro j _
        rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ hc0
        exact_mod_cast (hcard _ (Nat.le_add_right _ _)).le
    _ = 4080 * κ / (u : ℝ) ^ 3 := by
        rw [sum_const, card_range, nsmul_eq_mul, hc]; push_cast
        field_simp; ring

private noncomputable def blk (k : ℕ) : ℝ := ∑ n ∈ Ico ((2 ^ k) ^ 8) (256 * (2 ^ k) ^ 8), gPC n

private lemma blk_nonneg (k : ℕ) : 0 ≤ blk k := sum_nonneg fun n _ => gPC_nonneg n

private lemma sum_range_eq_blk (K : ℕ) :
    ∑ n ∈ range ((2 ^ K) ^ 8), gPC n = gPC 0 + ∑ k ∈ range K, blk k := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ← add_assoc, ← ih, show (2 ^ (K + 1)) ^ 8 = 256 * (2 ^ K) ^ 8 by ring,
      blk, sum_range_add_sum_Ico _ (Nat.le_mul_of_pos_left _ (by norm_num))]

theorem primeCluster : PrimeClusterProp := by
  by_contra h
  obtain ⟨κ, u0, h⟩ : ∃ κ u0 : ℕ, ¬ ∃ u ≥ u0, ∃ P : ℕ, u ^ 8 ≤ P ∧ ∃ F : Finset ℕ,
      κ * u ≤ F.card ∧ ∀ p ∈ F, p.Prime ∧ p % 3 = 2 ∧ P ≤ p ∧ p * u ^ 3 ≤ P * (u ^ 3 + 2) := by
    simpa only [PrimeClusterProp, not_forall] using h
  have hcard : ∀ u ≥ u0, ∀ P, u ^ 8 ≤ P →
      ((Ico P (P + u ^ 5)).filter (fun n => n.Prime ∧ n % 3 = 2)).card < κ * u := by
    intro u hu P hP
    by_contra hc
    push Not at hc
    refine h ⟨u, hu, P, hP, _, hc, fun p hp => ?_⟩
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    obtain ⟨hp3, hp4⟩ := mem_Ico.mp hp1
    refine ⟨hp2.1, hp2.2, hp3, ?_⟩
    have h5 : p * u ^ 3 ≤ (P + u ^ 5) * u ^ 3 := Nat.mul_le_mul_right _ hp4.le
    have h6 : (P + u ^ 5) * u ^ 3 = P * u ^ 3 + u ^ 8 := by ring
    nlinarith
  have hB : ∀ k ≥ u0, blk k ≤ 4080 * κ * (1 / 8 : ℝ) ^ k := by
    intro k hk
    have hu : u0 ≤ 2 ^ k := hk.trans k.lt_two_pow_self.le
    refine (block_bound κ (2 ^ k) Nat.one_le_two_pow (hcard _ hu) ?_).trans (le_of_eq ?_)
    · intro n hn
      have hn' := mem_Ico.mp hn
      have hn1 : (0 : ℝ) < n := by
        have : 1 ≤ (2 ^ k) ^ 8 := Nat.one_le_pow _ _ Nat.one_le_two_pow
        exact_mod_cast (by omega : 0 < n)
      have hn2 : n ≤ 2 ^ (8 * k + 8) := by
        have : 256 * (2 ^ k) ^ 8 = 2 ^ (8 * k + 8) := by ring
        omega
      have hk2 : (k : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast k.lt_two_pow_self
      calc Real.log n ≤ Real.log ((2 : ℝ) ^ (8 * k + 8)) :=
            Real.log_le_log hn1 (by exact_mod_cast hn2)
        _ = (8 * k + 8) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
        _ ≤ (8 * k + 8) * 1 := by gcongr; linarith [Real.log_two_lt_d9]
        _ ≤ 16 * ((2 ^ k : ℕ) : ℝ) := by push_cast; linarith
    · push_cast
      rw [one_div_pow, ← pow_mul, mul_comm k 3, pow_mul]; norm_num; ring
  have hS : ∀ K, ∑ k ∈ range K, blk k ≤ ∑ k ∈ range u0, blk k + 4080 * κ * 2 := by
    intro K
    have hx : ∑ k ∈ Ico u0 (max K u0), (1 / 8 : ℝ) ^ k ≤ 2 := by
      refine (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans ?_
      have : (1 / 8 : ℝ) ^ u0 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [div_le_iff₀ (by norm_num)]; linarith
    calc ∑ k ∈ range K, blk k ≤ ∑ k ∈ range (max K u0), blk k :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (le_max_left _ _))
            (fun k _ _ => blk_nonneg k)
      _ = ∑ k ∈ range u0, blk k + ∑ k ∈ Ico u0 (max K u0), blk k :=
          (sum_range_add_sum_Ico _ (le_max_right _ _)).symm
      _ ≤ ∑ k ∈ range u0, blk k + ∑ k ∈ Ico u0 (max K u0), 4080 * κ * (1 / 8 : ℝ) ^ k := by
          gcongr with k hk; exact hB k (mem_Ico.mp hk).1
      _ ≤ ∑ k ∈ range u0, blk k + 4080 * κ * 2 := by
          rw [← mul_sum]; gcongr
  apply not_summable_gPC
  refine summable_of_sum_range_le gPC_nonneg (c := gPC 0 + (∑ k ∈ range u0, blk k + 4080 * κ * 2))
    fun n => ?_
  have hn : n ≤ (2 ^ n) ^ 8 := n.lt_two_pow_self.le.trans (Nat.le_self_pow (by norm_num) _)
  calc ∑ i ∈ range n, gPC i ≤ ∑ i ∈ range ((2 ^ n) ^ 8), gPC i :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hn) (fun i _ _ => gPC_nonneg i)
    _ = gPC 0 + ∑ k ∈ range n, blk k := sum_range_eq_blk n
    _ ≤ _ := by gcongr; exact hS n

end Basis
