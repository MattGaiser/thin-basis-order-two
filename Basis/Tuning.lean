import Mathlib

/-!
# Tuning lemma (GAP item G2)

For distinct primes `q1, q2`, every window `[(1 - ε) Z, Z]` with `Z` large contains at least
`C` distinct numbers of the form `q1 ^ a * q2 ^ b`.
Proof: Dirichlet approximation gives two such numbers `n < m` with `m / n` arbitrarily close
to `1`; a first-crossing argument along geometric chains gives one such number in any window of
fixed ratio `> 1`; multiplying it by `n ^ (C - c) * m ^ c` gives the `C` numbers.
-/

namespace Basis

/-- `x` is a product of powers of `p` and `q`. -/
def IsSm (p q x : ℕ) : Prop := ∃ a b : ℕ, x = p ^ a * q ^ b

lemma IsSm.mul {p q x y : ℕ} (hx : IsSm p q x) (hy : IsSm p q y) : IsSm p q (x * y) := by
  obtain ⟨a, b, rfl⟩ := hx; obtain ⟨c, d, rfl⟩ := hy
  exact ⟨a + c, b + d, by ring⟩

lemma IsSm.pow {p q x : ℕ} (hx : IsSm p q x) (k : ℕ) : IsSm p q (x ^ k) := by
  obtain ⟨a, b, rfl⟩ := hx
  exact ⟨a * k, b * k, by rw [mul_pow, pow_mul, pow_mul]⟩

lemma isSm_left (p q k : ℕ) : IsSm p q (p ^ k) := ⟨k, 0, by simp⟩
lemma isSm_right (p q k : ℕ) : IsSm p q (q ^ k) := ⟨0, k, by simp⟩

/-- First crossing of a level `A` by a sequence with step ratio at most `r`. -/
lemma cross (x : ℕ → ℝ) (A r : ℝ) (hA : 0 ≤ A) (hr : 1 ≤ r) (K : ℕ)
    (h0 : x 0 ≤ A) (hK : A ≤ x K) (hstep : ∀ i < K, x (i + 1) ≤ r * x i) :
    ∃ i ≤ K, A ≤ x i ∧ x i ≤ r * A := by
  classical
  have hex : ∃ i, A ≤ x i := ⟨K, hK⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hK, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h]; nlinarith
  · obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hlt : x j < A := not_le.mp (Nat.find_min hex (by omega))
    have := hstep j (by have := Nat.find_min' hex hK; omega)
    rw [hj]; nlinarith

/-- Two `{q1,q2}`-smooth numbers `n < m` with `m ≤ δ n`. -/
lemma close_pair (q1 q2 : ℕ) (h1 : q1.Prime) (h2 : q2.Prime) (hne : q1 ≠ q2)
    (δ : ℝ) (hδ : 1 < δ) :
    ∃ n m : ℕ, IsSm q1 q2 n ∧ IsSm q1 q2 m ∧ 0 < n ∧ n < m ∧ (m : ℝ) ≤ δ * n := by
  have l1 : 0 < Real.log q1 := Real.log_pos (by exact_mod_cast h1.one_lt)
  have l2 : 0 < Real.log q2 := Real.log_pos (by exact_mod_cast h2.one_lt)
  have lδ : 0 < Real.log δ := Real.log_pos hδ
  obtain ⟨η, hη⟩ : ∃ η, η = min (Real.log δ) (Real.log q1) := ⟨_, rfl⟩
  have hη0 : 0 < η := hη ▸ lt_min lδ l1
  have hηδ : η ≤ Real.log δ := hη ▸ min_le_left _ _
  have hη1 : η ≤ Real.log q1 := hη ▸ min_le_right _ _
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log q2 / η)
  have hNpos : 0 < N := by
    have : (0:ℝ) < N := lt_trans (div_pos l2 hη0) hN
    exact_mod_cast this
  obtain ⟨j, k, hk, -, hjk⟩ :=
    Real.exists_int_int_abs_mul_sub_le (Real.log q1 / Real.log q2) hNpos
  have hd : |(k:ℝ) * Real.log q1 - j * Real.log q2| < η := by
    have e : (k:ℝ) * Real.log q1 - j * Real.log q2 =
        Real.log q2 * ((k:ℝ) * (Real.log q1 / Real.log q2) - j) := by
      field_simp
    rw [e, abs_mul, abs_of_pos l2]
    calc Real.log q2 * |(k:ℝ) * (Real.log q1 / Real.log q2) - j|
        ≤ Real.log q2 * (1 / (N + 1)) := mul_le_mul_of_nonneg_left hjk l2.le
      _ < η := by
        rw [div_lt_iff₀ hη0] at hN
        rw [mul_one_div, div_lt_iff₀ (by positivity)]
        nlinarith
  obtain ⟨k', rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
  have hk' : 0 < k' := by exact_mod_cast hk
  have hj : 0 < j := by
    by_contra hcon
    push Not at hcon
    have : (j:ℝ) ≤ 0 := by exact_mod_cast hcon
    have hk1 : (1:ℝ) ≤ (k':ℝ) := by exact_mod_cast hk'
    have : Real.log q1 ≤ (k':ℝ) * Real.log q1 - j * Real.log q2 := by push_cast; nlinarith
    have := (abs_lt.mp hd).2
    push_cast at this
    linarith
  obtain ⟨j', rfl⟩ := Int.eq_ofNat_of_zero_le hj.le
  push_cast at hd
  have L1 : Real.log ((q1 ^ k' : ℕ) : ℝ) = k' * Real.log q1 := by push_cast; rw [Real.log_pow]
  have L2 : Real.log ((q2 ^ j' : ℕ) : ℝ) = j' * Real.log q2 := by push_cast; rw [Real.log_pow]
  have hne' : q1 ^ k' ≠ q2 ^ j' := by
    intro h
    have hdvd : q1 ∣ q2 ^ j' := h ▸ dvd_pow_self q1 hk'.ne'
    exact hne ((Nat.prime_dvd_prime_iff_eq h1 h2).mp (h1.dvd_of_dvd_pow hdvd))
  have P1 : 0 < q1 ^ k' := pow_pos h1.pos _
  have P2 : 0 < q2 ^ j' := pow_pos h2.pos _
  have key : ∀ a b : ℕ, 0 < a → 0 < b → Real.log b - Real.log a < Real.log δ →
      (b:ℝ) ≤ δ * a := by
    intro a b ha hb hl
    have ha' : (0:ℝ) < a := by exact_mod_cast ha
    have hb' : (0:ℝ) < b := by exact_mod_cast hb
    have : Real.log b < Real.log (δ * a) := by
      rw [Real.log_mul (by positivity) ha'.ne']; linarith
    exact ((Real.log_lt_log_iff hb' (by positivity)).mp this).le
  rcases lt_or_gt_of_ne hne' with h | h
  · refine ⟨_, _, isSm_left _ _ k', isSm_right _ _ j', P1, h, key _ _ P1 P2 ?_⟩
    rw [L1, L2]; linarith [(abs_lt.mp hd).1]
  · refine ⟨_, _, isSm_right _ _ j', isSm_left _ _ k', P2, h, key _ _ P2 P1 ?_⟩
    rw [L1, L2]; linarith [(abs_lt.mp hd).2]

/-- A `{q1,q2}`-smooth number in every window `[A, δ A]` with `A` large. -/
lemma window (q1 q2 : ℕ) (h1 : q1.Prime) (h2 : q2.Prime) (hne : q1 ≠ q2)
    (δ : ℝ) (hδ : 1 < δ) :
    ∃ A0 : ℝ, ∀ A : ℝ, A0 ≤ A → ∃ s : ℕ, IsSm q1 q2 s ∧ A ≤ s ∧ (s : ℝ) ≤ δ * A := by
  obtain ⟨n, m, hnS, hmS, hn, hnm, hmδ⟩ := close_pair q1 q2 h1 h2 hne δ hδ
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hnm' : (n:ℝ) < m := by exact_mod_cast hnm
  obtain ⟨r, hr⟩ : ∃ r, r = (m:ℝ) / n := ⟨_, rfl⟩
  have hm : (m:ℝ) = r * n := by rw [hr]; field_simp
  have hr1 : 1 < r := by rw [hr, lt_div_iff₀ hn']; linarith
  have hrδ : r ≤ δ := by rw [hr, div_le_iff₀ hn']; exact hmδ
  have hq : (1:ℝ) < q1 := by exact_mod_cast h1.one_lt
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (q1:ℝ) hr1
  refine ⟨q1 * n ^ K, fun A hA => ?_⟩
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  obtain ⟨T, hT⟩ := pow_unbounded_of_one_lt (A / q1 / n ^ K) hq
  have hqA : (q1:ℝ) * (A / q1) = A := by field_simp
  obtain ⟨t, -, ht1, ht2⟩ := cross (fun t => (q1:ℝ) ^ t * n ^ K) (A / q1) q1 (by positivity)
    hq.le T (by
      show (q1:ℝ) ^ 0 * n ^ K ≤ A / q1
      rw [pow_zero, one_mul, le_div_iff₀ (by positivity)]; linarith)
    (by
      show A / q1 ≤ (q1:ℝ) ^ T * n ^ K
      rw [div_div, div_lt_iff₀ (by positivity)] at hT
      rw [div_le_iff₀ (by positivity)]
      linarith [show (q1:ℝ) ^ T * (q1 * n ^ K) = q1 ^ T * n ^ K * q1 by ring])
    (fun i _ => le_of_eq (by ring))
  simp only [hqA] at ht2
  obtain ⟨i, -, hi1, hi2⟩ := cross (fun i => ((q1 ^ t * n ^ (K - i) * m ^ i : ℕ) : ℝ)) A r
    hA0.le hr1.le K
    (by simpa using ht2)
    (by
      show A ≤ ((q1 ^ t * n ^ (K - K) * m ^ K : ℕ) : ℝ)
      push_cast
      rw [Nat.sub_self, pow_zero, mul_one, hm, mul_pow]
      have : A ≤ (q1:ℝ) * ((q1:ℝ) ^ t * n ^ K) := by
        have := mul_le_mul_of_nonneg_left ht1 (show (0:ℝ) ≤ q1 by positivity)
        rwa [hqA] at this
      have h3 : (q1:ℝ) * ((q1:ℝ) ^ t * n ^ K) ≤ r ^ K * ((q1:ℝ) ^ t * n ^ K) :=
        mul_le_mul_of_nonneg_right hK.le (by positivity)
      nlinarith)
    (fun i hi => by
      obtain ⟨e, he⟩ : ∃ e, K - i = e + 1 := ⟨K - i - 1, by omega⟩
      have he' : K - (i + 1) = e := by omega
      apply le_of_eq
      simp only [he, he']
      push_cast
      rw [hm]; ring)
  exact ⟨_, ((isSm_left _ _ t).mul (hnS.pow _)).mul (hmS.pow _), hi1,
    hi2.trans (mul_le_mul_of_nonneg_right hrδ hA0.le)⟩

/-- **Tuning lemma.** For distinct primes `q1, q2`, `0 < ε < 1` and any `C`, every window
`[(1 - ε) Z, Z]` with `Z` large contains `C` distinct numbers `q1 ^ a * q2 ^ b`. -/
theorem tuning (q1 q2 : ℕ) (h1 : q1.Prime) (h2 : q2.Prime) (hne : q1 ≠ q2)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (C : ℕ) :
    ∃ Z0 : ℝ, ∀ Z : ℝ, Z0 ≤ Z → ∃ u : Fin C → ℕ, StrictMono u ∧
      ∀ c, (∃ a b : ℕ, u c = q1 ^ a * q2 ^ b) ∧ (1 - ε) * Z ≤ u c ∧ (u c : ℝ) ≤ Z := by
  have hε' : 0 < 1 - ε := by linarith
  obtain ⟨D, hDdef⟩ : ∃ D, D = 1 / (1 - ε) := ⟨_, rfl⟩
  have hD : 1 < D := by rw [hDdef, lt_div_iff₀ hε']; linarith
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = D ^ ((1:ℝ) / (C + 1)) := ⟨_, rfl⟩
  have hδ1 : 1 < δ := hδdef ▸ Real.one_lt_rpow hD (by positivity)
  have hδC : δ ^ (C + 1) = D := by
    rw [hδdef, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    push_cast
    rw [div_mul_cancel₀ _ (by positivity), Real.rpow_one]
  obtain ⟨n, m, hnS, hmS, hn, hnm, hmδ⟩ := close_pair q1 q2 h1 h2 hne δ hδ1
  obtain ⟨A0, hA0⟩ := window q1 q2 h1 h2 hne δ hδ1
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm0 : 0 < m := lt_trans hn hnm
  refine ⟨max 1 (A0 * n ^ C / (1 - ε)), fun Z hZ => ?_⟩
  have hZ1 : 1 ≤ Z := le_trans (le_max_left _ _) hZ
  have hZ2 : A0 * n ^ C / (1 - ε) ≤ Z := le_trans (le_max_right _ _) hZ
  obtain ⟨A, hAdef⟩ : ∃ A, A = (1 - ε) * Z / n ^ C := ⟨_, rfl⟩
  have hAn : A * n ^ C = (1 - ε) * Z := by rw [hAdef]; field_simp
  have hApos : 0 < A := by rw [hAdef]; have : 0 < Z := by linarith
                           positivity
  obtain ⟨s, hsS, hs1, hs2⟩ := hA0 A (by
    rw [hAdef, le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ hε'] at hZ2; linarith)
  have hs0 : 0 < s := by
    have : (0:ℝ) < s := lt_of_lt_of_le hApos hs1
    exact_mod_cast this
  refine ⟨fun c => s * n ^ (C - c) * m ^ (c : ℕ), ?_, fun c => ⟨?_, ?_, ?_⟩⟩
  · intro c c' hcc'
    have hlt : (c:ℕ) < c' := hcc'
    have hc' := c'.isLt
    show s * n ^ (C - c) * m ^ (c:ℕ) < s * n ^ (C - c') * m ^ (c':ℕ)
    obtain ⟨a, d, hd, e1, e2, e3⟩ : ∃ a d, 0 < d ∧ C - (c:ℕ) = a + d ∧ C - (c':ℕ) = a ∧
        (c':ℕ) = c + d := ⟨C - c', c' - c, by omega, by omega, rfl, by omega⟩
    rw [e1, e2, e3, pow_add, pow_add]
    have hX : 0 < s * n ^ a * m ^ (c:ℕ) := Nat.mul_pos (Nat.mul_pos hs0 (pow_pos hn _))
      (pow_pos hm0 _)
    have := Nat.pow_lt_pow_left hnm hd.ne'
    calc s * (n ^ a * n ^ d) * m ^ (c:ℕ) = (s * n ^ a * m ^ (c:ℕ)) * n ^ d := by ring
      _ < (s * n ^ a * m ^ (c:ℕ)) * m ^ d := (Nat.mul_lt_mul_left hX).2 this
      _ = s * n ^ a * (m ^ (c:ℕ) * m ^ d) := by ring
  · exact (hsS.mul (hnS.pow _)).mul (hmS.pow _)
  · have hc := c.isLt
    have hN : n ^ C ≤ n ^ (C - c) * m ^ (c:ℕ) := by
      calc n ^ C = n ^ (C - c) * n ^ (c:ℕ) := by rw [← pow_add]; congr 1; omega
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnm.le _)
    have hN' : ((n ^ C : ℕ) : ℝ) ≤ ((n ^ (C - c) * m ^ (c:ℕ) : ℕ) : ℝ) := by exact_mod_cast hN
    push_cast at hN' ⊢
    calc (1 - ε) * Z = A * n ^ C := hAn.symm
      _ ≤ s * n ^ C := mul_le_mul_of_nonneg_right hs1 (by positivity)
      _ ≤ s * ((n:ℝ) ^ (C - c) * m ^ (c:ℕ)) := mul_le_mul_of_nonneg_left hN' (by positivity)
      _ = _ := by ring
  · have hc := c.isLt
    have hM : n ^ (C - c) * m ^ (c:ℕ) ≤ m ^ C := by
      calc n ^ (C - c) * m ^ (c:ℕ) ≤ m ^ (C - c) * m ^ (c:ℕ) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hnm.le _)
        _ = m ^ C := by rw [← pow_add]; congr 1; omega
    have hM' : ((n ^ (C - c) * m ^ (c:ℕ) : ℕ) : ℝ) ≤ ((m ^ C : ℕ) : ℝ) := by exact_mod_cast hM
    have hmC : (m:ℝ) ^ C ≤ δ ^ C * n ^ C := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hmδ C
    push_cast at hM' ⊢
    have hδ0 : 0 ≤ δ * A := by positivity
    calc (s:ℝ) * n ^ (C - c) * m ^ (c:ℕ) = s * ((n:ℝ) ^ (C - c) * m ^ (c:ℕ)) := by ring
      _ ≤ s * m ^ C := mul_le_mul_of_nonneg_left hM' (by positivity)
      _ ≤ δ * A * m ^ C := mul_le_mul_of_nonneg_right hs2 (by positivity)
      _ ≤ δ * A * (δ ^ C * n ^ C) := mul_le_mul_of_nonneg_left hmC hδ0
      _ = A * n ^ C * δ ^ (C + 1) := by ring
      _ = Z := by rw [hAn, hδC, hDdef]; field_simp

end Basis
