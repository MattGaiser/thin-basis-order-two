import Mathlib

/-! # Numerical choices for the replacement lemma (b1). -/

namespace Basis
namespace RL

lemma conv_const_ok {Mc κ L t ε : ℝ} (R : ℕ) (hM : 0 < Mc) (hκ : 0 < κ) (hε : 0 ≤ ε)
    (hL : 64 * Mc / κ < L) (ht1 : 64 * Mc / κ < t) (ht2 : (512 * Mc * (3 ^ R + 1) / κ) ^ 2 < t)
    (hεb : ε ≤ κ / (64 * Mc)) :
    Mc * (4 * (2 / L + (2 / t + 2 * ε + 16 * (3 ^ R + 1) / √t))) ≤ κ := by
  have hL0 : 0 < L := lt_trans (by positivity) hL
  have ht0 : 0 < t := lt_trans (by positivity) ht1
  have h1 : Mc * (2 / L) ≤ κ / 32 := by
    rw [div_lt_iff₀ hκ] at hL
    rw [mul_div_assoc', div_le_div_iff₀ hL0 (by norm_num)]; nlinarith
  have h2 : Mc * (2 / t) ≤ κ / 32 := by
    rw [div_lt_iff₀ hκ] at ht1
    rw [mul_div_assoc', div_le_div_iff₀ ht0 (by norm_num)]; nlinarith
  have h3 : Mc * (2 * ε) ≤ κ / 32 := by
    rw [le_div_iff₀ (by positivity)] at hεb; nlinarith
  have h4 : Mc * (16 * (3 ^ R + 1) / √t) ≤ κ / 32 := by
    have hs : 512 * Mc * (3 ^ R + 1) / κ < √t := by
      rw [← Real.sqrt_sq (by positivity : (0:ℝ) ≤ 512 * Mc * (3 ^ R + 1) / κ)]
      exact Real.sqrt_lt_sqrt (by positivity) ht2
    have hst : 0 < √t := lt_trans (by positivity) hs
    rw [div_lt_iff₀ hκ] at hs
    rw [mul_div_assoc', div_le_div_iff₀ hst (by norm_num)]; nlinarith
  nlinarith

lemma small_div {M κ Y : ℝ} (hM : 0 < M) (hκ : 0 < κ) (hY : 128 * M / κ < Y) :
    4 * M * (4 / Y) ≤ κ / 8 := by
  have hY0 : 0 < Y := lt_trans (by positivity) hY
  rw [div_lt_iff₀ hκ] at hY
  rw [mul_div_assoc', div_le_div_iff₀ hY0 (by norm_num)]; nlinarith

lemma NE_const_ok {B0 K L t n κ ε B Q H0 a b : ℝ} (R : ℕ) (hB0 : 0 < B0) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hn : 0 < n) (hκ : 0 < κ) (hε : 0 ≤ ε) (ha : 0 ≤ a) (hb : 0 ≤ b) (hH : 0 ≤ H0)
    (ht : 16 * K * B0 ^ 2 / κ < t)
    (hBb : 128 * (K ^ 2 * B0 ^ 2) / κ < B) (hQb : 128 * (K ^ 2 * B0 ^ 2) / κ < Q)
    (hεb : ε ≤ κ / (64 * (K ^ 2 * B0 ^ 2) * (1 + (2 * H0 + 2) +
      ((2 * R + 1) * (K * (2 * L) * t)) ^ 2 * (2 * H0 + 1)))) :
    (B0 * a / (n * t * L)) * (B0 * b / (n * t * L)) *
      ((K * (2 * L) * t) * n ^ 2 +
       (K * (2 * L) * t) * ((K * (2 * L) * t) * ((2 * H0 + 2) * ε * n ^ 2)) +
       ((K * (2 * L) * t * n) * (K * (2 * L) * t * n)) *
         (4 / B + 4 / Q + ((2 * R + 1) * (K * (2 * L) * t)) *
           (((2 * R + 1) * (K * (2 * L) * t)) * ((2 * H0 + 1) * ε)))) ≤ κ * (a * b) := by
  have hM : 0 < K ^ 2 * B0 ^ 2 := by positivity
  have ht0 : 0 < t := lt_trans (by positivity) ht
  have hB0' : 0 < B := lt_trans (by positivity) hBb
  have hQ0' : 0 < Q := lt_trans (by positivity) hQb
  set G := K * (2 * L) * t
  set W := ((2 * R + 1) * G) ^ 2 * (2 * H0 + 1)
  have hW : 0 ≤ W := by positivity
  set X := B0 ^ 2 * (2 * K / (t * L)) + 4 * (K ^ 2 * B0 ^ 2) * ((2 * H0 + 2) * ε) +
    4 * (K ^ 2 * B0 ^ 2) * (4 / B) + 4 * (K ^ 2 * B0 ^ 2) * (4 / Q) + 4 * (K ^ 2 * B0 ^ 2) * (W * ε)
  have hE : (B0 * a / (n * t * L)) * (B0 * b / (n * t * L)) *
      (G * n ^ 2 + G * (G * ((2 * H0 + 2) * ε * n ^ 2)) +
       ((G * n) * (G * n)) * (4 / B + 4 / Q + ((2 * R + 1) * G) * (((2 * R + 1) * G) *
         ((2 * H0 + 1) * ε)))) = (a * b) * X := by
    simp only [X, W, G]; field_simp; ring
  rw [hE]
  rw [mul_comm κ]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg ha hb)
  have hD : 0 < 64 * (K ^ 2 * B0 ^ 2) * (1 + (2 * H0 + 2) + W) := by positivity
  have e1 : B0 ^ 2 * (2 * K / (t * L)) ≤ κ / 8 := by
    rw [div_lt_iff₀ hκ] at ht
    have : B0 ^ 2 * (2 * K / (t * L)) ≤ B0 ^ 2 * (2 * K / t) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_left (by positivity) ht0
      nlinarith
    refine this.trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ ht0 (by norm_num)]; nlinarith
  have hεb' : ε * (64 * (K ^ 2 * B0 ^ 2) * (1 + (2 * H0 + 2) + W)) ≤ κ := by
    rwa [le_div_iff₀ hD] at hεb
  have hεM : 0 ≤ ε * (64 * (K ^ 2 * B0 ^ 2)) := by positivity
  have e2 : 4 * (K ^ 2 * B0 ^ 2) * ((2 * H0 + 2) * ε) ≤ κ / 16 := by
    have h1 : ε * (64 * (K ^ 2 * B0 ^ 2)) * (2 * H0 + 2) ≤
        ε * (64 * (K ^ 2 * B0 ^ 2)) * (1 + (2 * H0 + 2) + W) :=
      mul_le_mul_of_nonneg_left (by linarith) hεM
    have e : 4 * (K ^ 2 * B0 ^ 2) * ((2 * H0 + 2) * ε) =
      (ε * (64 * (K ^ 2 * B0 ^ 2)) * (2 * H0 + 2)) / 16 := by ring
    have e' : ε * (64 * (K ^ 2 * B0 ^ 2)) * (1 + (2 * H0 + 2) + W) =
      ε * (64 * (K ^ 2 * B0 ^ 2) * (1 + (2 * H0 + 2) + W)) := by ring
    rw [e]; linarith
  have e5 : 4 * (K ^ 2 * B0 ^ 2) * (W * ε) ≤ κ / 16 := by
    have h1 : ε * (64 * (K ^ 2 * B0 ^ 2)) * W ≤
        ε * (64 * (K ^ 2 * B0 ^ 2)) * (1 + (2 * H0 + 2) + W) :=
      mul_le_mul_of_nonneg_left (by linarith) hεM
    have e : 4 * (K ^ 2 * B0 ^ 2) * (W * ε) = (ε * (64 * (K ^ 2 * B0 ^ 2)) * W) / 16 := by ring
    have e' : ε * (64 * (K ^ 2 * B0 ^ 2)) * (1 + (2 * H0 + 2) + W) =
      ε * (64 * (K ^ 2 * B0 ^ 2) * (1 + (2 * H0 + 2) + W)) := by ring
    rw [e]; linarith
  have e3 := small_div hM hκ hBb
  have e4 := small_div hM hκ hQb
  simp only [X]; linarith

end RL
end Basis
