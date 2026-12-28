import Mathlib

namespace Basis
namespace Kron
open Complex Finset

noncomputable def e (x : ℝ) : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma e_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) : e (∑ i ∈ s, f i) = ∏ i ∈ s, e (f i) := by
  unfold e; rw [← Complex.exp_sum]; congr 1; push_cast; rw [Finset.mul_sum, Finset.mul_sum]

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_nat_mul (n : ℕ) (x : ℝ) : e (n * x) = e x ^ n := by
  unfold e; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma e_eq_one_iff (x : ℝ) : e x = 1 ↔ ∃ n : ℤ, x = n := by
  unfold e; rw [Complex.exp_eq_one_iff]; constructor
  · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
    have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have : ((x:ℂ)) = n := by
      push_cast at hn; apply mul_left_cancel₀ hpi; linear_combination hn
    exact_mod_cast this
  · rintro ⟨n, rfl⟩; exact ⟨n, by push_cast; ring⟩

lemma e_int (n : ℤ) : e n = 1 := (e_eq_one_iff _).2 ⟨n, rfl⟩

lemma conj_e (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) := by
  unfold e; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_I_mul_ofReal _

lemma norm_e_sub_one (x : ℝ) : ‖e x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  unfold e; rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul]
  congr 3 <;> [norm_num; ring]

lemma char_sum (N : ℕ) (hN : 0 < N) (K : ℤ) :
    ∑ t ∈ range N, e (t * K / N) = if (N:ℤ) ∣ K then (N:ℂ) else 0 := by
  have hN' : (N:ℝ) ≠ 0 := by positivity
  have hpow : ∀ t : ℕ, e (t * K / N) = e (K / N) ^ t := by
    intro t; rw [← e_nat_mul]; congr 1; ring
  simp_rw [hpow]
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    have : e (K / N) = 1 := by
      rw [hk]; push_cast; rw [mul_div_cancel_left₀ _ hN', e_int]
    simp [this]
  · have h1 : e (K / N) ≠ 1 := by
      rw [Ne, e_eq_one_iff]; rintro ⟨n, hn⟩
      apply h; refine ⟨n, ?_⟩
      have : (K:ℝ) = N * n := by field_simp at hn; linarith
      exact_mod_cast this
    rw [geom_sum_eq h1, ← e_nat_mul]
    have : (N:ℝ) * (K / N) = (K:ℤ) := by field_simp
    rw [this, e_int]; simp

lemma avg (d N : ℕ) (hN : 0 < N) (a : Fin d → ℤ) (θ : Fin d → ℝ) (Y : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℝ)
    (hY : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → ¬ (N:ℤ) ∣ ∑ r, (y r - y' r) * a r) :
    ∑ t ∈ range N, ‖∑ y ∈ Y, (c y : ℂ) * e (∑ r, (y r : ℝ) * (θ r + t * a r / N))‖ ^ 2
      = N * ∑ y ∈ Y, c y ^ 2 := by
  have hN' : (N:ℝ) ≠ 0 := by positivity
  set A : ℕ → (Fin d → ℤ) → ℝ := fun t y => ∑ r, (y r : ℝ) * (θ r + t * a r / N) with hA
  have key : ∀ y ∈ Y, ∀ y' ∈ Y, ∑ t ∈ range N, ((c y:ℂ) * e (A t y)) * ((c y':ℂ) * e (-(A t y')))
      = if y = y' then ((c y ^ 2 * N : ℝ) : ℂ) else 0 := by
    intro y hy y' hy'
    set K : ℤ := ∑ r, (y r - y' r) * a r with hK
    set B : ℝ := ∑ r, ((y r : ℝ) - y' r) * θ r with hB
    have h1 : ∀ t : ℕ, ((c y:ℂ) * e (A t y)) * ((c y':ℂ) * e (-(A t y')))
        = ((c y * c y' : ℝ) : ℂ) * e B * e (t * K / N) := by
      intro t
      have hx : A t y + -A t y' = B + t * K / N := by
        simp only [hA, hK, hB, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        push_cast
        rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        field_simp; ring
      rw [show ((c y:ℂ) * e (A t y)) * ((c y':ℂ) * e (-(A t y')))
        = ((c y * c y' : ℝ) : ℂ) * e (A t y + -A t y') by rw [e_add]; push_cast; ring, hx, e_add]
      ring
    rw [Finset.sum_congr rfl fun t _ => h1 t, ← Finset.mul_sum, char_sum N hN]
    split_ifs with h2 h3 h3
    · subst h3; simp only [hB, sub_self, zero_mul, Finset.sum_const_zero, e_zero]; push_cast; ring
    · exact absurd h2 (hY y hy y' hy' h3)
    · subst h3; simp [hK] at h2
    · simp
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, map_mul, Complex.conj_ofReal, conj_e, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun y hy => (Finset.sum_comm.trans
    (Finset.sum_congr rfl fun y' hy' => key y hy y' hy'))]
  simp_rw [Finset.sum_ite_eq]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  simp [hy]; ring


noncomputable def D (m : ℕ) (φ : ℝ) : ℂ := ∑ j ∈ range (m+1), e (j * φ)

lemma norm_D_le (m : ℕ) (φ : ℝ) : ‖D m φ‖ ≤ m + 1 := by
  unfold D
  refine (norm_sum_le _ _).trans ?_
  simp [norm_e]

lemma sin_bound (x : ℝ) (hx : |x| ≤ 1/2) : 2 * |x| ≤ |Real.sin (Real.pi * x)| := by
  have key : ∀ y : ℝ, 0 ≤ y → y ≤ 1/2 → 2 * y ≤ Real.sin (Real.pi * y) := by
    intro y h0 h1
    have hpi := Real.pi_pos
    have := Real.mul_le_sin (x := Real.pi * y) (by positivity) (by nlinarith)
    calc 2 * y = 2 / Real.pi * (Real.pi * y) := by field_simp
      _ ≤ _ := this
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h] at hx ⊢
    exact (key x h hx).trans (le_abs_self _)
  · rw [abs_of_neg h] at hx ⊢
    have := key (-x) (by linarith) hx
    rw [show Real.pi * -x = -(Real.pi * x) by ring, Real.sin_neg] at this
    linarith [neg_le_abs (Real.sin (Real.pi * x))]

lemma norm_D_bad (m : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (φ : ℝ) (h : ∀ z : ℤ, ρ < |φ - z|) :
    ‖D m φ‖ ≤ 1 / (2 * ρ) := by
  set x := φ - round φ with hxdef
  have hx : |x| ≤ 1/2 := abs_sub_round φ
  have hρx : ρ < |x| := h _
  have hex : e φ = e x := by
    rw [show φ = x + ((round φ : ℤ) : ℝ) by simp [x], e_add, e_int, mul_one]
  have h1 : 4 * ρ ≤ ‖e φ - 1‖ := by
    rw [hex, norm_e_sub_one]; nlinarith [sin_bound x hx]
  have h2 : ‖D m φ‖ * ‖e φ - 1‖ ≤ 2 := by
    have : (e φ - 1) * D m φ = e φ ^ (m+1) - 1 := by
      unfold D; simp_rw [e_nat_mul]; exact mul_geom_sum _ _
    rw [mul_comm, ← norm_mul, this]
    calc ‖e φ ^ (m+1) - 1‖ ≤ ‖e φ ^ (m+1)‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_e]; norm_num
  rw [le_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg (D m φ)]

def P (d m : ℕ) : Finset (Fin d → ℕ) := Fintype.piFinset fun _ => range (m+1)
def I (d m : ℕ) : Finset (Fin d → Fin d → ℕ) := Fintype.piFinset fun _ => P d m
def f (d : ℕ) (J : Fin d → Fin d → ℕ) : Fin d → ℤ := fun r => ∑ k, (J r k : ℤ)

lemma kernel (d m : ℕ) (φ : Fin d → ℝ) :
    ∏ r, D m (φ r) ^ d = ∑ J ∈ I d m, e (∑ r, (f d J r : ℝ) * φ r) := by
  unfold D I P
  simp_rw [Finset.sum_pow']
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [f]; push_cast
  simp_rw [Finset.sum_mul, e_sum]

lemma kernel' (d m : ℕ) (φ : Fin d → ℝ) :
    ∏ r, D m (φ r) ^ d = ∑ y ∈ (I d m).image (f d),
      ((#{J ∈ I d m | f d J = y} : ℝ) : ℂ) * e (∑ r, (y r : ℝ) * φ r) := by
  rw [kernel, Finset.sum_comp (f := fun y => e (∑ r, (y r : ℝ) * φ r)) (g := f d)]
  simp [nsmul_eq_mul]

lemma image_sub (d m : ℕ) :
    (I d m).image (f d) ⊆ Fintype.piFinset fun _ => Icc (0:ℤ) (d*m) := by
  intro y hy
  simp only [Finset.mem_image] at hy
  obtain ⟨J, hJ, rfl⟩ := hy
  simp only [I, P, Fintype.mem_piFinset, Finset.mem_range] at hJ
  simp only [Fintype.mem_piFinset, Finset.mem_Icc, f]
  intro r
  constructor
  · positivity
  · calc ∑ k, (J r k : ℤ) ≤ ∑ k : Fin d, (m:ℤ) :=
          Finset.sum_le_sum fun k _ => by have := hJ r k; omega
      _ = d * m := by simp

lemma card_box (d m : ℕ) : #(Fintype.piFinset fun _ : Fin d => Icc (0:ℤ) (d*m)) = (d*m+1)^d := by
  rw [Fintype.card_piFinset, prod_const, Int.card_Icc, card_univ, Fintype.card_fin]
  congr 1

lemma card_I (d m : ℕ) : #(I d m) = ((m+1)^d)^d := by
  simp [I, P, Fintype.card_piFinset]

end Kron

open Finset Kron in
theorem finite_kronecker (d : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ T : ℕ, ∀ (N : ℕ), 0 < N → ∀ (a : Fin d → ℤ),
      (∀ h : Fin d → ℤ, h ≠ 0 → (∀ r, |h r| ≤ (T:ℤ)) → ¬ ((N:ℤ) ∣ ∑ r, h r * a r)) →
      ∀ θ : Fin d → ℝ, ∃ t : ℕ, t < N ∧ ∀ r, ∃ z : ℤ, |θ r + (t:ℝ) * a r / N - z| ≤ ρ := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; exact ⟨0, fun N hN _ _ _ => ⟨0, hN, fun r => r.elim0⟩⟩
  set B : ℝ := 1 / (2 * ρ) with hB
  have hB0 : 0 < B := by positivity
  set m : ℕ := ⌈((d:ℝ)+1) * B^2⌉₊ + 1 with hm
  have hmB : ((d:ℝ)+1) * B^2 + 1 ≤ m := by
    rw [hm]; push_cast; linarith [Nat.le_ceil (((d:ℝ)+1) * B^2)]
  have hineq : B^2 * ((d:ℝ)*m+1) < ((m:ℝ)+1)^2 := by
    have hd0 : (0:ℝ) ≤ d := by positivity
    have hm1 : (1:ℝ) ≤ m := by nlinarith [sq_nonneg B]
    nlinarith [mul_le_mul_of_nonneg_left hmB (by positivity : (0:ℝ) ≤ m),
      mul_nonneg (sub_nonneg.2 hm1) (sq_nonneg B), mul_nonneg hd0 (sq_nonneg B)]
  refine ⟨d * m, fun N hN a ha θ => ?_⟩
  set Y := (I d m).image (f d) with hYdef
  set c : (Fin d → ℤ) → ℝ := fun y => (#{J ∈ I d m | f d J = y} : ℝ) with hc
  set S : ℕ → ℂ := fun t => ∑ y ∈ Y, (c y : ℂ) * e (∑ r, (y r : ℝ) * (θ r + t * a r / N))
    with hS
  have hY : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → ¬ (N:ℤ) ∣ ∑ r, (y r - y' r) * a r := by
    intro y hy y' hy' hne
    apply ha (y - y') (sub_ne_zero.2 hne)
    intro r
    have h1 := Fintype.mem_piFinset.1 (image_sub d m hy) r
    have h2 := Fintype.mem_piFinset.1 (image_sub d m hy') r
    simp only [Finset.mem_Icc] at h1 h2
    simp only [Pi.sub_apply]; push_cast; rw [abs_le]; constructor <;> linarith
  have havg := avg d N hN a θ Y c hY
  set C := ∑ y ∈ Y, c y ^ 2 with hCdef
  have hsumc : ∑ y ∈ Y, c y = (((m:ℝ)+1)^d)^d := by
    simp only [c]; rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_image, card_I]; push_cast; ring
  have hcardY : (#Y : ℝ) ≤ ((d:ℝ)*m+1)^d := by
    have := Finset.card_le_card (image_sub d m); rw [card_box] at this; exact_mod_cast this
  have hCS : ((((m:ℝ)+1)^d)^d)^2 ≤ ((d:ℝ)*m+1)^d * C := by
    rw [← hsumc]; refine (sq_sum_le_card_mul_sum_sq).trans ?_
    exact mul_le_mul_of_nonneg_right hcardY (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨t, ht, hCt⟩ : ∃ t ∈ range N, C ≤ ‖S t‖^2 := by
    apply Finset.exists_le_of_sum_le (nonempty_range_iff.2 hN.ne')
    rw [havg]; simp
  refine ⟨t, Finset.mem_range.1 ht, fun r0 => ?_⟩
  by_contra hbad
  simp only [not_exists, not_le] at hbad
  set φ : Fin d → ℝ := fun r => θ r + t * a r / N with hφ
  have hSt : S t = ∏ r, D m (φ r) ^ d := (kernel' d m φ).symm
  set X : ℝ := (m:ℝ) + 1 with hX
  set W : ℝ := X^d with hW
  have hup : ‖S t‖ ≤ B^d * W^(d-1) := by
    rw [hSt, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ r0)]
    have : ∏ r ∈ univ.erase r0, ‖D m (φ r) ^ d‖ ≤ ∏ r ∈ univ.erase r0, W :=
      Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun r _ => by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_D_le m _) d
    rw [Finset.prod_const, Finset.card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin] at this
    refine mul_le_mul ?_ this (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_D_bad m ρ hρ _ hbad) d
  have hXp : 0 < X := by positivity
  have hWp : 0 < W := by positivity
  have hpow : (B^2 * ((d:ℝ)*m+1))^d < (X^2)^d :=
    pow_lt_pow_left₀ hineq (by positivity) (by omega)
  have hW2 : (X^2)^d = W^2 := by simp only [W]; rw [← pow_mul, ← pow_mul, mul_comm]
  have hWd : W^(d-1) * W = W^d := pow_sub_one_mul (by omega) W
  have hBB : (B^d)^2 = (B^2)^d := by rw [← pow_mul, ← pow_mul, mul_comm]
  have hlt : (B^d * W^(d-1))^2 * ((d:ℝ)*m+1)^d < (W^d)^2 := by
    calc (B^d * W^(d-1))^2 * ((d:ℝ)*m+1)^d = (W^(d-1))^2 * (B^2 * ((d:ℝ)*m+1))^d := by
          simp only [mul_pow]; rw [hBB]; ring
      _ < (W^(d-1))^2 * (X^2)^d := mul_lt_mul_of_pos_left hpow (by positivity)
      _ = (W^d)^2 := by rw [hW2, ← hWd]; ring
  have hD0 : 0 < ((d:ℝ)*m+1)^d := by positivity
  have h1 : ‖S t‖^2 ≤ (B^d * W^(d-1))^2 := pow_le_pow_left₀ (norm_nonneg _) hup 2
  have hCS' : (W^d)^2 ≤ ((d:ℝ)*m+1)^d * C := hCS
  nlinarith

end Basis
