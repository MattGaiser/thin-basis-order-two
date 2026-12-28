import Mathlib

/-! # Mixed radix digits (proof.md §S), ℕ-indexed.

Radices `r : ℕ → ℕ` (positive), place values `rho r k = ∏_{i<k} r i`.  Main facts:
* `carry` : integer digit differences `δ` with `|δ k| ≤ 2(r k − 1)` and `∑ δ k ρ k ≡ 0 (mod ρ D)`
  satisfy `δ k = r k c(k+1) − c k` for a carry sequence `c` with `c 0 = 0`, `|c| ≤ 1`;
* `borrow` : `X' − Y' ≡ X − Y + q (mod ρ D)` forces `x'_k − y'_k ≡ x_k − y_k + κ0 + e (mod r k)`,
  `e ∈ {0,1}`, with `κ0` depending only on the lower digits of `x, y`. -/

namespace Basis.Sparse
open Finset

/-- place value -/
def rho (r : ℕ → ℕ) (k : ℕ) : ℕ := ∏ i ∈ range k, r i

/-- partial value of the digits below `k` -/
def low (r : ℕ → ℕ) (x : ℕ → ℕ) (k : ℕ) : ℕ := ∑ i ∈ range k, x i * rho r i

variable {r : ℕ → ℕ}

lemma rho_succ (k : ℕ) : rho r (k + 1) = rho r k * r k := prod_range_succ _ _

lemma rho_zero : rho r 0 = 1 := rfl

lemma rho_pos (hr : ∀ k, 1 ≤ r k) (k : ℕ) : 0 < rho r k :=
  prod_pos fun i _ => hr i

lemma rho_dvd {k l : ℕ} (h : k ≤ l) : rho r k ∣ rho r l :=
  prod_dvd_prod_of_subset _ _ _ (range_subset_range.2 h)

lemma low_succ (x : ℕ → ℕ) (k : ℕ) : low r x (k + 1) = low r x k + x k * rho r k :=
  sum_range_succ _ _

/-- digits below `k` give a value `< ρ k` -/
lemma low_lt (hr : ∀ k, 1 ≤ r k) (x : ℕ → ℕ) (k : ℕ) (hx : ∀ i < k, x i < r i) :
    low r x k < rho r k := by
  induction k with
  | zero => simp [low, rho]
  | succ k ih =>
    rw [low_succ, rho_succ]
    have h1 := ih (fun i hi => hx i (by omega))
    have h2 : x k + 1 ≤ r k := hx k (by omega)
    nlinarith [rho_pos hr k]

lemma low_congr (x y : ℕ → ℕ) (k : ℕ) (h : ∀ i < k, x i = y i) : low r x k = low r y k :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]

/-- `ρ k` divides the tail `∑_{k ≤ i < D}`. -/
lemma rho_dvd_tail (f : ℕ → ℤ) (k D : ℕ) :
    (rho r k : ℤ) ∣ ∑ i ∈ Ico k D, f i * rho r i :=
  dvd_sum fun i hi => Dvd.dvd.mul_left (Int.natCast_dvd_natCast.2 (rho_dvd (mem_Ico.1 hi).1)) _

/-- **Carry lemma.** -/
theorem carry (hr : ∀ k, 1 ≤ r k) (D : ℕ) (δ : ℕ → ℤ)
    (hδ : ∀ k < D, |δ k| ≤ 2 * ((r k : ℤ) - 1))
    (hdvd : (rho r D : ℤ) ∣ ∑ k ∈ range D, δ k * rho r k) :
    ∃ c : ℕ → ℤ, c 0 = 0 ∧ (∀ k ≤ D, |c k| ≤ 1) ∧ ∀ k < D, δ k = r k * c (k + 1) - c k := by
  set S : ℕ → ℤ := fun k => ∑ i ∈ range k, δ i * rho r i with hS
  have hSs : ∀ k, S (k + 1) = S k + δ k * rho r k := fun k => sum_range_succ _ _
  have hpos : ∀ k, (0 : ℤ) < rho r k := fun k => by exact_mod_cast rho_pos hr k
  -- divisibility
  have hd : ∀ k ≤ D, (rho r k : ℤ) ∣ S k := by
    intro k hk
    have h1 : S k + ∑ i ∈ Ico k D, δ i * rho r i = S D := sum_range_add_sum_Ico _ hk
    have h2 : (rho r k : ℤ) ∣ S D :=
      (Int.natCast_dvd_natCast.2 (rho_dvd hk)).trans hdvd
    have h3 := rho_dvd_tail (r := r) δ k D
    have := dvd_sub h2 h3
    rwa [← h1, add_sub_cancel_right] at this
  -- bound
  have hb : ∀ k ≤ D, |S k| ≤ 2 * ((rho r k : ℤ) - 1) := by
    intro k hk
    induction k with
    | zero => simp [hS, rho]
    | succ k ih =>
      rw [hSs, rho_succ]
      have ih' := ih (by omega)
      have h1 := hδ k (by omega)
      have hp := hpos k
      have : |δ k * rho r k| ≤ 2 * ((r k : ℤ) - 1) * rho r k := by
        rw [abs_mul, abs_of_pos hp]; exact mul_le_mul_of_nonneg_right h1 hp.le
      calc |S k + δ k * rho r k| ≤ |S k| + |δ k * rho r k| := abs_add_le _ _
        _ ≤ 2 * ((rho r k : ℤ) - 1) + 2 * ((r k : ℤ) - 1) * rho r k := add_le_add ih' this
        _ = 2 * (((rho r k * r k : ℕ) : ℤ) - 1) := by push_cast; ring
  refine ⟨fun k => S k / rho r k, by simp [hS], ?_, ?_⟩
  · intro k hk
    obtain ⟨q, hq⟩ := hd k hk
    have h1 := hb k hk
    have hp := hpos k
    simp only
    rw [hq, Int.mul_ediv_cancel_left _ hp.ne']
    rw [hq, abs_mul, abs_of_pos hp] at h1
    by_contra hc
    push Not at hc
    nlinarith
  · intro k hk
    obtain ⟨q, hq⟩ := hd k hk.le
    obtain ⟨q', hq'⟩ := hd (k + 1) hk
    have hp := hpos k
    simp only
    rw [hq, hq', Int.mul_ediv_cancel_left _ hp.ne', Int.mul_ediv_cancel_left _ (hpos _).ne']
    have := hSs k
    rw [hq, hq', rho_succ] at this
    push_cast at this
    have : (rho r k : ℤ) * (δ k - (r k * q' - q)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hp.ne'
    · linarith

/-- one carry step: a zero incoming carry and a small digit difference give zero outgoing carry -/
lemma carry_step {rk c c' δ : ℤ} (h : δ = rk * c' - c) (hc : c = 0) (hδ : |δ| < rk)
    (hc' : |c'| ≤ 1) : δ = 0 ∧ c' = 0 := by
  subst hc
  rw [sub_zero] at h
  subst h
  have hr : 0 < rk := lt_of_le_of_lt (abs_nonneg _) hδ
  rcases abs_le.1 hc' with ⟨h1, h2⟩
  have : c' = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : c' = -1 := by omega
      subst this; simp [abs_of_pos hr] at hδ
    · have : c' = 1 := by omega
      subst this; simp [abs_of_pos hr] at hδ
  simp [this]

/-- zero digit differences below `k` force a zero carry at `k` -/
lemma carry_zero_of {D : ℕ} {δ c : ℕ → ℤ} (hc0 : c 0 = 0)
    (hrec : ∀ k < D, δ k = r k * c (k + 1) - c k) (hr : ∀ k, 1 ≤ r k) :
    ∀ k ≤ D, (∀ i < k, δ i = 0) → c k = 0 := by
  intro k
  induction k with
  | zero => intro _ _; exact hc0
  | succ k ih =>
    intro hk hδ
    have h1 := ih (by omega) (fun i hi => hδ i (by omega))
    have h2 := hrec k (by omega)
    rw [hδ k (by omega), h1, sub_zero] at h2
    have : (r k : ℤ) ≠ 0 := by have := hr k; omega
    rcases mul_eq_zero.1 h2.symm with h | h
    · exact absurd h this
    · exact h

/-- **Injectivity** of the mixed radix value modulo `ρ D`. -/
theorem low_inj (hr : ∀ k, 1 ≤ r k) (D : ℕ) (x y : ℕ → ℕ) (hx : ∀ k < D, x k < r k)
    (hy : ∀ k < D, y k < r k)
    (h : (low r x D : ZMod (rho r D)) = low r y D) : ∀ k < D, x k = y k := by
  have hdvd : (rho r D : ℤ) ∣ ∑ k ∈ range D, ((x k : ℤ) - y k) * rho r k := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have : ((low r x D : ℕ) : ℤ) - ((low r y D : ℕ) : ℤ) =
        ∑ k ∈ range D, ((x k : ℤ) - y k) * rho r k := by
      simp only [low]; push_cast; rw [← sum_sub_distrib]; congr 1; ext k; ring
    rw [← this]; push_cast; rw [h, sub_self]
  obtain ⟨c, hc0, hcb, hrec⟩ := carry hr D (fun k => (x k : ℤ) - y k) (fun k hk => by
    have := hx k hk; have := hy k hk; rw [abs_le]; constructor <;> omega) hdvd
  have key : ∀ k ≤ D, c k = 0 ∧ ∀ i < k, x i = y i := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨hc0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := ih (by omega)
      have := carry_step (hrec k (by omega)) h1 (by
        have := hx k (by omega); have := hy k (by omega); rw [abs_lt]; constructor <;> omega)
        (hcb (k + 1) hk)
      refine ⟨this.2, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · exact h2 i hi
      · subst hi; have := this.1; omega
  exact fun k hk => (key D le_rfl).2 k hk

/-- the borrow offset at position `k` -/
def kap (r : ℕ → ℕ) (x y : ℕ → ℕ) (q : ℤ) (k : ℕ) : ℤ :=
  ((low r x k : ℤ) - low r y k + q) / rho r k

lemma kap_congr (x y x' y' : ℕ → ℕ) (q : ℤ) (k : ℕ) (hx : ∀ i < k, x i = x' i)
    (hy : ∀ i < k, y i = y' i) : kap r x y q k = kap r x' y' q k := by
  simp only [kap, low_congr x x' k hx, low_congr y y' k hy]

lemma low_sub_tail (x : ℕ → ℕ) (k D : ℕ) (hk : k ≤ D) :
    (rho r k : ℤ) ∣ (low r x D : ℤ) - low r x k := by
  have h1 : low r x k + ∑ i ∈ Ico k D, x i * rho r i = low r x D := sum_range_add_sum_Ico _ hk
  have h2 := rho_dvd_tail (r := r) (fun i => (x i : ℤ)) k D
  rw [← h1]; push_cast; simpa using h2

/-- **Borrow lemma.** -/
theorem borrow (hr : ∀ k, 1 ≤ r k) (D : ℕ) (x y x' y' : ℕ → ℕ)
    (hx : ∀ k < D, x k < r k) (hy : ∀ k < D, y k < r k)
    (hx' : ∀ k < D, x' k < r k) (hy' : ∀ k < D, y' k < r k) (q : ℤ)
    (h : (rho r D : ℤ) ∣ ((low r x' D : ℤ) - low r y' D) - ((low r x D : ℤ) - low r y D + q)) :
    ∀ k < D, ∃ e : ℤ, (e = 0 ∨ e = 1) ∧
      (r k : ℤ) ∣ ((x' k : ℤ) - y' k) - ((x k : ℤ) - y k + kap r x y q k + e) := by
  intro k hk
  set ρ : ℤ := (rho r k : ℤ) with hρ
  have hρp : 0 < ρ := by simp only [hρ]; exact_mod_cast rho_pos hr k
  -- reduce mod ρ (k+1)
  have h1 : (rho r (k + 1) : ℤ) ∣ ((low r x' (k+1) : ℤ) - low r y' (k+1)) -
      ((low r x (k+1) : ℤ) - low r y (k+1) + q) := by
    have hd : (rho r (k + 1) : ℤ) ∣ rho r D := Int.natCast_dvd_natCast.2 (rho_dvd hk)
    have := dvd_sub (dvd_add (dvd_add (dvd_sub (hd.trans h) (low_sub_tail x' (k+1) D hk))
      (low_sub_tail y' (k+1) D hk)) (low_sub_tail x (k+1) D hk)) (low_sub_tail y (k+1) D hk)
    obtain ⟨m, hm⟩ := this
    exact ⟨m, by linarith⟩
  rw [rho_succ, low_succ, low_succ, low_succ, low_succ] at h1
  push_cast at h1
  set Z : ℤ := (low r x k : ℤ) - low r y k + q with hZ
  set κ := Z / ρ with hκ
  set τ := Z % ρ with hτ
  have hZe : Z = ρ * κ + τ := (Int.mul_ediv_add_emod Z ρ).symm
  have hτ0 : 0 ≤ τ := Int.emod_nonneg _ hρp.ne'
  have hτ1 : τ < ρ := Int.emod_lt_of_pos _ hρp
  set T : ℤ := (low r x' k : ℤ) - low r y' k with hT
  have hT1 : T < ρ := by
    have := low_lt hr x' k (fun i hi => hx' i (by omega)); simp only [hT, hρ]; omega
  have hT2 : -ρ < T := by
    have := low_lt hr y' k (fun i hi => hy' i (by omega)); simp only [hT, hρ]; omega
  -- ρ ∣ T - τ
  have h2 : ρ ∣ T - τ := by
    have : ρ ∣ ((low r x' k : ℤ) + x' k * ρ - ((low r y' k : ℤ) + y' k * ρ)) -
        ((low r x k : ℤ) + x k * ρ - ((low r y k : ℤ) + y k * ρ) + q) :=
      (Dvd.intro _ rfl).trans h1
    have h3 : T - τ = (((low r x' k : ℤ) + x' k * ρ - ((low r y' k : ℤ) + y' k * ρ)) -
        ((low r x k : ℤ) + x k * ρ - ((low r y k : ℤ) + y k * ρ) + q)) +
        ρ * (κ - x' k + y' k + x k - y k) := by rw [hT]; linarith
    rw [h3]; exact dvd_add this (Dvd.intro _ rfl)
  obtain ⟨m, hm⟩ := h2
  have hm' : m = 0 ∨ m = -1 := by
    have : -2 * ρ < ρ * m := by rw [← hm]; linarith
    have : ρ * m < ρ := by rw [← hm]; linarith
    have h4 : -2 < m := by nlinarith
    have h5 : m < 1 := by nlinarith
    omega
  refine ⟨-m, by omega, ?_⟩
  have h6 : ρ * (r k : ℤ) ∣ ρ * (((x' k : ℤ) - y' k) - ((x k : ℤ) - y k + κ + -m)) := by
    have e1 : ρ * (((x' k : ℤ) - y' k) - ((x k : ℤ) - y k + κ + -m)) =
        ((low r x' k : ℤ) + x' k * ρ - ((low r y' k : ℤ) + y' k * ρ)) -
        ((low r x k : ℤ) + x k * ρ - ((low r y k : ℤ) + y k * ρ) + q) := by
      have : T = τ + ρ * m := by linarith
      rw [hT] at this; linarith
    rw [e1]; exact h1
  exact (mul_dvd_mul_iff_left hρp.ne').1 h6

/-- telescoping `∑_{i<k} (r i − 1) ρ i = ρ k − 1` -/
lemma sum_telescope (hr : ∀ k, 1 ≤ r k) (k : ℕ) :
    ∑ i ∈ range k, (r i - 1) * rho r i + 1 = rho r k := by
  induction k with
  | zero => simp [rho]
  | succ k ih =>
    rw [sum_range_succ, rho_succ, add_right_comm, ih]
    have := hr k
    have : r k - 1 + 1 = r k := by omega
    calc rho r k + (r k - 1) * rho r k = (r k - 1 + 1) * rho r k := by ring
      _ = rho r k * r k := by rw [this, mul_comm]

end Basis.Sparse
