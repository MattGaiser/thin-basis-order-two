import Mathlib

/-! # The lattice argument of case (c) (proof.md §S (S2)(c)).

Both labels ordinary: one vector of `d` digit differences `dx, dy` with carries `c`
(`dx + dy = diag(r) c⁺ − c`, `c 0 = 0`), echoed as `A dx + B dy ≡ 0 (mod p')` with `A − B`
unimodular (`N (A − B) = 1`), all moduli in a cluster `[P − 1, P + W]`, margins `2m`.
Then everything vanishes. -/

namespace Basis.Sparse
open Finset Matrix

variable {d : ℕ}

lemma mulVec_abs_le (A : Matrix (Fin d) (Fin d) ℤ) (v : Fin d → ℤ) (M V : ℤ)
    (hA : ∀ a b, |A a b| ≤ M) (hv : ∀ j, |v j| ≤ V) (k : Fin d) :
    |(A *ᵥ v) k| ≤ d * M * V := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hA k k)
  simp only [mulVec, dotProduct]
  calc |∑ j, A k j * v j| ≤ ∑ j, |A k j * v j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, M * V := sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul (hA k j) (hv j) (abs_nonneg _) hM
    _ = d * M * V := by simp; ring

theorem lattice (A B N : Matrix (Fin d) (Fin d) ℤ) (M P W m : ℤ)
    (hA : ∀ a b, |A a b| ≤ M) (hB : ∀ a b, |B a b| ≤ M) (hN : ∀ a b, |N a b| ≤ M)
    (hNinv : N * (A - B) = 1)
    (rr pp : Fin d → ℤ) (hr1 : ∀ k, P - 1 ≤ rr k) (hr2 : ∀ k, rr k + 1 ≤ P + W)
    (hp1 : ∀ k, P ≤ pp k) (hp2 : ∀ k, pp k ≤ P + W)
    (hW : 1 ≤ W) (hWP : W ≤ P) (hm0 : 0 ≤ m) (hM : 0 ≤ M)
    (hm : (d : ℤ) ^ 2 * M ^ 2 * (5 * W + 1) + W + 1 ≤ 2 * m)
    (hP : 2 * d * M * ((d : ℤ) ^ 2 * M ^ 2 * (5 * W + 1)) < P)
    (dx dy : Fin d → ℤ) (c : ℕ → ℤ) (hc0 : c 0 = 0) (hc : ∀ k ≤ d, |c k| ≤ 1)
    (hrel : ∀ k : Fin d, dx k + dy k = rr k * c (k + 1) - c k)
    (hdx : ∀ k, |dx k| ≤ rr k - 1 - 2 * m) (hdy : ∀ k, |dy k| ≤ rr k - 1 - 2 * m)
    (hcong : ∀ k, pp k ∣ (A *ᵥ dx + B *ᵥ dy) k) :
    (∀ k, dx k = 0 ∧ dy k = 0) ∧ ∀ k ≤ d, c k = 0 := by
  set E : ℤ := (d : ℤ) ^ 2 * M ^ 2 * (5 * W + 1) with hE
  have hE0 : 0 ≤ E := by positivity
  have hPpos : 0 < P := lt_of_le_of_lt (by positivity) hP
  choose K hK using hcong
  -- bounds on digit differences
  have hdx' : ∀ k, |dx k| ≤ P + W := fun k => by linarith [hdx k, hr2 k]
  have hdy' : ∀ k, |dy k| ≤ P + W := fun k => by linarith [hdy k, hr2 k]
  -- bound on K
  have hKb : ∀ k, |K k| ≤ 4 * d * M := by
    intro k
    have h1 : |(A *ᵥ dx + B *ᵥ dy) k| ≤ 2 * d * M * (P + W) := by
      rw [Pi.add_apply]
      have := abs_add_le ((A *ᵥ dx) k) ((B *ᵥ dy) k)
      have := mulVec_abs_le A dx M _ hA hdx' k
      have := mulVec_abs_le B dy M _ hB hdy' k
      linarith
    rw [hK k, abs_mul, abs_of_pos (lt_of_lt_of_le hPpos (hp1 k))] at h1
    have h2 : pp k * |K k| ≤ pp k * (4 * d * M) := by
      have : 2 * d * M * (P + W) ≤ 4 * d * M * P := by
        have : (0 : ℤ) ≤ d * M := by positivity
        nlinarith
      have : 4 * d * M * P ≤ 4 * d * M * pp k := by
        have : (0 : ℤ) ≤ 4 * d * M := by positivity
        nlinarith [hp1 k]
      linarith
    exact le_of_mul_le_mul_left h2 (lt_of_lt_of_le hPpos (hp1 k))
  set b : Fin d → ℤ := fun k => c (k + 1) with hb
  set ci : Fin d → ℤ := fun k => c k with hci
  have hbb : ∀ k, |b k| ≤ 1 := fun k => hc _ (by omega)
  have hcib : ∀ k, |ci k| ≤ 1 := fun k => hc _ (by omega)
  set e : Fin d → ℤ := fun k => (pp k - P) * K k - (B *ᵥ fun j => (rr j - P) * b j) k +
    (B *ᵥ ci) k with he
  have hdecomp : (A - B) *ᵥ dx = P • (K - B *ᵥ b) + e := by
    ext k
    have h1 : ((A - B) *ᵥ dx) k = (A *ᵥ dx + B *ᵥ dy) k - (B *ᵥ (dx + dy)) k := by
      simp [sub_mulVec, mulVec_add]
    have h2 : dx + dy = (fun j => P * b j) + (fun j => (rr j - P) * b j) - ci := by
      ext j; simp only [Pi.add_apply, Pi.sub_apply, hb, hci]; rw [hrel j]; ring
    rw [h1, h2, hK k]
    simp only [mulVec_sub, mulVec_add, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, he]
    have : (B *ᵥ fun j => P * b j) k = P * (B *ᵥ b) k := by
      simp only [mulVec, dotProduct, mul_sum]; congr 1; ext j; ring
    rw [this]; ring
  have heb : ∀ k, |e k| ≤ d * M * (5 * W + 1) := by
    intro k
    have h1 : |(pp k - P) * K k| ≤ W * (4 * d * M) := by
      rw [abs_mul]
      exact mul_le_mul (by rw [abs_le]; constructor <;> linarith [hp1 k, hp2 k]) (hKb k)
        (abs_nonneg _) (by linarith)
    have hrw : ∀ j, |rr j - P| ≤ W := fun j => by
      rw [abs_le]; constructor
      · linarith [hr1 j]
      · linarith [hr2 j]
    have h2 := mulVec_abs_le B (fun j => (rr j - P) * b j) M W hB (fun j => by
      rw [abs_mul]
      have := mul_le_mul (hrw j) (hbb j) (abs_nonneg _) (by linarith)
      linarith) k
    have h3 := mulVec_abs_le B ci M 1 hB hcib k
    simp only [he]
    have := abs_add_le ((pp k - P) * K k - (B *ᵥ fun j => (rr j - P) * b j) k) ((B *ᵥ ci) k)
    have := abs_sub ((pp k - P) * K k) ((B *ᵥ fun j => (rr j - P) * b j) k)
    nlinarith
  have hdx_eq : dx = P • (N *ᵥ (K - B *ᵥ b)) + N *ᵥ e := by
    have : dx = N *ᵥ ((A - B) *ᵥ dx) := by rw [mulVec_mulVec, hNinv, one_mulVec]
    rw [this, hdecomp, mulVec_add, mulVec_smul]
  have hNe : ∀ k, |(N *ᵥ e) k| ≤ E := by
    intro k
    have := mulVec_abs_le N e M _ hN heb k
    calc |(N *ᵥ e) k| ≤ d * M * (d * M * (5 * W + 1)) := this
      _ = E := by rw [hE]; ring
  -- the integer vector vanishes
  have hv0 : ∀ k, (N *ᵥ (K - B *ᵥ b)) k = 0 := by
    intro k
    by_contra hne
    have h1 : dx k = P * (N *ᵥ (K - B *ᵥ b)) k + (N *ᵥ e) k := by
      conv_lhs => rw [hdx_eq]
      simp
    have h2 : P ≤ |P * (N *ᵥ (K - B *ᵥ b)) k| := by
      rw [abs_mul, abs_of_pos hPpos]
      have : 1 ≤ |(N *ᵥ (K - B *ᵥ b)) k| := Int.one_le_abs hne
      nlinarith
    have h3 := abs_sub_abs_le_abs_sub (P * (N *ᵥ (K - B *ᵥ b)) k) (-(N *ᵥ e) k)
    rw [abs_neg, sub_neg_eq_add, ← h1] at h3
    linarith [hdx k, hr2 k, hNe k]
  have hdxE : ∀ k, |dx k| ≤ E := by
    intro k
    have h1 : dx k = P * (N *ᵥ (K - B *ᵥ b)) k + (N *ᵥ e) k := by
      conv_lhs => rw [hdx_eq]
      simp
    rw [h1, hv0 k, mul_zero, zero_add]; exact hNe k
  -- carries vanish
  have hb0 : ∀ k : Fin d, c (k + 1) = 0 := by
    intro k
    by_contra hne
    have hb1 : |c (k + 1)| = 1 := le_antisymm (hc _ (by omega)) (Int.one_le_abs hne)
    have h1 : dy k = rr k * c (k + 1) - c k - dx k := by linarith [hrel k]
    have h2 : |rr k * c (k + 1)| = rr k := by
      rw [abs_mul, hb1, mul_one, abs_of_pos (by linarith [hdx k, abs_nonneg (dx k)] : (0:ℤ) < rr k)]
    have h3 : rr k - 1 - E ≤ |dy k| := by
      have := abs_sub_abs_le_abs_sub (rr k * c (k + 1)) (c k + dx k)
      have h4 := abs_add_le (c k) (dx k)
      have h5 := hc k (by omega)
      rw [h2, show rr k * c (k + 1) - (c k + dx k) = dy k by linarith] at this
      linarith [hdxE k]
    linarith [hdy k, hr1 k]
  have hcall : ∀ k ≤ d, c k = 0 := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; exact hc0
    · have := hb0 ⟨k - 1, by omega⟩
      simpa [Nat.sub_add_cancel h] using this
  refine ⟨?_, hcall⟩
  -- K vanishes, then dx, dy
  have hbz : b = 0 := by ext k; exact hb0 k
  have hciz : ci = 0 := by ext k; exact hcall k (by omega)
  have hK0 : ∀ k, K k = 0 := by
    intro k
    have h1 : ((A - B) *ᵥ dx) k = pp k * K k := by
      have h1 : ((A - B) *ᵥ dx) k = (A *ᵥ dx + B *ᵥ dy) k - (B *ᵥ (dx + dy)) k := by
        simp [sub_mulVec, mulVec_add]
      have h2 : dx + dy = 0 := by
        ext j; simp only [Pi.add_apply, Pi.zero_apply]; rw [hrel j]
        have := hb0 j; have := hcall j (by omega); simp_all
      rw [h1, h2, hK k]; simp
    have hAB : ∀ a b, |(A - B) a b| ≤ 2 * M := fun a b' => by
      rw [Matrix.sub_apply]
      have := abs_sub (A a b') (B a b'); linarith [hA a b', hB a b']
    have h2 := mulVec_abs_le (A - B) dx (2 * M) E hAB hdxE k
    rw [h1, abs_mul, abs_of_pos (lt_of_lt_of_le hPpos (hp1 k))] at h2
    by_contra hne
    have : 1 ≤ |K k| := Int.one_le_abs hne
    have : pp k ≤ pp k * |K k| := by nlinarith [hp1 k]
    have : (d : ℤ) * (2 * M) * E < pp k := by linarith [hp1 k]
    linarith
  have hdx0 : ∀ k, dx k = 0 := by
    intro k
    have : (A - B) *ᵥ dx = 0 := by
      ext j
      have h1 : ((A - B) *ᵥ dx) j = (A *ᵥ dx + B *ᵥ dy) j - (B *ᵥ (dx + dy)) j := by
        simp [sub_mulVec, mulVec_add]
      have h2 : dx + dy = 0 := by
        ext i; simp only [Pi.add_apply, Pi.zero_apply]; rw [hrel i]
        have := hb0 i; have := hcall i (by omega); simp_all
      rw [h1, h2, hK j, hK0 j]; simp
    have h3 : dx = N *ᵥ ((A - B) *ᵥ dx) := by rw [mulVec_mulVec, hNinv, one_mulVec]
    rw [h3, this, mulVec_zero]; rfl
  intro k
  refine ⟨hdx0 k, ?_⟩
  have := hrel k
  rw [hdx0 k, hb0 k, hcall k (by omega)] at this
  linarith

end Basis.Sparse
