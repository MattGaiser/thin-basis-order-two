import Basis.Arith.Ctx

namespace Basis
namespace Arith
open Finset

namespace Ctx
variable (C : Ctx)

lemma M_pos (x y : ℕ) : 0 < C.S.M x y := Nat.gcd_pos_of_pos_left _ (C.hB.P_pos x)

lemma ndvdD {g : ℕ → Ch} {y p : ℕ} (z : ℕ) (hv : C.VOK y (g y)) (hp : p.Prime)
    (h1 : C.p.Pm (C.S.cls y) < p) (h2 : C.p.Qm (C.S.cls y) < p) (h3 : p ≠ (g y).l) :
    ¬ p ∣ C.D g z y := by
  intro hd
  rcases C.pdvd hv hp (Nat.gcd_dvd_right _ _) hd with h | h | h | h
  · have h4 := Nat.le_of_dvd (C.hB.P_pos y) h
    have h5 := C.hB.P_le y
    have h6 : (p : ℝ) ≤ C.S.P y := by exact_mod_cast h4
    linarith
  · exact h3 h
  · have := (VOK.q_prop C hv (Or.inl rfl)).2.2; omega
  · have := (VOK.q_prop C hv (Or.inr rfl)).2.2; omega

lemma Rel_congr {ℓ : ℕ} {g g' : ℕ → Ch} {z : ℕ} {h : C.ι z → ℤ}
    (hg : ∀ y, h y ≠ 0 → g y.1 = g' y.1) : C.Rel ℓ g z h = C.Rel ℓ g' z h := by
  unfold Rel
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : h y = 0
  · simp [hy]
  · unfold D N; rw [hg y hy]

lemma Num_cast {g : ℕ → Ch} {z p : ℕ} [Fact p.Prime] (h : C.ι z → ℤ)
    (hD : ∀ y ∈ C.supp z h, (C.D g z y : ZMod p) ≠ 0) :
    ((C.Num g z h : ℤ) : ZMod p) = C.Rel p g z h * ∏ y ∈ C.supp z h, (C.D g z y : ZMod p) := by
  classical
  unfold Num Rel
  have e1 : ∑ y, (h y : ZMod p) * (C.sg z y : ZMod p) * ((C.D g z y : ZMod p))⁻¹ =
      ∑ y ∈ C.supp z h, (h y : ZMod p) * (C.sg z y : ZMod p) * ((C.D g z y : ZMod p))⁻¹ := by
    unfold supp; rw [sum_filter]; refine sum_congr rfl fun y _ => ?_
    split_ifs with hy
    · rfl
    · simp only [ne_eq, not_not] at hy; simp [hy]
  rw [e1, sum_mul]; push_cast
  refine sum_congr rfl fun y hy => ?_
  rw [← prod_erase_mul _ _ hy]
  have := hD y hy
  field_simp

lemma sg_ne {p : ℕ} [Fact p.Prime] (z y : ℕ) : (C.sg z y : ZMod p) ≠ 0 := by
  unfold sg; split_ifs <;> simp

lemma mem_Hs {z : ℕ} {h : C.ι z → ℤ} : h ∈ C.Hs z ↔ ∀ y, |h y| ≤ C.p.T (C.S.cls z) := by
  unfold Hs; simp only [Fintype.mem_piFinset, mem_Icc, abs_le]

lemma card_Hs (z : ℕ) : (C.Hs z).card ≤ (2 * C.p.T (C.S.cls z) + 1) ^ C.p.Δ (C.S.cls z) := by
  unfold Hs
  rw [Fintype.card_piFinset, prod_const, Int.card_Icc, card_univ, Fintype.card_coe]
  have : (↑(C.p.T (C.S.cls z)) + 1 - -(↑(C.p.T (C.S.cls z)) : ℤ)).toNat = 2 * C.p.T (C.S.cls z) + 1 := by
    omega
  rw [this]
  exact Nat.pow_le_pow_right (by omega) (C.hB.deg z)

lemma h_unit {z p : ℕ} [Fact p.Prime] {h : C.ι z → ℤ} (hh : h ∈ C.Hs z) (hT : C.p.T (C.S.cls z) < p)
    {y : C.ι z} (hy : h y ≠ 0) : (h y : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro hd
  apply hy
  apply Int.eq_zero_of_abs_lt_dvd hd
  have := (C.mem_Hs.1 hh) y
  omega

end Ctx
end Arith
end Basis
