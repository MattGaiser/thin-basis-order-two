import Basis.SparseInputs

/-! # (S-A): unimodular integer matrices with unimodular pairwise differences (b2).

`P = X · ∏_{k=1}^{t} (X^k − 1) + 1` is monic; in `A = ℤ[X]/(P)` the root `r` satisfies
`r · ∏ (r^k − 1) = −1`, so `r` and every `r^k − 1` (`1 ≤ k ≤ t`) are units.  `C i` is the
matrix of multiplication by `r^i` in the power basis; `C i − C j` is the matrix of
`± r^{min} (r^{|i−j|} − 1)`. -/

namespace Basis

open Polynomial

theorem sparseAlgebra : SparseAlgebraProp := by
  intro t _
  set Q : ℤ[X] := ∏ k ∈ Finset.range t, (X ^ (k + 1) - C 1) with hQdef
  have hQm : Q.Monic := monic_prod_of_monic _ _ fun k _ => monic_X_pow_sub_C 1 (by omega)
  have hXQ : (X * Q).Monic := monic_X.mul hQm
  have hXQd : 1 ≤ (X * Q).natDegree := by
    rw [monic_X.natDegree_mul hQm, natDegree_X]; omega
  have hPm : (X * Q + C 1).Monic := by
    refine hXQ.add_of_left ?_
    refine lt_of_le_of_lt degree_C_le ?_
    rw [degree_eq_natDegree hXQ.ne_zero]; exact_mod_cast hXQd
  set P := X * Q + C 1
  let pb := AdjoinRoot.powerBasis' hPm
  set r := AdjoinRoot.root P
  have hrel : r * ∏ k ∈ Finset.range t, (r ^ (k + 1) - 1) = -1 := by
    have h0 : AdjoinRoot.mk P P = 0 := AdjoinRoot.mk_self
    have : AdjoinRoot.mk P P = r * ∏ k ∈ Finset.range t, (r ^ (k + 1) - 1) + 1 := by
      simp [P, Q, map_prod, r]
    rw [this] at h0; exact eq_neg_of_add_eq_zero_left h0
  have hu : IsUnit (r * ∏ k ∈ Finset.range t, (r ^ (k + 1) - 1)) := by
    rw [hrel]; exact isUnit_one.neg
  have hr : IsUnit r := isUnit_of_dvd_unit (dvd_mul_right _ _) hu
  have hk : ∀ k < t, IsUnit (r ^ (k + 1) - 1) := fun k hk =>
    isUnit_of_dvd_unit ((Finset.dvd_prod_of_mem (fun k => r ^ (k + 1) - 1)
      (Finset.mem_range.2 hk)).trans (dvd_mul_left _ _)) hu
  have hdiff : ∀ i j : ℕ, i < j → j < t → IsUnit (r ^ j - r ^ i) := by
    intro i j hij hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have : r ^ (i + k + 1) - r ^ i = r ^ i * (r ^ (k + 1) - 1) := by ring
    rw [this]; exact (hr.pow i).mul (hk k (by omega))
  refine ⟨pb.dim, (by rw [show pb.dim = P.natDegree from rfl, natDegree_add_C]; exact hXQd), fun i =>
    Algebra.leftMulMatrix pb.basis (r ^ (i : ℕ)), fun i => ?_, fun i j hij => ?_⟩
  · exact (Matrix.isUnit_iff_isUnit_det _).1 ((hr.pow _).map _)
  · rw [← map_sub]
    refine (Matrix.isUnit_iff_isUnit_det _).1 (IsUnit.map _ ?_)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · rw [← neg_sub]; exact (hdiff _ _ h j.2).neg
    · exact hdiff _ _ h i.2

end Basis
