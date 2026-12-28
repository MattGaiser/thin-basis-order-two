import Basis.Arith.Cover1

/-! Choice of phases (proof.md Lemma 7.4) via finite Kronecker. -/

namespace Basis
namespace Arith
open Finset

namespace Ctx
variable (C : Ctx)

lemma rho_le {i j : ℕ} (h1 : i ≤ j + 1) (h2 : j ≤ i + 1) : C.p.ρ i ≤ C.p.ρ0 j / 2 := by
  unfold Prm.ρ
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rcases (show j = i - 1 ∨ j = i ∨ j = i + 1 by omega) with rfl | rfl | rfl
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

lemma rho_pos (j : ℕ) : 0 < C.p.ρ j := by
  unfold Prm.ρ
  have := C.hB.rho_pos
  exact half_pos (lt_min (this _) (lt_min (this _) (this _)))

lemma Tk_le_T (z : ℕ) : Tk (C.S.nbr z).card (C.p.ρ (C.S.cls z)) ≤ C.p.T (C.S.cls z) := by
  unfold Prm.T
  exact single_le_sum (f := fun d => Tk d (C.p.ρ (C.S.cls z))) (fun _ _ => Nat.zero_le _)
    (mem_range.2 (Nat.lt_succ_of_le (C.hB.deg z)))

/-- Lemma 7.4: every chunk residue has a representative with small phases on all incident edges. -/
lemma phases (z : ℕ) (r : ℤ) : ∃ t : ℕ, ∀ y ∈ C.S.nbr z, ∃ k : ℤ,
    |C.F z y (r + t * C.S.P z) - k| ≤ C.p.ρ (C.S.cls z) := by
  classical
  have hρ := C.rho_pos (C.S.cls z)
  have hl := (C.vok_all z).lp
  have : Fact (C.build z).l.Prime := ⟨hl⟩
  have hrel : ∀ h : C.ι z → ℤ, h ≠ 0 →
      (∀ i, |h i| ≤ (Tk (C.S.nbr z).card (C.p.ρ (C.S.cls z)) : ℤ)) →
      ¬ ((N C.build z : ℤ) ∣ ∑ i, h i * C.fr z i) := by
    intro h h0 hb hdvd
    have hh : h ∈ C.Hs z := C.mem_Hs.2 fun i => (hb i).trans (by exact_mod_cast C.Tk_le_T z)
    have hR := C.rel_all z h hh h0
    apply hR
    have hl' : ((C.build z).l : ℤ) ∣ ∑ i, h i * C.fr z i :=
      (Int.natCast_dvd_natCast.2 (dvd_mul_right _ _)).trans hdvd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hl'
    push_cast at hl'
    unfold Rel
    rw [← hl']
    refine sum_congr rfl fun i _ => ?_
    rw [C.fr_zmod i.2]; ring
  obtain ⟨t, -, ht⟩ := Tk_spec (C.S.nbr z).card hρ (C.ι z) (Fintype.card_coe _) (N C.build z)
    (C.N_pos z) (fun i => C.fr z i) hrel (fun i => C.F z i r)
  refine ⟨t, fun y hy => ?_⟩
  obtain ⟨k, hk⟩ := ht ⟨y, hy⟩
  refine ⟨k, ?_⟩
  have := C.incr hy r t
  push_cast at this
  rw [this]; exact hk

end Ctx
end Arith
end Basis
