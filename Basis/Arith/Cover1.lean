import Basis.Arith.Build
import Basis.Phase

/-! Phase errors of chunk representatives (proof.md Lemmas 7.1, 7.2) for the greedy steps. -/

namespace Basis
namespace Arith
open Finset

namespace Ctx
variable (C : Ctx)

noncomputable def U (x y : ℕ) : ℕ := (C.S.P x / C.S.M x y) * N C.build x
noncomputable def V (x y : ℕ) : ℕ := C.D C.build x y
noncomputable def Us (x y : ℕ) : ℤ := Int.gcdA (C.U x y) (C.V x y)
noncomputable def Lph (z y : ℕ) (c : ℤ) : ℝ :=
  B2.Ex (C.S.M z y) (C.U z y) (C.V z y) (C.Us z y) c (c % (C.S.M z y : ℤ))
noncomputable def Rph (z y : ℕ) (c : ℤ) : ℝ := B2.Ey (C.S.M z y) (C.U z y) (C.Us y z) c
noncomputable def F (z y : ℕ) (c : ℤ) : ℝ := by
  classical exact if C.LeftMode z y then C.Lph z y c else C.Rph z y c
noncomputable def fr (z y : ℕ) : ℤ := by
  classical exact if C.LeftMode z y then ((C.U z y : ℤ) * C.Us z y - 1) / (C.V z y) else C.Us y z

lemma M_comm (x y : ℕ) : C.S.M x y = C.S.M y x := Nat.gcd_comm _ _

lemma V_eq_U (x y : ℕ) : C.V x y = C.U y x := by
  unfold V U D; rw [C.M_comm]

lemma N_pos (x : ℕ) : 0 < N C.build x := by
  have hv := C.vok_all x
  obtain ⟨a, b, hu⟩ := hv.su
  have h1 := (VOK.q_prop C hv (Or.inl rfl)).1.pos
  have h2 := (VOK.q_prop C hv (Or.inr rfl)).1.pos
  unfold N; rw [hu]; exact Nat.mul_pos hv.lp.pos (Nat.mul_pos (pow_pos h1 _) (pow_pos h2 _))

lemma U_pos (x y : ℕ) : 0 < C.U x y := by
  unfold U
  have hMd : C.S.M x y ∣ C.S.P x := Nat.gcd_dvd_left _ _
  exact Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd (C.hB.P_pos x) hMd) (C.M_pos x y)) (C.N_pos x)

lemma V_pos (x y : ℕ) : 0 < C.V x y := by rw [V_eq_U]; exact C.U_pos y x

lemma MU (x y : ℕ) : C.S.M x y * C.U x y = C.S.P x * N C.build x := by
  unfold U; rw [← mul_assoc, Nat.mul_div_cancel' (show C.S.M x y ∣ C.S.P x from Nat.gcd_dvd_left _ _)]

lemma MV (x y : ℕ) : C.S.M x y * C.V x y = C.S.P y * N C.build y := by
  rw [V_eq_U, C.M_comm, MU]

lemma cop {x y : ℕ} (hy : y ∈ C.S.nbr x) : Nat.Coprime (C.U x y) (C.V x y) :=
  Nat.coprime_of_dvd fun p hp h1 h2 => C.no_common hy hp h1 h2

lemma Us_spec {x y : ℕ} (hy : y ∈ C.S.nbr x) : C.Us x y * C.U x y ≡ 1 [ZMOD C.V x y] := by
  have h := Int.gcd_eq_gcd_ab (C.U x y) (C.V x y)
  rw [Int.gcd_natCast_natCast, C.cop hy] at h
  rw [Int.modEq_iff_dvd]
  exact ⟨Int.gcdB (C.U x y) (C.V x y), by unfold Us; push_cast at h ⊢; linarith⟩

lemma l_dvd_U (z y : ℕ) : (C.build z).l ∣ C.U z y := by
  unfold U N; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

/-- Lemma 7.2: increments of the phase along `c + t P_z`. -/
lemma incr {z y : ℕ} (hy : y ∈ C.S.nbr z) (c t : ℤ) :
    C.F z y (c + t * C.S.P z) = C.F z y c + t * C.fr z y / N C.build z := by
  have hN : (N C.build z : ℝ) ≠ 0 := by exact_mod_cast (C.N_pos z).ne'
  have hU : (C.U z y : ℝ) ≠ 0 := by exact_mod_cast (C.U_pos z y).ne'
  have hV : (C.V z y : ℝ) ≠ 0 := by exact_mod_cast (C.V_pos z y).ne'
  have hM : (C.S.M z y : ℝ) ≠ 0 := by exact_mod_cast (C.M_pos z y).ne'
  have hP : (C.S.P z : ℝ) = C.S.M z y * C.U z y / N C.build z := by
    rw [eq_div_iff hN]; exact_mod_cast (C.MU z y).symm
  unfold F fr
  split_ifs with hL
  · unfold Lph B2.Ex
    have hr : (c + t * C.S.P z) % (C.S.M z y : ℤ) = c % (C.S.M z y : ℤ) := by
      obtain ⟨k, hk⟩ : (C.S.M z y : ℤ) ∣ C.S.P z := by exact_mod_cast Nat.gcd_dvd_left _ _
      rw [hk, show c + t * (↑(C.S.M z y) * k) = c + ↑(C.S.M z y) * (t * k) by ring]
      exact Int.add_mul_emod_self_left _ _ _
    rw [hr]
    have hdv : (C.V z y : ℤ) ∣ (C.U z y : ℤ) * C.Us z y - 1 := by
      have := (Int.modEq_iff_dvd.1 (C.Us_spec hy))
      rw [show (C.U z y : ℤ) * C.Us z y - 1 = -(1 - C.Us z y * C.U z y) by ring]
      exact this.neg_right
    have hfr : (((C.U z y : ℤ) * C.Us z y - 1) / (C.V z y) : ℤ) * (C.V z y : ℝ) =
        C.U z y * C.Us z y - 1 := by
      exact_mod_cast Int.ediv_mul_cancel hdv
    set k : ℤ := ((C.U z y : ℤ) * C.Us z y - 1) / (C.V z y)
    have hUs : (C.Us z y : ℝ) = (k * C.V z y + 1) / C.U z y := by
      rw [eq_div_iff hU]; linarith
    push_cast
    rw [hP, hUs]
    field_simp
    ring
  · unfold Rph B2.Ey
    push_cast
    rw [hP]
    field_simp

/-- the frequency modulo `l_z`: `σ / D` -/
lemma fr_zmod {z y : ℕ} (hy : y ∈ C.S.nbr z) [Fact (C.build z).l.Prime] :
    (C.fr z y : ZMod (C.build z).l) =
      (C.sg z y : ZMod (C.build z).l) * ((C.D C.build z y : ZMod (C.build z).l))⁻¹ := by
  have hne : z ≠ y := fun e => C.hB.irrefl z (by rw [← e] at hy; exact hy)
  have hD : ((C.D C.build z y : ℕ) : ZMod (C.build z).l) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact C.ndvd_all z (C.nbr_ball2 (C.hB.symm _ _ hy)) hne
  have hU0 : ((C.U z y : ℕ) : ZMod (C.build z).l) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; exact C.l_dvd_U z y
  unfold fr sg
  split_ifs with hL
  · have hdv : (C.V z y : ℤ) ∣ (C.U z y : ℤ) * C.Us z y - 1 := by
      have := (Int.modEq_iff_dvd.1 (C.Us_spec hy))
      rw [show (C.U z y : ℤ) * C.Us z y - 1 = -(1 - C.Us z y * C.U z y) by ring]
      exact this.neg_right
    have h1 := Int.ediv_mul_cancel hdv
    have h2 := congrArg (fun x : ℤ => (x : ZMod (C.build z).l)) h1
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one, hU0, zero_mul,
      zero_sub] at h2
    rw [eq_mul_inv_iff_mul_eq₀ hD]; push_cast; exact h2
  · have h1 := C.Us_spec (C.hB.symm _ _ hy)
    rw [C.V_eq_U y z, ← C.V_eq_U z y] at h1
    have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (C.build z).l).2
      ((Int.natCast_dvd_natCast.2 (C.l_dvd_U z y)).trans (Int.modEq_iff_dvd.1 h1))
    push_cast at h2
    rw [eq_mul_inv_iff_mul_eq₀ hD]; push_cast; exact h2

/-- if `M ∣ c`, the left and right phases of `c` on `z y` sum to an integer -/
lemma sum_int {z y : ℕ} (hy : y ∈ C.S.nbr z) {c : ℤ} (hc : (C.S.M z y : ℤ) ∣ c) :
    ∃ k : ℤ, C.Lph z y c + C.Rph z y c = k := by
  have hc0 : c % (C.S.M z y : ℤ) = 0 := Int.emod_eq_zero_of_dvd hc
  obtain ⟨m, rfl⟩ := hc
  have h1 := Int.modEq_iff_dvd.1 (C.Us_spec hy)
  have h2 := Int.modEq_iff_dvd.1 (C.Us_spec (C.hB.symm _ _ hy))
  rw [C.V_eq_U y z, ← C.V_eq_U z y] at h2
  set X : ℤ := C.Us z y * C.U z y + C.Us y z * C.V z y - 1 with hX
  have hU : (C.U z y : ℤ) ∣ X := by
    have : X = C.Us z y * C.U z y - (1 - C.Us y z * C.V z y) := by ring
    rw [this]; exact dvd_sub (dvd_mul_left _ _) h2
  have hV : (C.V z y : ℤ) ∣ X := by
    have : X = C.Us y z * C.V z y - (1 - C.Us z y * C.U z y) := by ring
    rw [this]; exact dvd_sub (dvd_mul_left _ _) h1
  have hcopZ : IsCoprime (C.U z y : ℤ) (C.V z y : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.2 (by rw [Int.gcd_natCast_natCast]; exact C.cop hy)
  obtain ⟨k, hk⟩ := hcopZ.mul_dvd hU hV
  refine ⟨m * k, ?_⟩
  unfold Lph Rph B2.Ex B2.Ey
  rw [hc0]
  have hk' : (C.Us z y : ℝ) * C.U z y + C.Us y z * C.V z y - 1 = C.U z y * C.V z y * k := by
    exact_mod_cast hk
  have hU' : (C.U z y : ℝ) ≠ 0 := by exact_mod_cast (C.U_pos z y).ne'
  have hV' : (C.V z y : ℝ) ≠ 0 := by exact_mod_cast (C.V_pos z y).ne'
  have hM : (C.S.M z y : ℝ) ≠ 0 := by exact_mod_cast (C.M_pos z y).ne'
  push_cast
  field_simp
  linear_combination (↑(C.S.M z y) * (m : ℝ)) * hk'

end Ctx
end Arith
end Basis
