import Mathlib

/-!
# Phase identity and the covering step (basis.md §7, proof.md Lemmas 7.1, 7.2, 7.5) — b2

Edge `x → y` with common modulus `M`, steps `a_x = M U`, `a_y = M V`, `H = M U V`,
`Ustar * U ≡ 1 [ZMOD V]`. Left chunk representative `cx` with residue `r ≡ cx (mod M)`,
right chunk representative `cy ≡ 0 (mod M)`.
-/

namespace B2

/-- Left phase error `E_x`. -/
noncomputable def Ex (M U V Ustar cx r : ℤ) : ℝ :=
  ((cx - r : ℤ) : ℝ) * Ustar / (M * V) - (cx : ℝ) / (M * U * V)

/-- Right phase error `E_y`. -/
noncomputable def Ey (M V Ustar cy : ℤ) : ℝ := (cy : ℝ) * Ustar / (M * V)

/-- Lemma 7.1 (phase identity). -/
theorem phase_identity (M U V Ustar cx cy r s h l : ℤ) (hM : M ≠ 0) (hU : U ≠ 0) (hV : V ≠ 0)
    (hinv : Ustar * U ≡ 1 [ZMOD V])
    (hs : s = (cx + M * U * h) + (cy + M * V * l)) :
    ∃ z : ℤ, ((s - r : ℤ) : ℝ) * Ustar / (M * V) =
      ((cx + M * U * h : ℤ) : ℝ) / (M * U * V) + Ex M U V Ustar cx r + Ey M V Ustar cy + z := by
  obtain ⟨k, hk⟩ : ∃ k, Ustar * U - 1 = V * k := (Int.ModEq.dvd hinv.symm)
  refine ⟨h * k + l * Ustar, ?_⟩
  have hk' : ((Ustar : ℝ) * U - 1) = V * k := by exact_mod_cast hk
  subst hs
  unfold Ex Ey
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM
  have hU' : (U : ℝ) ≠ 0 := by exact_mod_cast hU
  have hV' : (V : ℝ) ≠ 0 := by exact_mod_cast hV
  push_cast
  field_simp
  linear_combination ((↑M:ℝ) * ↑U * ↑h) * hk'

/-- Lemma 7.2, left increment: adding `P` to `cx` (with `P * N = M * U`, i.e. `U = (P/M) N`)
changes `E_x` by `k / N` where `k * V ≡ -1 (mod N)` — here stated as: the change times `N`
is an integer `k` with `U * Ustar - 1 = k * V`. -/
theorem left_increment (M U V Ustar cx r P N : ℤ) (hM : M ≠ 0) (hU : U ≠ 0) (hV : V ≠ 0)
    (hN : N ≠ 0) (hPN : P * N = M * U) (k : ℤ) (hk : U * Ustar - 1 = k * V) :
    Ex M U V Ustar (cx + P) r - Ex M U V Ustar cx r = (k : ℝ) / N := by
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM
  have hU' : (U : ℝ) ≠ 0 := by exact_mod_cast hU
  have hV' : (V : ℝ) ≠ 0 := by exact_mod_cast hV
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have hPN' : (P : ℝ) * N = M * U := by exact_mod_cast hPN
  have hk' : (U : ℝ) * Ustar - 1 = k * V := by exact_mod_cast hk
  have hP' : (P : ℝ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hPN'; exact mul_ne_zero hM' hU' hPN'.symm
  have e : Ex M U V Ustar (cx + P) r - Ex M U V Ustar cx r =
      (P : ℝ) * ((U : ℝ) * Ustar - 1) / (M * U * V) := by
    unfold Ex; push_cast; field_simp; ring
  rw [e, hk', ← hPN']
  field_simp

/-- CRT step: a common solution exists, explicitly. -/
theorem crt_exists (M U V Ustar cx cy s : ℤ) (hinv : Ustar * U ≡ 1 [ZMOD V])
    (hres : M ∣ s - cx - cy) :
    ∃ X : ℤ, X ≡ cx [ZMOD M * U] ∧ s - X ≡ cy [ZMOD M * V] := by
  obtain ⟨d, hd⟩ := hres
  obtain ⟨k, hk⟩ : ∃ k, Ustar * U - 1 = V * k := (Int.ModEq.dvd hinv.symm)
  refine ⟨cx + M * U * (d * Ustar), ?_, ?_⟩
  · exact (Int.modEq_iff_dvd.2 ⟨d * Ustar, by ring⟩).symm
  · refine (Int.modEq_iff_dvd.2 ⟨-(d * k), ?_⟩).symm
    linear_combination hd - M * d * hk

/-- **Covering step** (Lemma 7.5): if the phase errors are within `ρx, ρy` of integers and
`X⋆/H ≡ (s-r)U⋆/(MV) (mod 1)`, then there is an integer `X` on the left progression class,
with `s - X` on the right progression class, and `|X - X⋆| ≤ (ρx+ρy) H`. -/
theorem cover_step (M U V Ustar cx cy r s : ℤ) (hM : 0 < M) (hU : 0 < U) (hV : 0 < V)
    (hinv : Ustar * U ≡ 1 [ZMOD V]) (hres : M ∣ s - cx - cy)
    (Xs ρx ρy : ℝ)
    (hXs : ∃ z : ℤ, Xs / (M * U * V) = ((s - r : ℤ) : ℝ) * Ustar / (M * V) + z)
    (hEx : ∃ z : ℤ, |Ex M U V Ustar cx r - z| ≤ ρx)
    (hEy : ∃ z : ℤ, |Ey M V Ustar cy - z| ≤ ρy) :
    ∃ X : ℤ, X ≡ cx [ZMOD M * U] ∧ s - X ≡ cy [ZMOD M * V] ∧
      |(X : ℝ) - Xs| ≤ (ρx + ρy) * (M * U * V) := by
  obtain ⟨X0, h1, h2⟩ := crt_exists M U V Ustar cx cy s hinv hres
  obtain ⟨h, hh⟩ : ∃ h, X0 = cx + M * U * h := by
    obtain ⟨t, ht⟩ := (Int.modEq_iff_dvd.1 h1.symm)
    exact ⟨t, by linarith⟩
  obtain ⟨l, hl⟩ : ∃ l, s - X0 = cy + M * V * l := by
    obtain ⟨t, ht⟩ := (Int.modEq_iff_dvd.1 h2.symm)
    exact ⟨t, by linarith⟩
  obtain ⟨z0, hz0⟩ := phase_identity M U V Ustar cx cy r s h l hM.ne' hU.ne' hV.ne' hinv
    (by linarith)
  obtain ⟨z1, hz1⟩ := hXs
  obtain ⟨z2, hz2⟩ := hEx
  obtain ⟨z3, hz3⟩ := hEy
  set H : ℤ := M * U * V with hHdef
  have hH : (0 : ℝ) < H := by positivity
  have hHr : ((M : ℝ) * U * V) = (H : ℝ) := by simp [hHdef]
  -- Xs/H = X0/H + e + N with e = (Ex - z2) + (Ey - z3)
  refine ⟨X0 + (z0 + z1 + z2 + z3) * H, ?_, ?_, ?_⟩
  · have : X0 + (z0 + z1 + z2 + z3) * H ≡ X0 [ZMOD M * U] :=
      (Int.modEq_iff_dvd.2 ⟨(z0 + z1 + z2 + z3) * V, by simp [hHdef]; ring⟩).symm
    exact this.trans h1
  · have : s - (X0 + (z0 + z1 + z2 + z3) * H) ≡ s - X0 [ZMOD M * V] :=
      (Int.modEq_iff_dvd.2 ⟨-((z0 + z1 + z2 + z3) * U), by simp [hHdef]; ring⟩).symm
    exact this.trans h2
  · rw [← hh] at hz0
    rw [hHr] at hz1 hz0
    have key : Xs = ((X0 + (z0 + z1 + z2 + z3) * H : ℤ) : ℝ) +
        H * ((Ex M U V Ustar cx r - z2) + (Ey M V Ustar cy - z3)) := by
      have e1 : Xs = H * (Xs / H) := by field_simp
      rw [e1, hz1, hz0]
      push_cast
      field_simp
      ring
    rw [key]
    have : |(H : ℝ) * ((Ex M U V Ustar cx r - z2) + (Ey M V Ustar cy - z3))| ≤ (ρx + ρy) * H := by
      rw [abs_mul, abs_of_pos hH, mul_comm]
      exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hz2 hz3)) hH.le
    rw [show ∀ A B : ℝ, A - (A + B) = -B from fun A B => by ring, abs_neg]
    rw [hHr]; exact this

end B2
