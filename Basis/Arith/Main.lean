import Basis.Arith.Cover2

/-! # The arithmetic covering theorem (basis.md §7 + GAP.md G2), proved. -/

namespace Basis
open Arith

theorem arithCover : ArithCoverProp := by
  intro Δ Pm κ ρ0 τ hτ
  let p : Prm := ⟨Δ, Pm, κ, ρ0, τ, hτ⟩
  refine ⟨p.Φ, fun S hB hΦ => ?_⟩
  let C : Ctx := ⟨p, S, hB, hΦ⟩
  choose tt htt using fun z (i : Fin (S.nch z)) => C.phases z (S.res z i)
  have hrange : ∀ x, (1 - τ (S.cls x)) / S.t x ≤ ((S.P x * N C.build x : ℕ) : ℝ) ∧
      ((S.P x * N C.build x : ℕ) : ℝ) ≤ 1 / S.t x := by
    intro x
    have hv := C.vok_all x
    have ht := hB.t_pos x
    have hP : (0:ℝ) < S.P x := by exact_mod_cast hB.P_pos x
    have hYP : C.Y x * S.P x = 1 / S.t x := by
      show 1 / (S.t x * S.P x) * S.P x = 1 / S.t x
      field_simp
    have h1 : (1 - τ (S.cls x)) * C.Y x ≤ (N C.build x : ℝ) := hv.rlo
    have h2 : (N C.build x : ℝ) ≤ C.Y x := hv.rhi
    push_cast
    constructor
    · calc (1 - τ (S.cls x)) / S.t x = (1 - τ (S.cls x)) * C.Y x * S.P x := by
            rw [mul_assoc, hYP]; ring
        _ ≤ (N C.build x : ℝ) * S.P x := mul_le_mul_of_nonneg_right h1 hP.le
        _ = _ := by ring
    · calc (S.P x : ℝ) * (N C.build x : ℝ) ≤ S.P x * C.Y x := mul_le_mul_of_nonneg_left h2 hP.le
        _ = 1 / S.t x := by rw [mul_comm, hYP]
  refine ⟨fun x => S.P x * N C.build x, fun x i => S.res x i + tt x i * S.P x, hrange, ?_, ?_⟩
  · intro x i
    exact (Int.modEq_iff_dvd.2 ⟨(tt x i : ℤ), by ring⟩).symm
  intro s x y α β hD
  obtain ⟨hy, hlo, hhi, hsl, hsh, hlen, hresx, hresy⟩ := hD
  have hyx : x ∈ S.nbr y := hB.symm _ _ hy
  set M : ℕ := S.M x y with hMdef
  have hMpos : 0 < M := C.M_pos x y
  have hU := C.U_pos x y
  have hV := C.V_pos x y
  set U := C.U x y with hUdef
  set V := C.V x y with hVdef
  have hMU : ((S.P x * N C.build x : ℕ) : ℤ) = M * U := by exact_mod_cast (C.MU x y).symm
  have hMV : ((S.P y * N C.build y : ℕ) : ℤ) = M * V := by exact_mod_cast (C.MV x y).symm
  -- H and its bound
  have hH : (0:ℝ) < M * U * V := by positivity
  have htx := hB.t_pos x
  have hty := hB.t_pos y
  have hMr : (0:ℝ) < M := by exact_mod_cast hMpos
  have hHb : (M : ℝ) * U * V ≤ 1 / (M * S.t x * S.t y) := by
    have e1 : ((M : ℝ) * U) ≤ 1 / S.t x := by
      have := (hrange x).2; rw [show ((S.P x * N C.build x : ℕ) : ℝ) = ((M * U : ℤ) : ℝ) by
        rw [← hMU]; push_cast; rfl] at this; push_cast at this; exact this
    have e2 : ((M : ℝ) * V) ≤ 1 / S.t y := by
      have := (hrange y).2; rw [show ((S.P y * N C.build y : ℕ) : ℝ) = ((M * V : ℤ) : ℝ) by
        rw [← hMV]; push_cast; rfl] at this; push_cast at this; exact this
    have e3 : (M : ℝ) * (M * U * V) ≤ (1 / S.t x) * (1 / S.t y) := by
      calc (M : ℝ) * (M * U * V) = (M * U) * (M * V) := by ring
        _ ≤ _ := mul_le_mul e1 e2 (by positivity) (by positivity)
    rw [le_div_iff₀ (by positivity)]
    calc (M : ℝ) * U * V * (M * S.t x * S.t y) = (M * (M * U * V)) * (S.t x * S.t y) := by ring
      _ ≤ (1 / S.t x) * (1 / S.t y) * (S.t x * S.t y) :=
          mul_le_mul_of_nonneg_right e3 (by positivity)
      _ = 1 := by field_simp
  -- the target point
  set r : ℤ := s % (M : ℤ) with hr
  set θ : ℝ := ((s - r : ℤ) : ℝ) * C.Us x y / (M * V) with hθ
  set H : ℝ := M * U * V with hHdef
  set n0 : ℤ := ⌊α / H - θ⌋ + 1 with hn0
  set Xs : ℝ := H * (n0 + θ) with hXs
  have hXa : α < Xs := by
    have := Int.lt_floor_add_one (α / H - θ)
    rw [hXs, hn0]; push_cast
    have : α / H < (⌊α / H - θ⌋ + 1 + θ) := by linarith
    rw [div_lt_iff₀ hH] at this; linarith
  have hXb : Xs < β := by
    have := Int.floor_le (α / H - θ)
    have h1 : Xs ≤ α + H := by
      rw [hXs, hn0]; push_cast
      have : (⌊α / H - θ⌋ + 1 + θ) ≤ α / H + 1 := by linarith
      calc H * (⌊α / H - θ⌋ + 1 + θ) ≤ H * (α / H + 1) := mul_le_mul_of_nonneg_left this hH.le
        _ = α + H := by field_simp
    have h2 : H ≤ 1 / (M * S.t x * S.t y) := hHb
    have h3 : 1 / ((S.M x y : ℝ) * S.t x * S.t y) < β - α := hlen
    linarith
  -- chunks
  obtain ⟨i, hi1, hi2⟩ := hB.cover x Xs (by linarith) (by linarith)
  obtain ⟨j, hj1, hj2⟩ := hB.cover y (s - Xs) (by linarith) (by linarith)
  have hri : S.res x i ≡ s [ZMOD M] := hresx i (by linarith) (by linarith)
  set cx : ℤ := S.res x i + tt x i * S.P x with hcx
  set cy : ℤ := S.res y j + tt y j * S.P y with hcy
  have hMPx : (M : ℤ) ∣ S.P x := by exact_mod_cast Nat.gcd_dvd_left _ _
  have hMPy : (M : ℤ) ∣ S.P y := by exact_mod_cast Nat.gcd_dvd_right _ _
  have hcxs : cx ≡ s [ZMOD M] :=
    (Int.ModEq.trans (Int.modEq_iff_dvd.2 (by
      rw [hcx, show S.res x i - (S.res x i + ↑(tt x i) * ↑(S.P x)) = -(tt x i * S.P x) by ring]
      exact (dvd_mul_of_dvd_right hMPx _).neg_right)) hri)
  have hcy0 : (M : ℤ) ∣ cy := dvd_add (Int.ModEq.dvd (hresy j).symm |>.trans (by simp))
    (dvd_mul_of_dvd_right hMPy _)
  have hrx : cx % (M : ℤ) = r := hcxs
  have hres : (M : ℤ) ∣ s - cx - cy := by
    have := (Int.ModEq.dvd hcxs)
    rw [show s - cx - cy = (s - cx) - cy by ring]
    exact dvd_sub this hcy0
  -- phase errors
  have hρx := C.rho_pos (S.cls x)
  have hρy := C.rho_pos (S.cls y)
  have hEx : ∃ z : ℤ, |B2.Ex M U V (C.Us x y) cx r - z| ≤ C.p.ρ (S.cls x) := by
    obtain ⟨k, hk⟩ := htt x i y hy
    refine ⟨k, ?_⟩
    have hL : C.LeftMode x y := hresy
    unfold Ctx.F at hk; rw [if_pos hL] at hk
    unfold Ctx.Lph at hk; rw [hrx] at hk; exact hk
  have hEy : ∃ z : ℤ, |B2.Ey M V (C.Us x y) cy - z| ≤ C.p.ρ (S.cls y) := by
    obtain ⟨k, hk⟩ := htt y j x hyx
    have eR : C.Rph y x cy = B2.Ey M V (C.Us x y) cy := by
      unfold Ctx.Rph; rw [← C.V_eq_U x y, ← C.M_comm x y]
    by_cases hL : C.LeftMode y x
    · unfold Ctx.F at hk; rw [if_pos hL] at hk
      obtain ⟨k', hk'⟩ := C.sum_int hyx (c := cy) (by rw [← C.M_comm x y]; exact hcy0)
      refine ⟨k' - k, ?_⟩
      rw [← eR, show C.Rph y x cy = k' - C.Lph y x cy by linarith]
      rw [show (k' : ℝ) - C.Lph y x cy - ((k' - k : ℤ) : ℝ) = -(C.Lph y x cy - k) by push_cast; ring,
        abs_neg]
      exact hk
    · unfold Ctx.F at hk; rw [if_neg hL] at hk
      exact ⟨k, eR ▸ hk⟩
  obtain ⟨X, hX1, hX2, hX3⟩ := B2.cover_step M U V (C.Us x y) cx cy r s (by exact_mod_cast hMpos)
    (by exact_mod_cast hU) (by exact_mod_cast hV) (C.Us_spec hy) hres Xs _ _
    ⟨n0, by rw [hXs, hHdef, hθ]; push_cast; field_simp; ring⟩ hEx hEy
  -- the slack
  have hcls := C.cls_nbr hy
  have hsum_x : C.p.ρ (S.cls x) + C.p.ρ (S.cls y) ≤ ρ0 (S.cls x) := by
    have := C.rho_le (i := S.cls x) (j := S.cls x) (by omega) (by omega)
    have := C.rho_le (i := S.cls y) (j := S.cls x) hcls.1 hcls.2
    change _ ≤ p.ρ0 (S.cls x) / 2 at *; linarith
  have hsum_y : C.p.ρ (S.cls x) + C.p.ρ (S.cls y) ≤ ρ0 (S.cls y) := by
    have := C.rho_le (i := S.cls y) (j := S.cls y) (by omega) (by omega)
    have := C.rho_le (i := S.cls x) (j := S.cls y) hcls.2 hcls.1
    change _ ≤ p.ρ0 (S.cls y) / 2 at *; linarith
  have hrhox := hB.rho x y hy
  have hrhoy := hB.rho y x hyx
  rw [← C.M_comm x y] at hrhoy
  have hden : (0:ℝ) < M * S.t x * S.t y := by positivity
  have hslack_x : (C.p.ρ (S.cls x) + C.p.ρ (S.cls y)) * H ≤ S.ext x := by
    calc (C.p.ρ (S.cls x) + C.p.ρ (S.cls y)) * H ≤ ρ0 (S.cls x) * (1 / (M * S.t x * S.t y)) :=
          mul_le_mul hsum_x hHb hH.le (le_trans (by positivity) hsum_x)
      _ ≤ S.ext x := by
          rw [mul_one_div, div_le_iff₀ hden]; linarith
  have hslack_y : (C.p.ρ (S.cls x) + C.p.ρ (S.cls y)) * H ≤ S.ext y := by
    calc (C.p.ρ (S.cls x) + C.p.ρ (S.cls y)) * H ≤ ρ0 (S.cls y) * (1 / (M * S.t x * S.t y)) :=
          mul_le_mul hsum_y hHb hH.le (le_trans (by positivity) hsum_y)
      _ ≤ S.ext y := by
          rw [mul_one_div, div_le_iff₀ hden]; nlinarith
  have hX3' : |(X:ℝ) - Xs| ≤ (C.p.ρ (S.cls x) + C.p.ρ (S.cls y)) * H := by
    rw [hHdef]; push_cast at hX3; exact hX3
  have hXabs := abs_le.1 hX3'
  refine ⟨X, i, j, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hMU]; exact hX1
  · linarith [hXabs.1, hslack_x]
  · linarith [hXabs.2, hslack_x]
  · rw [hMV]; exact hX2
  · push_cast; linarith [hXabs.2, hslack_y]
  · push_cast; linarith [hXabs.1, hslack_y]

end Basis
