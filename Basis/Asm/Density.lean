import Basis.Asm.Density8

/-! # Lemma 3.8 (assembly stage C): `theorem density : DensityProp` (b2 helper).

Proof (proof.md Lemma 3.8, with the repaired constant of GAP.md G1): for `s ∈ D_n`,
`Gd = ½ Σ_{(k,l) ∈ pairs n I} As` (eligible pairs only live on `pairs`), and
`As → Bs` (non-edges, parent test, sum interval outside `D_n`: `e1_bound`),
`Bs → Cs` (RL convolution property of layer `i`: `e2_bound`),
`Cs → ψk * ψk` (fresh grids / cdf integration by parts / layer `i-1`: `e3_bound`),
`½ Σ ψk * ψk → 1` (`psi_window`, from `psi_conv`). Files `Density1`–`Density8`. -/

namespace Basis
open MeasureTheory Set Classical Dens

theorem density : DensityProp := by
  refine ⟨40, fun hRL p b hD i n hn => ?_⟩
  set I := p.I i with hI
  have hi0 := hD.i0
  have hI100 : 100 ≤ I := by simp only [hI, Par.I]; omega
  obtain ⟨hn1, hn2⟩ := hn
  have hIn : I ≤ n := by omega
  have hNn : n < b (i+1) + 30 * (p.I i + 1) := by omega
  have win : ∀ q ∈ pairs n I, inΛ p b i q.1 ∧ inΛ p b i q.2 ∧ q.1 ≤ q.2 + I ∧
      q.2 ≤ q.1 + I ∧ q.1 ≤ n ∧ q.2 ≤ n := by
    intro q hq
    rw [mem_pairs] at hq
    unfold inΛ
    simp only [hI, Par.I] at hq hn1 hn2 ⊢
    rcases le_total q.1 q.2 with h | h
    · rw [max_eq_right h] at hq; omega
    · rw [max_eq_left h] at hq; omega
  have hξi := hD.ξpos i
  have hξj := hD.ξpos (i - 1)
  have hT : (0:ℝ) < 3 ^ n := by positivity
  have hS := one_le_sqrt3_pow I
  have main := assemble (P := pairs n I) (n := n) (A := fun q => As hRL p b i n q.1 q.2)
    (B := fun q => Bs hRL p b i q.1 q.2) (C := fun q => Cs hRL p b i q.1 q.2)
    (Ψ := fun q => cv (ψk q.1) (ψk q.2)) (G := Gd hRL p b i n)
    (fun q => As_int i n q.1 q.2) (fun q => Bs_int i q.1 q.2) (fun q => Cs_int i q.1 q.2)
    (fun q => cv_continuous_int (psik_nice _).1 (psik_nice _).1)
    (fun s => Gd_eq hD i n hNn s)
    (e1 := (p.ξ i + p.ξ (i - 1)) * 3 ^ n) (e2 := p.ξ i * 3 ^ n)
    (e3 := 13 * (p.ξ i + p.ξ (i - 1)) * √3 ^ I * 3 ^ n) (e4 := 3 * (√3)⁻¹ ^ I)
    (fun q hq => by
      obtain ⟨-, -, h1, h2, h3, h4⟩ := win q hq
      exact (e1_bound hD i n q.1 q.2 (by omega) (by omega)).trans
        (mul_le_mul_of_nonneg_left (sqrt_kl_le h3 h4) (by positivity)))
    (fun q hq => by
      obtain ⟨-, -, h1, h2, h3, h4⟩ := win q hq
      exact (e2_bound hD i n q.1 q.2 (by omega) (by omega)).trans
        (mul_le_mul_of_nonneg_left (sqrt_kl_le h3 h4) hξi.le))
    (fun q hq => by
      obtain ⟨h5, h6, h1, h2, h3, h4⟩ := win q hq
      exact e3_bound hD i n q.1 q.2 h5 h6 h1 h2 h3 h4)
    (fun s hs => psi_window (by omega) hIn hs.1 hs.2)
  refine main.trans ?_
  set X := p.ξ i + p.ξ (i - 1) with hX
  set S := √3 ^ I
  set T := (3:ℝ) ^ n
  set t := (√3)⁻¹ ^ I
  have hX0 : 0 < X := by positivity
  have ht0 : 0 ≤ t := by positivity
  have hc : ((pairs n I).card : ℝ) ≤ 4 * I + 8 := by exact_mod_cast pairs_card n I
  have hI' : (100:ℝ) ≤ I := by exact_mod_cast hI100
  have hXST : 0 ≤ X * S * T := by positivity
  have hE : X * T + p.ξ i * T + 13 * X * S * T ≤ 15 * (X * S * T) := by
    have a1 : X * T ≤ X * S * T := by nlinarith
    have a2 : p.ξ i * T ≤ X * T := by nlinarith
    nlinarith
  have hE0 : 0 ≤ X * T + p.ξ i * T + 13 * X * S * T := by positivity
  calc ((pairs n I).card : ℝ) * (X * T + p.ξ i * T + 13 * X * S * T) / 2 + 2 * T * (3 * t)
      ≤ (4 * I + 8) * (15 * (X * S * T)) / 2 + 2 * T * (3 * t) := by
        gcongr
    _ ≤ 40 * (t + I * S * X) * T := by nlinarith

end Basis
