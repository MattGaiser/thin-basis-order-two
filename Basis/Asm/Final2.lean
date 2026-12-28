import Basis.Asm.Final1
import Basis.Asm.Mass

/-! # Final assembly, part 2 (b1): the count of the point set (BLUEPRINT E4). -/

namespace Basis
open Classical

namespace CovSys
variable {S : CovSys}

lemma Chunked.vertex_dens (h : S.Chunked) (x : ℕ) (a : ℕ) (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (ht : 0 < S.t x) (ha : (1 - τ) / S.t x ≤ a) (he : 0 ≤ S.ext x) (z : ℝ) :
    ∑ i : Fin (S.nch x), max 0 (min (S.chhi x i + S.ext x) z - (S.chlo x i - S.ext x)) / a ≤
      S.t x / (1 - τ) * (max 0 (min (S.hi x) z - S.lo x) + S.nch x * (2 * S.ext x)) := by
  have h1τ : 0 < 1 - τ := by linarith
  have hapos : (0:ℝ) < a := lt_of_lt_of_le (by positivity) ha
  have hinv : 1 / (a:ℝ) ≤ S.t x / (1 - τ) := by
    rw [div_le_div_iff₀ hapos h1τ, one_mul]
    rw [div_le_iff₀ ht] at ha; linarith
  rw [← h.chunk_sum x z]
  have hterm : ∀ i : Fin (S.nch x), max 0 (min (S.chhi x i + S.ext x) z - (S.chlo x i - S.ext x)) ≤
      max 0 (min (S.chhi x i) z - S.chlo x i) + 2 * S.ext x := by
    intro i
    have : min (S.chhi x i + S.ext x) z ≤ min (S.chhi x i) z + S.ext x := by
      simp only [min_def]; split_ifs <;> linarith
    have := le_max_right 0 (min (S.chhi x i) z - S.chlo x i)
    apply max_le (by positivity); linarith
  calc ∑ i : Fin (S.nch x), max 0 (min (S.chhi x i + S.ext x) z - (S.chlo x i - S.ext x)) / a
      ≤ ∑ i : Fin (S.nch x), (max 0 (min (S.chhi x i) z - S.chlo x i) + 2 * S.ext x) *
          (S.t x / (1 - τ)) := by
        apply Finset.sum_le_sum; intro i _
        rw [div_eq_mul_one_div]
        exact mul_le_mul (hterm i) hinv (by positivity) (by positivity)
    _ = _ := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring

end CovSys

lemma Ψk_le (k : ℕ) (c : ℝ) : 0 ≤ Ψk k c ∧ Ψk k c ≤ 2 * √3 ^ k := by
  unfold Ψk
  have h0 : (0:ℝ) < 3 ^ k := by positivity
  have hm1 : (3:ℝ) ^ k ≤ max (3 ^ k) (min c (3 ^ (k + 1))) := le_max_left _ _
  have hm2 : max ((3:ℝ) ^ k) (min c (3 ^ (k + 1))) ≤ 3 ^ (k + 1) :=
    max_le (pow_le_pow_right₀ (by norm_num) (by omega)) (min_le_right _ _)
  have s1 := Real.sqrt_le_sqrt hm1
  have s2 := Real.sqrt_le_sqrt hm2
  have e1 : √((3:ℝ) ^ (k + 1)) = √3 * √3 ^ k := by
    rw [pow_succ, Real.sqrt_mul (by positivity), sqrt_pow3, mul_comm]
  have h8 : √(8 / Real.pi) ≤ 2 := by
    rw [show (2:ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ Real.pi_pos]; nlinarith [Real.pi_gt_three]
  have h3 : √(3:ℝ) ≤ 2 := by
    rw [show (2:ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs : (0:ℝ) < √3 ^ k := by positivity
  rw [sqrt_pow3] at s1 ⊢
  constructor
  · exact mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  · rw [e1] at s2
    have : √(max ((3:ℝ) ^ k) (min c (3 ^ (k + 1)))) - √3 ^ k ≤ √3 ^ k := by nlinarith
    calc _ ≤ 2 * (√(max ((3:ℝ) ^ k) (min c (3 ^ (k + 1)))) - √3 ^ k) :=
          mul_le_mul_of_nonneg_right h8 (by linarith)
      _ ≤ 2 * √3 ^ k := by linarith

section Layer
open Asg
variable {hRL : RLProp} {p : Par} {b : ℕ → ℕ} {γ : ℕ → ℝ} {tD : ℝ} {sp : ℕ → ℕ → ℕ → ℕ}

/-- the per-layer density error -/
noncomputable def Dl (hRL : RLProp) (p : Par) (sp : ℕ → ℕ → ℕ → ℕ) (γ τ : ℕ → ℝ) (c : ℕ) : ℝ :=
  let κ := (1 + 8 / (p.I c : ℝ)) / (1 - τ c)
  2 * (κ - 1) + 3 * κ * (p.ξ c + p.ξ (c - 1)) +
    2 * (cst hRL p c).V * chiB hRL p sp c * γ c * κ * |(cst hRL p c).H|

theorem layer_dens (hD : DensHyp hRL p b) (S : CovSys) (hDesc : Desc hRL p b γ tD S)
    (hnch : ∀ x, S.nch x ≤ chiB hRL p sp (S.cls x)) (τ : ℕ → ℝ) (hτ : ∀ j, 0 < τ j ∧ τ j < 1)
    (hγ : ∀ j, 0 ≤ γ j) (a : ℕ → ℕ) (ha : ∀ x, (1 - τ (S.cls x)) / S.t x ≤ a x)
    (c k : ℕ) (hk : inΛ p b c k) (hnB : ¬ inB p b c k) (z : ℝ) :
    ∑ a' : Fin ((lay hRL p b c).o.nOut k), ∑ i : Fin (S.nch (enc c k a')),
      max 0 (min (S.chhi (enc c k a') i + S.ext (enc c k a')) z -
        (S.chlo (enc c k a') i - S.ext (enc c k a'))) / a (enc c k a') ≤
      Ψk k z + Dl hRL p sp γ τ c * √3 ^ k := by
  have hch : S.Chunked := ⟨hDesc.nch_pos, hDesc.first, hDesc.last, hDesc.next, hDesc.lt⟩
  set κ := (1 + 8 / (p.I c : ℝ)) / (1 - τ c) with hκ
  obtain ⟨hτ0, hτ1⟩ := hτ c
  have h1τ : 0 < 1 - τ c := by linarith
  have hI : (0:ℝ) < p.I c := by have := hD.i0; unfold Par.I; positivity
  have hκ1 : 1 ≤ κ := by
    rw [hκ, le_div_iff₀ h1τ]; have : 0 ≤ 8 / (p.I c : ℝ) := by positivity
    linarith
  have hs : (0:ℝ) < √3 ^ k := by positivity
  set o := (lay hRL p b c).o
  have hS := (Dens.layOK hD c).spec
  set Vc := (cst hRL p c).V
  set Hc := (cst hRL p c).H
  set Ch := chiB hRL p sp c
  -- per-vertex bound
  have hv : ∀ a' : Fin (o.nOut k), ∑ i : Fin (S.nch (enc c k a')),
      max 0 (min (S.chhi (enc c k a') i + S.ext (enc c k a')) z -
        (S.chlo (enc c k a') i - S.ext (enc c k a'))) / a (enc c k a') ≤
      κ * (o.out k a').cdf z + 2 * Ch * γ c * κ * |Hc| * √3 ^ k := by
    intro a'
    obtain ⟨elo, ehi, et, eext, ecls⟩ := hDesc.fin c k a' a'.2 hnB
    have hok := Dens.out_ok hD c k a'
    have hht := (hS.ht k a').2
    have htx : 0 < S.t (enc c k a') := by
      rw [et]; have := hok.2.2.2; positivity
    have := hch.vertex_dens (enc c k a') (a (enc c k a')) (τ c) hτ0 hτ1 htx
      (by have := ha (enc c k a'); rwa [ecls] at this) (by rw [eext]; have := hγ c; positivity) z
    refine this.trans ?_
    rw [elo, ehi, et, eext]
    have hnc : (S.nch (enc c k a') : ℝ) ≤ Ch := by
      have := hnch (enc c k a'); rw [ecls] at this; exact_mod_cast this
    have hcdf : (o.out k a').ht * max 0 (min (o.out k a').hi z - (o.out k a').lo) = (o.out k a').cdf z := rfl
    set d := (o.out k a').ht
    have hd0 : 0 < d := hok.2.2.2
    have hd3 : d * 3 ^ k ≤ |Hc| * √3 ^ k := by
      have e : (3:ℝ) ^ k = √3 ^ k * √3 ^ k := by rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
      rw [e, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hht.trans (le_abs_self _)) hs.le
    have hfac : (1 + 8 / (p.I c : ℝ)) * d / (1 - τ c) = κ * d := by rw [hκ]; ring
    rw [hfac]
    have hγc := hγ c
    have : κ * d * ((S.nch (enc c k a') : ℝ) * (2 * (γ c * 3 ^ k))) ≤ 2 * Ch * γ c * κ * |Hc| * √3 ^ k := by
      have h1 : κ * d * ((S.nch (enc c k a') : ℝ) * (2 * (γ c * 3 ^ k))) =
          2 * (S.nch (enc c k a') : ℝ) * γ c * κ * (d * 3 ^ k) := by ring
      rw [h1]
      have h2 : 0 ≤ 2 * γ c * κ := by positivity
      calc 2 * (S.nch (enc c k a') : ℝ) * γ c * κ * (d * 3 ^ k) ≤
            2 * Ch * γ c * κ * (|Hc| * √3 ^ k) := by
            have := mul_le_mul hnc hd3 (by positivity) (by positivity)
            nlinarith
        _ = _ := by ring
    rw [mul_add, ← hcdf, ← mul_assoc]
    linarith
  -- sum over vertices
  have hcard : (o.nOut k : ℝ) ≤ Vc := by exact_mod_cast hS.card k
  have hfin := Dens.final_cdf hD c k hk z
  have hΨ := Ψk_le k z
  calc _ ≤ ∑ a' : Fin (o.nOut k), (κ * (o.out k a').cdf z + 2 * Ch * γ c * κ * |Hc| * √3 ^ k) :=
        Finset.sum_le_sum fun a' _ => hv a'
    _ = κ * ∑ a', (o.out k a').cdf z + (o.nOut k : ℝ) * (2 * Ch * γ c * κ * |Hc| * √3 ^ k) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
    _ ≤ κ * (Ψk k z + 3 * (p.ξ c + p.ξ (c - 1)) * √3 ^ k) +
          Vc * (2 * Ch * γ c * κ * |Hc| * √3 ^ k) := by
        gcongr
        · linarith [(abs_le.1 hfin).2]
        · have := hγ c; positivity
    _ ≤ _ := by
        unfold Dl
        simp only []
        have : κ * Ψk k z ≤ Ψk k z + (κ - 1) * (2 * √3 ^ k) := by nlinarith [hΨ.1, hΨ.2]
        rw [← hκ]
        nlinarith

end Layer

section Count
open Asg
variable {hRL : RLProp} {p : Par} {b : ℕ → ℕ} {γ : ℕ → ℝ} {tD : ℝ} {sp : ℕ → ℕ → ℕ → ℕ}

lemma b_mono' (hD : DensHyp hRL p b) {i j : ℕ} (h : i ≤ j) : b i ≤ b j := by
  induction j with
  | zero => rw [Nat.le_zero.1 h]
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le h with h | h
    · have := hD.gap j; have := ih (by omega); omega
    · rw [h]

lemma b_ge (hD : DensHyp hRL p b) (i : ℕ) : i ≤ b i := by
  induction i with
  | zero => omega
  | succ i ih => have := hD.gap i; omega

lemma last_unique (hD : DensHyp hRL p b) {c c' k : ℕ} (h1 : inΛ p b c k) (h2 : ¬ inB p b c k)
    (h1' : inΛ p b c' k) (h2' : ¬ inB p b c' k) : c = c' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := b_mono' hD (show c + 1 ≤ c' by omega)
    unfold inΛ at h1 h1'; unfold inB at h2; omega
  · have := b_mono' hD (show c' + 1 ≤ c by omega)
    unfold inΛ at h1 h1'; unfold inB at h2'; omega

lemma inΛ_of_out (hD : DensHyp hRL p b) {c k : ℕ} (x : Fin ((lay hRL p b c).o.nOut k)) :
    inΛ p b c k := by
  have hL := Dens.layOK hD c
  have a := (lay hRL p b c).o.par k x
  by_contra hn
  unfold inΛ at hn
  have := hL.supp k (by omega)
  exact absurd a.2 (by omega)

lemma qual_ge (hD : DensHyp hRL p b) {c k c₀ : ℕ} (hk : b c₀ ≤ k) (h1 : inΛ p b c k)
    (h2 : ¬ inB p b c k) : c₀ ≤ c := by
  by_contra h
  have := b_mono' hD (show c + 1 ≤ c₀ by omega)
  unfold inΛ at h1; unfold inB at h2; omega

end Count

end Basis
