import Basis.Asm.Final4
import Basis.Asm.Density

/-! # Final assembly, part 5 (b1): choice of the remaining parameters; Theorem C. -/

namespace Basis
open Classical Filter Topology Real
open Asg

lemma sq_le_three_pow (k : ℕ) : k ^ 2 ≤ 3 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases Nat.lt_or_ge k 3 with h | h
    · interval_cases k <;> norm_num
    · have : 2 * k + 1 ≤ k ^ 2 := by rw [sq]; nlinarith
      calc (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
        _ ≤ 2 * k ^ 2 := by omega
        _ ≤ 2 * 3 ^ k := by omega
        _ ≤ 3 ^ (k + 1) := by rw [pow_succ]; omega

lemma nat_le_sqrt3_pow (k : ℕ) : (k : ℝ) ≤ √3 ^ k := by
  rw [← sqrt_pow3]
  rw [show (k : ℝ) = √((k : ℝ) ^ 2) by rw [Real.sqrt_sq (Nat.cast_nonneg _)]]
  apply Real.sqrt_le_sqrt
  exact_mod_cast sq_le_three_pow k

lemma sqrt3_pow_mono {k l : ℕ} (h : k ≤ l) : (√3 : ℝ) ^ k ≤ √3 ^ l :=
  pow_le_pow_right₀ (Real.one_le_sqrt.2 (by norm_num)) h

/-- recursive choice of the layer starts -/
def bRec (θ : ℕ → ℕ) (gap : ℕ → ℕ) : ℕ → ℕ
  | 0 => max 10 (θ 0)
  | i + 1 => max (bRec θ gap i + gap i) (θ (i + 1))

lemma bRec_gap (θ gap : ℕ → ℕ) (i : ℕ) : bRec θ gap i + gap i ≤ bRec θ gap (i + 1) := le_max_left _ _
lemma bRec_θ (θ gap : ℕ → ℕ) (i : ℕ) : θ i ≤ bRec θ gap i := by
  cases i with
  | zero => exact le_max_right _ _
  | succ i => exact le_max_right _ _
lemma bRec_0 (θ gap : ℕ → ℕ) : 10 ≤ bRec θ gap 0 := le_max_left _ _

/-- `Dl → 0` for the explicit choices of `τ` and `γ`. -/
lemma Dl_small (hRL : RLProp) (p : Par) (sp : ℕ → ℕ → ℕ → ℕ) (hi0 : p.i0 = 100)
    (hξ : ∀ c, 0 < p.ξ c ∧ p.ξ c ≤ 1 / ((c:ℝ) + 2)) :
    ∀ η > 0, ∀ᶠ c in atTop, Dl hRL p sp
      (fun c => 1 / (((c:ℝ) + 1) * (2 * (cst hRL p c).V * chiB hRL p sp c *
        (|(cst hRL p c).H| + 1) + 2)))
      (fun c => 1 / ((c:ℝ) + 2)) c ≤ η := by
  intro η hη
  obtain ⟨N, hN⟩ := exists_nat_gt (57 / η)
  filter_upwards [eventually_ge_atTop N] with c hc
  have hc1 : (0:ℝ) < c + 1 := by positivity
  have hI : (p.I c : ℝ) = c + 100 := by unfold Par.I; rw [hi0]; push_cast; ring
  set τ := 1 / ((c:ℝ) + 2)
  have hτ : τ ≤ 1 / 2 := by
    simp only [τ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [(Nat.cast_nonneg c : (0:ℝ) ≤ c)]
  have hτ0 : 0 < τ := by positivity
  have hτc : τ ≤ 1 / ((c:ℝ) + 1) := by
    simp only [τ]; exact one_div_le_one_div_of_le hc1 (by linarith)
  have h8 : 8 / (p.I c : ℝ) ≤ 8 / ((c:ℝ) + 1) := by
    rw [hI]; exact div_le_div_of_nonneg_left (by norm_num) hc1 (by linarith)
  have h8' : 8 / (p.I c : ℝ) ≤ 8 / 100 := by
    rw [hI]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [(Nat.cast_nonneg c : (0:ℝ) ≤ c)])
  have h8p : 0 ≤ 8 / (p.I c : ℝ) := by rw [hI]; positivity
  set κ := (1 + 8 / (p.I c : ℝ)) / (1 - τ)
  have h1τ : 0 < 1 - τ := by linarith
  have hκ3 : κ ≤ 3 := by simp only [κ]; rw [div_le_iff₀ h1τ]; linarith
  have hκ1 : κ - 1 ≤ 18 / ((c:ℝ) + 1) := by
    have e : κ - 1 = (8 / (p.I c : ℝ) + τ) / (1 - τ) := by simp only [κ]; field_simp; ring
    rw [e, div_le_iff₀ h1τ]
    have : 18 / ((c:ℝ) + 1) * (1 - τ) ≥ 9 / ((c:ℝ) + 1) := by
      rw [ge_iff_le, div_mul_eq_mul_div, div_le_div_iff₀ hc1 hc1]; nlinarith
    have : 8 / ((c:ℝ) + 1) + 1 / ((c:ℝ) + 1) = 9 / ((c:ℝ) + 1) := by ring
    linarith
  have hκ0 : 0 ≤ κ := by simp only [κ]; positivity
  have hξc : p.ξ c ≤ 1 / ((c:ℝ) + 1) :=
    (hξ c).2.trans (one_div_le_one_div_of_le hc1 (by linarith))
  have hξc' : p.ξ (c - 1) ≤ 1 / ((c:ℝ) + 1) := by
    refine (hξ (c - 1)).2.trans ?_
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0; norm_num
    · apply one_div_le_one_div_of_le (by positivity)
      have : ((c - 1 : ℕ) : ℝ) = c - 1 := by rw [Nat.cast_sub h0]; simp
      rw [this]; linarith
  set A := 2 * ((cst hRL p c).V : ℝ) * chiB hRL p sp c * (|(cst hRL p c).H| + 1)
  have hA : 0 ≤ A := by positivity
  have hγt : 2 * ((cst hRL p c).V : ℝ) * chiB hRL p sp c *
      (1 / (((c:ℝ) + 1) * (A + 2))) * κ * |(cst hRL p c).H| ≤ 3 / ((c:ℝ) + 1) := by
    have hH : |(cst hRL p c).H| ≤ |(cst hRL p c).H| + 1 := by linarith
    have e1 : 2 * ((cst hRL p c).V : ℝ) * chiB hRL p sp c *
        (1 / (((c:ℝ) + 1) * (A + 2))) * κ * |(cst hRL p c).H| =
        κ * (2 * ((cst hRL p c).V : ℝ) * chiB hRL p sp c * |(cst hRL p c).H|) / (((c:ℝ) + 1) * (A + 2)) := by
      field_simp
    rw [e1, div_le_div_iff₀ (by positivity) hc1]
    have h2 : 2 * ((cst hRL p c).V : ℝ) * chiB hRL p sp c * |(cst hRL p c).H| ≤ A := by
      simp only [A]; have : (0:ℝ) ≤ 2 * ((cst hRL p c).V : ℝ) * chiB hRL p sp c := by positivity
      nlinarith
    have h3 : κ * (2 * ((cst hRL p c).V : ℝ) * chiB hRL p sp c * |(cst hRL p c).H|) ≤ 3 * (A + 2) := by
      have : 0 ≤ 2 * ((cst hRL p c).V : ℝ) * chiB hRL p sp c * |(cst hRL p c).H| := by positivity
      nlinarith
    nlinarith
  have hbound : Dl hRL p sp (fun c => 1 / (((c:ℝ) + 1) * (2 * (cst hRL p c).V * chiB hRL p sp c *
        (|(cst hRL p c).H| + 1) + 2))) (fun c => 1 / ((c:ℝ) + 2)) c ≤ 57 / ((c:ℝ) + 1) := by
    unfold Dl
    simp only []
    have hx : 3 * κ * (p.ξ c + p.ξ (c - 1)) ≤ 18 / ((c:ℝ) + 1) := by
      have : p.ξ c + p.ξ (c - 1) ≤ 2 / ((c:ℝ) + 1) := by
        have : 1 / ((c:ℝ) + 1) + 1 / ((c:ℝ) + 1) = 2 / ((c:ℝ) + 1) := by ring
        linarith
      have h0 : 0 ≤ p.ξ c + p.ξ (c - 1) := by linarith [(hξ c).1, (hξ (c-1)).1]
      calc 3 * κ * (p.ξ c + p.ξ (c - 1)) ≤ 3 * 3 * (2 / ((c:ℝ) + 1)) := by gcongr
        _ = 18 / ((c:ℝ) + 1) := by ring
    have e : (57:ℝ) / ((c:ℝ) + 1) = 2 * (18 / ((c:ℝ) + 1)) + 18 / ((c:ℝ) + 1) + 3 / ((c:ℝ) + 1) := by ring
    rw [e]
    linarith
  refine hbound.trans ?_
  rw [div_le_iff₀ hc1]
  have : (N:ℝ) ≤ c := by exact_mod_cast hc
  rw [div_lt_iff₀ hη] at hN
  nlinarith

lemma rpow_aux (I : ℕ) : (√3 : ℝ) ^ I * ((√3)⁻¹) ^ (3 * I) ≤ 1 := by
  have h3 : (0:ℝ) < √3 := by positivity
  have e : (√3 : ℝ) ^ I * ((√3)⁻¹) ^ (3 * I) = (((√3)⁻¹) ^ I) ^ 2 := by
    rw [show 3 * I = I + 2 * I by ring, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ h3.ne',
      one_pow, one_mul, pow_mul, ← pow_mul, ← pow_mul, mul_comm]
  rw [e]
  have : ((√3 : ℝ)⁻¹) ^ I ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num)))
  have : 0 ≤ ((√3 : ℝ)⁻¹) ^ I := by positivity
  nlinarith

lemma CntΛ_small (hRL : RLProp) (p : Par) (sp : ℕ → ℕ → ℕ → ℕ) (hi0 : p.i0 = 100) (C1 : ℝ)
    (hξpos : ∀ i, 0 < p.ξ i)
    (hξ1 : ∀ i, p.ξ i ≤ ((√3)⁻¹) ^ (3 * p.I i) / ((p.I i : ℝ) + 1) ^ 4)
    (hξ2 : ∀ i, p.ξ (i+1) * (DC hRL p sp i + 1) ≤ 1 / ((p.I i : ℝ) + 1) ^ 4)
    (hDC : ∀ i, 0 ≤ DC hRL p sp i) :
    ∀ η > 0, ∀ᶠ i in atTop, Cnt hRL p sp (fun i => C1 * ((√3)⁻¹ ^ p.I i + p.I i * √3 ^ p.I i *
      (p.ξ i + p.ξ (i - 1)))) i / Λ hRL p sp i ≤ η := by
  intro η hη
  have hI : ∀ i, (p.I i : ℝ) = i + 100 := fun i => by unfold Par.I; rw [hi0]; push_cast; ring
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 1 (r := √3)
    (by rw [show (1:ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have hlim2 : Tendsto (fun i : ℕ => ((p.I i : ℕ) : ℝ) / √3 ^ p.I i) atTop (𝓝 0) := by
    refine (hlim.comp (tendsto_add_atTop_nat p.i0)).congr ?_
    intro i; simp only [Function.comp, pow_one]; rfl
  set M := 2 * |C1|
  have hev := (tendsto_order.1 hlim2).2 (η / (2 * (M + 1))) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * M * 28 + 4) * 2 / η)
  filter_upwards [hev, eventually_ge_atTop N] with i hi1 hi2
  set I := p.I i with hIdef
  have hIr : (I : ℝ) = i + 100 := hI i
  have hI1 : (1:ℝ) ≤ I := by rw [hIr]; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
  have hIpos : (0:ℝ) < I := by linarith
  have hΛ : (0:ℝ) < Λ hRL p sp i := by unfold Λ; positivity
  have hr : (0:ℝ) < √3 ^ I := by positivity
  -- the three error terms
  have t1 : (I : ℝ) * (I * √3 ^ I * p.ξ i) ≤ 1 / I := by
    have h := hξ1 i
    have := rpow_aux I
    have h2 : (I : ℝ) * (I * √3 ^ I * p.ξ i) ≤ I * I * (√3 ^ I * ((√3)⁻¹) ^ (3 * I)) / ((I:ℝ) + 1) ^ 4 := by
      rw [show (I : ℝ) * (I * √3 ^ I * p.ξ i) = I * I * √3 ^ I * p.ξ i by ring]
      calc (I : ℝ) * I * √3 ^ I * p.ξ i ≤ I * I * √3 ^ I * (((√3)⁻¹) ^ (3 * I) / ((I:ℝ) + 1) ^ 4) :=
            mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by ring
    refine h2.trans ?_
    rw [div_le_div_iff₀ (by positivity) hIpos]
    have : (I:ℝ) * I * (√3 ^ I * ((√3)⁻¹) ^ (3 * I)) * I ≤ I * I * 1 * I := by gcongr
    nlinarith [hI1]
  have t2 : (I : ℝ) * (I * √3 ^ I * p.ξ (i - 1)) ≤ 27 / I := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      have := t1; simp only [Nat.zero_sub] at *
      exact this.trans (div_le_div_of_nonneg_right (by norm_num) hIpos.le)
    · have hII : p.I (i - 1) + 1 = I := by unfold Par.I at *; simp only [I, Par.I]; omega
      have h := hξ1 (i - 1)
      have hI' : ((p.I (i - 1) : ℕ) : ℝ) + 1 = I := by exact_mod_cast hII
      rw [hI'] at h
      have e3 : ((√3 : ℝ)⁻¹) ^ (3 * p.I (i - 1)) = ((√3)⁻¹) ^ (3 * I) * √3 ^ 3 := by
        rw [← hII, show 3 * (p.I (i - 1) + 1) = 3 * p.I (i - 1) + 3 by ring, pow_add, mul_assoc,
          ← mul_pow, inv_mul_cancel₀ (by positivity : (√3 : ℝ) ≠ 0), one_pow, mul_one]
      rw [e3] at h
      have h33 : (√3 : ℝ) ^ 3 ≤ 27 := by
        have : √(3:ℝ) ≤ 3 := by
          rw [show (3:ℝ) = √(3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by norm_num)
        have : (√3 : ℝ) ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (by positivity) this 3
        linarith
      have := rpow_aux I
      calc (I : ℝ) * (I * √3 ^ I * p.ξ (i - 1)) ≤ I * (I * √3 ^ I *
            (((√3)⁻¹) ^ (3 * I) * √3 ^ 3 / (I:ℝ) ^ 4)) := by gcongr
        _ = (√3 ^ I * ((√3)⁻¹) ^ (3 * I)) * √3 ^ 3 / I ^ 2 := by field_simp
        _ ≤ 1 * 27 / I ^ 2 := by gcongr
        _ ≤ 27 / I := by
            rw [one_mul]; apply div_le_div_of_nonneg_left (by norm_num) hIpos
            nlinarith
  have t3 : 4 * (I : ℝ) * DC hRL p sp i * p.ξ (i+1) ≤ 4 / I := by
    have h := hξ2 i
    have h0 : 0 ≤ p.ξ (i+1) := (hξpos _).le
    have : DC hRL p sp i * p.ξ (i+1) ≤ 1 / ((I : ℝ) + 1) ^ 4 := by nlinarith [hDC i]
    calc 4 * (I : ℝ) * DC hRL p sp i * p.ξ (i+1) = 4 * I * (DC hRL p sp i * p.ξ (i+1)) := by ring
      _ ≤ 4 * I * (1 / ((I : ℝ) + 1) ^ 4) := by gcongr
      _ ≤ 4 / I := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) hIpos]
          nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ I) (by linarith : (I:ℝ) ≤ I + 1) 4,
            pow_le_pow_right₀ hI1 (show 2 ≤ 4 by norm_num)]
  -- assemble
  have eC : Cnt hRL p sp (fun i => C1 * ((√3)⁻¹ ^ p.I i + p.I i * √3 ^ p.I i *
      (p.ξ i + p.ξ (i - 1)))) i / Λ hRL p sp i =
      2 * I * (C1 * ((√3)⁻¹ ^ I + I * √3 ^ I * (p.ξ i + p.ξ (i - 1)))) +
        4 * I * DC hRL p sp i * p.ξ (i+1) := by
    unfold Cnt; rw [← hIdef]; field_simp; ring
  rw [eC]
  have hinv : ((√3 : ℝ)⁻¹) ^ I = 1 / √3 ^ I := by rw [inv_pow, one_div]
  have hq : (I : ℝ) / √3 ^ I < η / (2 * (M + 1)) := hi1
  have hX : 0 ≤ (√3 : ℝ)⁻¹ ^ I + I * √3 ^ I * (p.ξ i + p.ξ (i - 1)) := by
    have := (hξpos i).le; have := (hξpos (i-1)).le; positivity
  have hC1 : 2 * I * (C1 * ((√3)⁻¹ ^ I + I * √3 ^ I * (p.ξ i + p.ξ (i - 1)))) ≤
      M * (I * (√3)⁻¹ ^ I + I * (I * √3 ^ I * p.ξ i) + I * (I * √3 ^ I * p.ξ (i - 1))) := by
    have : C1 * ((√3)⁻¹ ^ I + I * √3 ^ I * (p.ξ i + p.ξ (i - 1))) ≤
        |C1| * ((√3)⁻¹ ^ I + I * √3 ^ I * (p.ξ i + p.ξ (i - 1))) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hX
    simp only [M]
    nlinarith
  have hIq : (I : ℝ) * (√3)⁻¹ ^ I = I / √3 ^ I := by rw [hinv]; ring
  rw [hIq] at hC1
  have hNi : (N : ℝ) ≤ i := by exact_mod_cast hi2
  have hIN : ((2 * M * 28 + 4) * 2 / η) < I := by rw [hIr]; linarith
  have hsmall : (M * 28 + 4) / (I : ℝ) ≤ η / 2 := by
    rw [div_le_iff₀ hIpos]
    rw [div_lt_iff₀ hη] at hIN
    have : 0 ≤ M := by positivity
    nlinarith
  have hM0 : 0 ≤ M := by positivity
  have hfirst : M * ((I : ℝ) / √3 ^ I) ≤ η / 2 := by
    have : (I : ℝ) / √3 ^ I ≤ η / (2 * (M + 1)) := hq.le
    calc M * ((I : ℝ) / √3 ^ I) ≤ M * (η / (2 * (M + 1))) := by gcongr
      _ ≤ η / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have e5 : M * (1 / (I:ℝ)) + M * (27 / I) + 4 / I = (M * 28 + 4) / I := by ring
  have hMt1 := mul_le_mul_of_nonneg_left t1 hM0
  have hMt2 := mul_le_mul_of_nonneg_left t2 hM0
  have expand : M * ((I:ℝ) / √3 ^ I + I * (I * √3 ^ I * p.ξ i) + I * (I * √3 ^ I * p.ξ (i - 1))) =
      M * ((I:ℝ) / √3 ^ I) + M * (I * (I * √3 ^ I * p.ξ i)) + M * (I * (I * √3 ^ I * p.ξ (i - 1))) := by
    ring
  linarith

/-- the conclusion of `params1` (b2's helper), as a hypothesis -/
def Params1Prop (hRL : RLProp) : Prop := ∀ g : ℕ → ℝ, (∀ i, 0 < g i) →
    ∃ (p : Par) (sp : ℕ → ℕ → ℕ → ℕ), p.i0 = 100 ∧ p.FreshOK ∧ (∀ i, FreshOK (p.φ i)) ∧
      (∀ i, 0 < p.ξ i ∧ p.ξ i ≤ 1) ∧ (∀ i, 1 ≤ p.Kc i) ∧
      (∀ γ : ℕ → ℝ, (∀ ℓ, 0 < γ ℓ) → Asg.ReqD hRL p sp γ) ∧
      (∀ i, p.ξ i ≤ g i * ((√3)⁻¹) ^ (3 * p.I i) / ((p.I i : ℝ) + 1) ^ 4) ∧
      (∀ i, p.ξ (i+1) * (Asg.DC hRL p sp i + 1) ≤ g i / ((p.I i : ℝ) + 1) ^ 4)

/-- **Theorem C** from its ingredients. -/
theorem construction_of (hRL : RLProp) (hA : ArithCoverProp) (hAs : AssignProp)
    (hDen : DensityProp) (hP1 : Params1Prop hRL) : CStmt := by
  obtain ⟨p, sp, hi0, hfr, hφ, hξ, hKc, hreq, hξ1, hξ2⟩ := hP1 (fun _ => 1) (fun _ => one_pos)
  simp only [one_mul] at hξ1 hξ2
  set γ : ℕ → ℝ := fun c => 1 / (((c:ℝ) + 1) * (2 * (cst hRL p c).V * chiB hRL p sp c *
    (|(cst hRL p c).H| + 1) + 2))
  set τ : ℕ → ℝ := fun c => 1 / ((c:ℝ) + 2)
  have hγpos : ∀ c, 0 < γ c := fun c => by simp only [γ]; positivity
  have hγle : ∀ c, γ c ≤ 1 / 2 := by
    intro c; simp only [γ]
    apply one_div_le_one_div_of_le (by norm_num)
    have : (0:ℝ) ≤ 2 * (cst hRL p c).V * chiB hRL p sp c * (|(cst hRL p c).H| + 1) := by positivity
    have : (1:ℝ) ≤ (c:ℝ) + 1 := by linarith [(Nat.cast_nonneg c : (0:ℝ) ≤ c)]
    nlinarith
  have hτ : ∀ j, 0 < τ j ∧ τ j < 1 := by
    intro j; simp only [τ]; refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have hR := hreq γ hγpos
  obtain ⟨Φ, hΦ⟩ := hA (DeltaB hRL p) (PmB hRL p sp) (kapB hRL p sp) (rhoB hRL p γ) τ hτ
  obtain ⟨C1, hC1⟩ := hDen
  set e : ℕ → ℝ := fun i => C1 * ((√3)⁻¹ ^ p.I i + p.I i * √3 ^ p.I i * (p.ξ i + p.ξ (i - 1)))
  set tD : ℝ := 1 / (|Φ 0| + 1)
  have htD : 0 < tD := by positivity
  have hΦ0 : Φ 0 ≤ 1 / tD := by simp only [tD, one_div_one_div]; linarith [le_abs_self (Φ 0)]
  -- thresholds
  set θr : ℕ → ℝ := fun c => max (Φ c * ((1 + 8 / (p.I c : ℝ)) * (|(cst hRL p c).H| + 1) *
      (PmB hRL p sp c + 1))) (max (((cst hRL p c).V * chiB hRL p sp c : ℝ) * ((c:ℝ) + 1))
      (Cnt hRL p sp e c * ((c:ℝ) + 1)))
  set θ : ℕ → ℕ := fun c => ⌈θr c⌉₊
  set b : ℕ → ℕ := bRec θ (fun i => 200 * (p.I i + 2))
  have hθ : ∀ c k, b c ≤ k → θr c ≤ √3 ^ k := by
    intro c k hk
    have h1 : θr c ≤ θ c := Nat.le_ceil _
    have h2 : (θ c : ℝ) ≤ b c := by exact_mod_cast bRec_θ θ _ c
    have h3 : ((b c : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
    linarith [nat_le_sqrt3_pow k]
  have hgap : ∀ i, b i + 200 * (p.I i + 2) ≤ b (i+1) := fun i => bRec_gap θ _ i
  have hD : DensHyp hRL p b := {
    ξpos := fun i => (hξ i).1
    ξsmall := fun i => (hξ i).2
    Kc := hKc
    fresh := hfr
    i0 := by rw [hi0]
    gap := hgap
    b0 := bRec_0 θ _
    spec := fun i => (lay_spec hRL p (fun i => (hξ i).1) hKc hφ b
      (fun i => by have := hgap i; omega) i).spec }
  have he : ∀ i n, Prim p b i n → ∫ s in Set.Ico ((3:ℝ) ^ n) ((3:ℝ) ^ (n+1)),
      |Gd hRL p b i n s - 1| ≤ e i * 3 ^ n := fun i n hP => hC1 hRL p b hD i n hP
  have hξs : ∀ c, 0 < p.ξ c ∧ p.ξ c ≤ 1 / ((c:ℝ) + 2) := by
    intro c
    refine ⟨(hξ c).1, (hξ1 c).trans ?_⟩
    have hI : (p.I c : ℝ) = c + 100 := by unfold Par.I; rw [hi0]; push_cast; ring
    have hr : ((√3 : ℝ)⁻¹) ^ (3 * p.I c) ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num)))
    rw [hI]
    calc ((√3 : ℝ)⁻¹) ^ (3 * p.I c) / ((c:ℝ) + 100 + 1) ^ 4 ≤ 1 / ((c:ℝ) + 100 + 1) ^ 4 :=
          div_le_div_of_nonneg_right hr (by positivity)
      _ ≤ 1 / ((c:ℝ) + 2) := by
          apply one_div_le_one_div_of_le (by positivity)
          have h1 : (1:ℝ) ≤ (c:ℝ) + 100 + 1 := by linarith [(Nat.cast_nonneg c : (0:ℝ) ≤ c)]
          nlinarith [pow_le_pow_right₀ h1 (show 1 ≤ 4 by norm_num)]
  refine construction_of_hyp hRL hAs p b sp γ τ tD e Φ hD hR htD he hτ hγle hΦ hΦ0 ?_ ?_ ?_ ?_ ?_
  · intro c k hk
    exact (le_max_left _ _).trans (hθ c k (by unfold inΛ at hk; exact hk.1))
  · exact Dl_small hRL p sp hi0 hξs
  · intro c k hk
    have := (le_max_left _ _).trans ((le_max_right _ _).trans (hθ c k (by unfold inΛ at hk; exact hk.1)))
    rw [le_div_iff₀ (by positivity)]; exact this
  · intro i n hP
    have hn : b i ≤ n := by unfold Prim at hP; omega
    have := (le_max_right _ _).trans ((le_max_right _ _).trans (hθ i n hn))
    rw [sqrt_pow3, le_div_iff₀ (by positivity)]; exact this
  · exact CntΛ_small hRL p sp hi0 C1 (fun i => (hξ i).1) hξ1 hξ2
      (fun i => by unfold DC; positivity)

end Basis
