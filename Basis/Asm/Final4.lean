import Basis.Asm.Final3

/-! # Final assembly, part 4 (b1): exceptional blocks as integer intervals. -/

namespace Basis
open Classical Filter Topology Real

/-- integer intervals of grid blocks -/
noncomputable def blkE (n Λ : ℕ) (bad : Finset ℕ) : Finset (ℕ × ℕ) :=
  bad.image (fun j : ℕ => (⌈(j : ℝ) * (3 ^ n / Λ)⌉₊, ⌊((j : ℝ) + 1) * (3 ^ n / Λ)⌋₊))

lemma blkE_mem (n Λ : ℕ) (bad : Finset ℕ) (s : ℕ) (j : ℕ) (hj : j ∈ bad)
    (h1 : (j : ℝ) * (3 ^ n / Λ) ≤ s) (h2 : (s : ℝ) < (j + 1) * (3 ^ n / Λ)) :
    ∃ q ∈ blkE n Λ bad, q.1 ≤ s ∧ s ≤ q.2 :=
  ⟨_, Finset.mem_image_of_mem _ hj, Nat.ceil_le.2 h1, Nat.le_floor h2.le⟩

lemma blkE_card (n Λ : ℕ) (bad : Finset ℕ) : (blkE n Λ bad).card ≤ bad.card := Finset.card_image_le

lemma blkE_len (n Λ : ℕ) (hΛ : 0 < Λ) (bad : Finset ℕ) :
    ∑ q ∈ blkE n Λ bad, ((q.2 - q.1 : ℕ) : ℝ) ≤ bad.card * (3 ^ n / Λ) := by
  have hw : (0:ℝ) ≤ 3 ^ n / Λ := by positivity
  unfold blkE
  refine (Finset.sum_image_le_of_nonneg (fun _ _ => Nat.cast_nonneg _)).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum; intro j _
  set u := (j : ℝ) * (3 ^ n / Λ)
  set v := ((j : ℝ) + 1) * (3 ^ n / Λ)
  have hu : 0 ≤ u := by positivity
  have h1 : (⌈u⌉₊ : ℝ) ≥ u := Nat.le_ceil u
  have h2 : (⌊v⌋₊ : ℝ) ≤ v := Nat.floor_le (by positivity)
  have e : v - u = 3 ^ n / Λ := by simp only [u, v]; ring
  rcases le_total ⌈u⌉₊ ⌊v⌋₊ with h | h
  · rw [Nat.cast_sub h]; linarith
  · rw [Nat.sub_eq_zero_of_le h]; simpa using hw

lemma prim_exists {hRL : RLProp} {p : Par} {b : ℕ → ℕ} (hD : DensHyp hRL p b) (n : ℕ)
    (hn : b 0 + 15 * p.I 0 ≤ n) : ∃ i, Prim p b i n := by
  have hex : ∃ i, b i + 15 * p.I i ≤ n := ⟨0, hn⟩
  have hbd : ∀ i, b i + 15 * p.I i ≤ n → i ≤ n := fun i h => by have := b_ge hD i; omega
  set i := Nat.findGreatest (fun i => b i + 15 * p.I i ≤ n) n
  have h1 : b i + 15 * p.I i ≤ n := Nat.findGreatest_spec (P := fun i => b i + 15 * p.I i ≤ n)
    (Nat.zero_le n) hn
  refine ⟨i, h1, ?_⟩
  by_contra h2
  push_neg at h2
  have h3 : b (i + 1) + 15 * p.I (i + 1) ≤ n := by unfold Par.I at *; omega
  have h4 := Nat.le_findGreatest (P := fun i => b i + 15 * p.I i ≤ n) (hbd _ h3) h3
  omega

lemma prim_ge {hRL : RLProp} {p : Par} {b : ℕ → ℕ} (hD : DensHyp hRL p b) {i i₀ n : ℕ}
    (hn : b i₀ + 15 * p.I i₀ ≤ n) (hP : Prim p b i n) : i₀ ≤ i := by
  by_contra h
  have := b_mono' hD (show i + 1 ≤ i₀ by omega)
  unfold Prim Par.I at *; omega

/-- The statement of Theorem C. -/
def CStmt : Prop := ∃ B : Set ℕ, 0 ∉ B ∧
    (∀ ε > 0, ∃ C : ℝ, ∀ X : ℕ, (cnt B X : ℝ) ≤ (√(8 / π) + ε) * √(X : ℝ) + C) ∧
    ∃ E : ℕ → Finset (ℕ × ℕ),
      (∀ᶠ n in atTop, ∀ s, 3 ^ n ≤ s → s < 3 ^ (n + 1) →
        (¬ ∃ a ∈ B, ∃ b ∈ B, a + b = s) → ∃ p ∈ E n, p.1 ≤ s ∧ s ≤ p.2) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ((E n).card : ℝ) ≤ ε * √((3:ℝ) ^ n) ∧
        (∑ p ∈ E n, ((p.2 - p.1 : ℕ) : ℝ)) ≤ ε * 3 ^ n)

open Asg

/-- **Final assembly** from all ingredients and explicit parameter hypotheses. -/
theorem construction_of_hyp (hRL : RLProp) (hAs : AssignProp)
    (p : Par) (b : ℕ → ℕ) (sp : ℕ → ℕ → ℕ → ℕ) (γ τ : ℕ → ℝ) (tD : ℝ) (e : ℕ → ℝ) (Φ : ℕ → ℝ)
    (hD : DensHyp hRL p b) (hR : ReqD hRL p sp γ) (htD : 0 < tD)
    (he : ∀ i n, Prim p b i n → ∫ s in Set.Ico ((3:ℝ) ^ n) ((3:ℝ) ^ (n+1)),
      |Gd hRL p b i n s - 1| ≤ e i * 3 ^ n)
    (hτ : ∀ j, 0 < τ j ∧ τ j < 1) (hγ : ∀ j, γ j ≤ 1 / 2)
    (hΦ : ∀ S : CovSys, S.Bounds (DeltaB hRL p) (PmB hRL p sp) (kapB hRL p sp) (rhoB hRL p γ) →
      (∀ x, Φ (S.cls x) ≤ 1 / (S.t x * S.P x)) →
      ∃ (a : ℕ → ℕ) (c : (x : ℕ) → Fin (S.nch x) → ℤ),
        (∀ x, (1 - τ (S.cls x)) / S.t x ≤ a x ∧ (a x : ℝ) ≤ 1 / S.t x) ∧
        (∀ x i, c x i ≡ S.res x i [ZMOD (S.P x)]) ∧
        ∀ s x y α β, S.Demand s x y α β →
          ∃ (X : ℤ) (i : Fin (S.nch x)) (j : Fin (S.nch y)),
            X ≡ c x i [ZMOD (a x)] ∧ S.chlo x i - S.ext x ≤ X ∧ (X : ℝ) ≤ S.chhi x i + S.ext x ∧
            s - X ≡ c y j [ZMOD (a y)] ∧ S.chlo y j - S.ext y ≤ ((s - X : ℤ) : ℝ) ∧
            ((s - X : ℤ) : ℝ) ≤ S.chhi y j + S.ext y)
    (hΦ0 : Φ 0 ≤ 1 / tD)
    (hthrΦ : ∀ c k, inΛ p b c k →
      Φ c * ((1 + 8 / (p.I c : ℝ)) * (|(cst hRL p c).H| + 1) * (PmB hRL p sp c + 1)) ≤ √3 ^ k)
    (hDl : ∀ η > 0, ∀ᶠ c in atTop, Dl hRL p sp γ τ c ≤ η)
    (hthr : ∀ c k, inΛ p b c k → ((cst hRL p c).V * chiB hRL p sp c : ℝ) ≤ √3 ^ k / (c + 1))
    (hCnt : ∀ i n, Prim p b i n → Cnt hRL p sp e i ≤ √((3:ℝ) ^ n) / (i + 1))
    (hCntΛ : ∀ η > 0, ∀ᶠ i in atTop, Cnt hRL p sp e i / Λ hRL p sp i ≤ η) :
    CStmt := by
  obtain ⟨S, hB, hDesc, hnch, hblk⟩ := hAs hRL p b sp γ tD e hD hR htD he
  have hch : S.Chunked := ⟨hDesc.nch_pos, hDesc.first, hDesc.last, hDesc.next, hDesc.lt⟩
  have hγ0 : ∀ j, 0 ≤ γ j := fun j => (hR.γpos j).le
  -- final vertices
  have hfin_of_nbr : ∀ x y, y ∈ S.nbr x → IsFinal hRL p b x := by
    intro x y hy
    by_contra hx
    have := (hDesc.dummy x (by
      rintro ⟨c, k, a, h1, h2, h3⟩; exact hx ⟨c, k, a, h1, h2, h3⟩)).1
    rw [this] at hy; simp at hy
  -- the size condition of the arithmetic covering
  have hΦS : ∀ x, Φ (S.cls x) ≤ 1 / (S.t x * S.P x) := by
    intro x
    by_cases hx : ∃ c k a, a < (lay hRL p b c).o.nOut k ∧ ¬ inB p b c k ∧ x = enc c k a
    · obtain ⟨c, k, a', ha', hnB, rfl⟩ := hx
      obtain ⟨-, -, et, -, ecls⟩ := hDesc.fin c k a' ha' hnB
      have hΛ := inΛ_of_out hD (c := c) (k := k) ⟨a', ha'⟩
      have hthr1 := hthrΦ c k hΛ
      rw [ecls, et]
      have hok := Dens.out_ok hD c k ⟨a', ha'⟩
      have hht := ((Dens.layOK hD c).spec.ht k ⟨a', ha'⟩).2
      have hP := hB.P_le (enc c k a')
      rw [ecls] at hP
      have hP1 : (1:ℝ) ≤ S.P (enc c k a') := by exact_mod_cast hB.P_pos (enc c k a')
      set d := ((lay hRL p b c).o.out k ⟨a', ha'⟩).ht
      have hd : 0 < d := hok.2.2.2
      have hs : (0:ℝ) < √3 ^ k := by positivity
      have hI : (0:ℝ) < 1 + 8 / (p.I c : ℝ) := by
        have := hD.i0; unfold Par.I; positivity
      set Dn := (1 + 8 / (p.I c : ℝ)) * (|(cst hRL p c).H| + 1) * (PmB hRL p sp c + 1)
      have hPm : 0 ≤ PmB hRL p sp c := by unfold PmB; positivity
      have hDn : 0 < Dn := by positivity
      have hdH : d * √3 ^ k ≤ |(cst hRL p c).H| + 1 := by
        have := le_abs_self (cst hRL p c).H; linarith
      have htP : (1 + 8 / (p.I c : ℝ)) * d * S.P (enc c k a') * √3 ^ k ≤ Dn := by
        have e1 : (1 + 8 / (p.I c : ℝ)) * d * S.P (enc c k a') * √3 ^ k =
            (1 + 8 / (p.I c : ℝ)) * (d * √3 ^ k) * S.P (enc c k a') := by ring
        rw [e1]
        apply mul_le_mul (mul_le_mul_of_nonneg_left hdH hI.le) (by linarith) (by linarith) (by positivity)
      rw [le_div_iff₀ (by positivity)]
      rcases le_or_gt (Φ c) 0 with hΦc | hΦc
      · have : 0 ≤ (1 + 8 / (p.I c : ℝ)) * d * S.P (enc c k a') := by positivity
        nlinarith
      · have h1 : Φ c * ((1 + 8 / (p.I c : ℝ)) * d * S.P (enc c k a') * √3 ^ k) ≤ Φ c * Dn :=
          mul_le_mul_of_nonneg_left htP hΦc.le
        have h2 : Φ c * ((1 + 8 / (p.I c : ℝ)) * d * S.P (enc c k a')) * √3 ^ k ≤ 1 * √3 ^ k := by
          nlinarith
        exact le_of_mul_le_mul_right h2 hs
    · obtain ⟨-, ecls, eP, et⟩ := hDesc.dummy x hx
      rw [ecls, eP, et]; simpa using hΦ0
  obtain ⟨a, cr, ha, -, hcov⟩ := hΦ S hB hΦS
  set B := ptSet S a cr (IsFinal hRL p b)
  have hpos : ∀ x, IsFinal hRL p b x → ∀ i, 1 ≤ S.chlo x i - S.ext x := by
    rintro x ⟨c, k, a', ha', hnB, rfl⟩ i
    obtain ⟨elo, -, -, eext, -⟩ := hDesc.fin c k a' ha' hnB
    have h1 := hch.lo_le_chlo (enc c k a') i
    have h2 := (Dens.out_ok hD c k ⟨a', ha'⟩).1
    have hΛ := inΛ_of_out hD (c := c) (k := k) ⟨a', ha'⟩
    have hk : 10 ≤ k := by
      have := hD.b0; have := b_mono' hD (Nat.zero_le c); unfold inΛ at hΛ; omega
    rw [elo] at h1; rw [eext]
    have h3 : (3:ℝ) ^ 10 ≤ 3 ^ k := pow_le_pow_right₀ (by norm_num) hk
    have := hγ c
    have h4 : γ c * 3 ^ k ≤ 3 ^ k / 2 := by nlinarith
    norm_num at h3
    linarith
  -- the exceptional blocks
  set E : ℕ → Finset (ℕ × ℕ) := fun n =>
    if h : ∃ i, Prim p b i n then
      blkE n (Λ hRL p sp (Classical.choose h)) (Classical.choose (hblk _ n (Classical.choose_spec h)))
    else ∅
  refine ⟨B, fun h => absurd h.1 (by norm_num), ?_, E, ?_, ?_⟩
  · exact count_final hD S hDesc hnch τ hτ (fun j => ⟨hγ0 j, hγ j⟩) a (fun x => (ha x).1) cr hDl hthr
  · filter_upwards [eventually_ge_atTop (b 0 + 15 * p.I 0)] with n hn
    intro s hs1 hs2 hnrep
    have hex := prim_exists hD n hn
    simp only [E, dif_pos hex]
    set i := Classical.choose hex
    obtain ⟨hcard, hgood⟩ := Classical.choose_spec (hblk i n (Classical.choose_spec hex))
    set bad := Classical.choose (hblk i n (Classical.choose_spec hex))
    by_contra hno
    apply hnrep
    obtain ⟨x, y, α, β, hdem⟩ := hgood (s : ℤ) (by exact_mod_cast hs1) (by exact_mod_cast hs2)
      (fun j hj hin => hno (blkE_mem n _ bad s j hj (by exact_mod_cast hin.1) (by exact_mod_cast hin.2)))
    have hy := hdem.1
    have hxF := hfin_of_nbr x y hy
    have hyF := hfin_of_nbr y x (hB.symm x y hy)
    obtain ⟨X, i', j', h1, h2, h3, h4, h5, h6⟩ := hcov s x y α β hdem
    obtain ⟨u, hu, v, hv, huv⟩ := cover_of_demand S a cr (IsFinal hRL p b) hpos s x y hxF hyF X i' j'
      h1 h2 h3 h4 h5 h6
    exact ⟨u, hu, v, hv, by exact_mod_cast huv⟩
  · intro ε hε
    obtain ⟨i₁, hi₁⟩ := eventually_atTop.1 (hCntΛ ε hε)
    obtain ⟨i₂, hi₂⟩ := exists_nat_gt (1 / ε)
    set i₀ := max i₁ i₂
    filter_upwards [eventually_ge_atTop (b i₀ + 15 * p.I i₀), eventually_ge_atTop (b 0 + 15 * p.I 0)]
      with n hn hn0
    have hex := prim_exists hD n hn0
    simp only [E, dif_pos hex]
    set i := Classical.choose hex
    have hPi := Classical.choose_spec hex
    have hi0 : i₀ ≤ i := prim_ge hD hn hPi
    obtain ⟨hcard, -⟩ := Classical.choose_spec (hblk i n hPi)
    set bad := Classical.choose (hblk i n hPi)
    have hC := hCnt i n hPi
    have hΛpos : 0 < Λ hRL p sp i := by unfold Λ; omega
    have hs : (0:ℝ) ≤ √((3:ℝ) ^ n) := Real.sqrt_nonneg _
    have hie : 1 / ((i:ℝ) + 1) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      have : (i₂ : ℝ) ≤ i := by exact_mod_cast le_trans (le_max_right _ _) hi0
      rw [div_lt_iff₀ hε] at hi₂; nlinarith
    constructor
    · have h1 : ((blkE n (Λ hRL p sp i) bad).card : ℝ) ≤ bad.card := by exact_mod_cast blkE_card _ _ _
      calc _ ≤ (bad.card : ℝ) := h1
        _ ≤ Cnt hRL p sp e i := hcard
        _ ≤ √((3:ℝ) ^ n) / (i + 1) := hC
        _ = 1 / ((i:ℝ) + 1) * √((3:ℝ) ^ n) := by ring
        _ ≤ ε * √((3:ℝ) ^ n) := mul_le_mul_of_nonneg_right hie hs
    · refine (blkE_len n _ hΛpos bad).trans ?_
      have hci := hi₁ i (le_trans (le_max_left _ _) hi0)
      have hΛr : (0:ℝ) < Λ hRL p sp i := by exact_mod_cast hΛpos
      have h3n : (0:ℝ) ≤ 3 ^ n := by positivity
      calc (bad.card : ℝ) * (3 ^ n / Λ hRL p sp i) ≤ Cnt hRL p sp e i * (3 ^ n / Λ hRL p sp i) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = Cnt hRL p sp e i / Λ hRL p sp i * 3 ^ n := by ring
        _ ≤ ε * 3 ^ n := mul_le_mul_of_nonneg_right hci h3n

end Basis
