import Basis.Asm.Final2

/-! # Final assembly, part 3 (b1): the asymptotic upper bound for the point set. -/

namespace Basis
open Classical Filter Topology Real
open Asg

variable {hRL : RLProp} {p : Par} {b : ℕ → ℕ} {γ : ℕ → ℝ} {tD : ℝ} {sp : ℕ → ℕ → ℕ → ℕ}

/-- final vertices -/
def IsFinal (hRL : RLProp) (p : Par) (b : ℕ → ℕ) (x : ℕ) : Prop :=
  ∃ c k a, a < (lay hRL p b c).o.nOut k ∧ ¬ inB p b c k ∧ x = enc c k a

noncomputable def nOut' (hRL : RLProp) (p : Par) (b : ℕ → ℕ) (c k : ℕ) : ℕ :=
  if inB p b c k then 0 else (lay hRL p b c).o.nOut k

theorem count_final (hD : DensHyp hRL p b) (S : CovSys) (hDesc : Desc hRL p b γ tD S)
    (hnch : ∀ x, S.nch x ≤ chiB hRL p sp (S.cls x)) (τ : ℕ → ℝ) (hτ : ∀ j, 0 < τ j ∧ τ j < 1)
    (hγ : ∀ j, 0 ≤ γ j ∧ γ j ≤ 1 / 2) (a : ℕ → ℕ) (ha : ∀ x, (1 - τ (S.cls x)) / S.t x ≤ a x)
    (cr : (x : ℕ) → Fin (S.nch x) → ℤ)
    (hDl : ∀ η > 0, ∀ᶠ c in atTop, Dl hRL p sp γ τ c ≤ η)
    (hthr : ∀ c k, inΛ p b c k → ((cst hRL p c).V * chiB hRL p sp c : ℝ) ≤ √3 ^ k / (c + 1)) :
    ∀ ε > 0, ∃ C : ℝ, ∀ X : ℕ,
      (cnt (ptSet S a cr (IsFinal hRL p b)) X : ℝ) ≤ (√(8 / π) + ε) * √(X : ℝ) + C := by
  have hch : S.Chunked := ⟨hDesc.nch_pos, hDesc.first, hDesc.last, hDesc.next, hDesc.lt⟩
  set I : ℕ → Type := fun k => Σ (c : Fin (k + 1)), Σ (a' : Fin (nOut' hRL p b c k)),
    Fin (S.nch (enc c k a'))
  -- facts about final vertices in the index
  have hfin : ∀ k (c : Fin (k + 1)) (a' : Fin (nOut' hRL p b c k)),
      ¬ inB p b c k ∧ (a' : ℕ) < (lay hRL p b c).o.nOut k := by
    intro k c a'
    have h := a'.2
    unfold nOut' at h
    split_ifs at h with hB
    · exact absurd h (by omega)
    · exact ⟨hB, h⟩
  have hposA : ∀ x, IsFinal hRL p b x → 0 < S.t x := by
    rintro x ⟨c, k, a', ha', hnB, rfl⟩
    rw [(hDesc.fin c k a' ha' hnB).2.2.1]
    have := (Dens.out_ok hD c k ⟨a', ha'⟩).2.2.2
    have := hD.i0
    unfold Par.I; positivity
  have hapos : ∀ x, IsFinal hRL p b x → 0 < a x := by
    intro x hx
    have h1 := hposA x hx
    have := ha x
    have h2 : (0:ℝ) < (1 - τ (S.cls x)) / S.t x := div_pos (by linarith [(hτ (S.cls x)).2]) h1
    exact_mod_cast lt_of_lt_of_le h2 this
  set r : ∀ k, I k → ℤ := fun k q => cr (enc q.1 k q.2.1) q.2.2
  set A : ∀ k, I k → ℕ := fun k q => a (enc q.1 k q.2.1)
  set L : ∀ k, I k → ℝ := fun k q => S.chlo (enc q.1 k q.2.1) q.2.2 - S.ext (enc q.1 k q.2.1)
  set U : ∀ k, I k → ℝ := fun k q => S.chhi (enc q.1 k q.2.1) q.2.2 + S.ext (enc q.1 k q.2.1)
  set T : ℕ → ℕ → ℝ := fun c k => Dl hRL p sp γ τ c + (cst hRL p c).V * chiB hRL p sp c / √3 ^ k
  set δ : ℕ → ℝ := fun k => ∑ c : Fin (k + 1), if inΛ p b c k ∧ ¬ inB p b c k then T c k else 0
  have hfinal : ∀ k (q : I k), IsFinal hRL p b (enc q.1 k q.2.1) :=
    fun k q => ⟨q.1, k, q.2.1, (hfin k q.1 q.2.1).2, (hfin k q.1 q.2.1).1, rfl⟩
  have hcov : ∀ x ∈ ptSet S a cr (IsFinal hRL p b), 1 ≤ x → ∃ (k : ℕ) (i : I k),
      (x : ℤ) ≡ r k i [ZMOD A k i] ∧ L k i ≤ x ∧ (x : ℝ) ≤ U k i := by
    rintro X ⟨-, x, ⟨c, k, a', ha', hnB, rfl⟩, i, h1, h2, h3⟩ _
    have hck : c < k + 1 := by
      have := inΛ_of_out hD (c := c) (k := k) ⟨a', ha'⟩
      have := b_ge hD c
      unfold inΛ at *; omega
    have ha'' : a' < nOut' hRL p b c k := by unfold nOut'; rw [if_neg hnB]; exact ha'
    exact ⟨k, ⟨⟨c, hck⟩, ⟨a', ha''⟩, i⟩, h1, h2, h3⟩
  have hlow : ∀ k (q : I k), (3:ℝ) ^ k ≤ 2 * L k q := by
    intro k q
    obtain ⟨hnB, ha'⟩ := hfin k q.1 q.2.1
    obtain ⟨elo, -, -, eext, -⟩ := hDesc.fin q.1 k q.2.1 ha' hnB
    have h1 := hch.lo_le_chlo (enc q.1 k q.2.1) q.2.2
    have h2 := (Dens.out_ok hD q.1 k ⟨q.2.1, ha'⟩).1
    simp only [L]
    rw [eext]; rw [elo] at h1
    have := (hγ q.1).2
    have h3 : (0:ℝ) < 3 ^ k := by positivity
    nlinarith
  have hδ : ∀ η > 0, ∀ᶠ k in atTop, δ k ≤ η := by
    intro η hη
    obtain ⟨c₁, hc₁⟩ := eventually_atTop.1 (hDl (η / 2) (by positivity))
    obtain ⟨c₂, hc₂⟩ := exists_nat_gt (2 / η)
    set c₀ := max c₁ c₂
    filter_upwards [eventually_ge_atTop (b c₀)] with k hk
    have hq : ∀ c : Fin (k + 1), inΛ p b c k ∧ ¬ inB p b c k → T c k ≤ η := by
      rintro c ⟨h1, h2⟩
      have hc := qual_ge hD hk h1 h2
      have e1 := hc₁ c (le_trans (le_max_left _ _) hc)
      have hs : (0:ℝ) < √3 ^ k := by positivity
      have e2 := hthr c k h1
      have e3 : (cst hRL p c).V * chiB hRL p sp c / √3 ^ k ≤ 1 / ((c:ℝ) + 1) := by
        rw [div_le_div_iff₀ hs (by positivity)]
        rw [le_div_iff₀ (by positivity)] at e2; linarith
      have e4 : 1 / ((c:ℝ) + 1) ≤ η / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (c₂ : ℝ) ≤ c := by exact_mod_cast le_trans (le_max_right _ _) hc
        rw [div_lt_iff₀ hη] at hc₂
        nlinarith
      simp only [T]; linarith
    have hone : ((Finset.univ : Finset (Fin (k + 1))).filter
        (fun c : Fin (k + 1) => inΛ p b c k ∧ ¬ inB p b c k)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro c hc c' hc'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hc'
      exact Fin.ext (last_unique hD hc.1 hc.2 hc'.1 hc'.2)
    simp only [δ]
    rw [← Finset.sum_filter]
    calc ∑ c ∈ (Finset.univ : Finset (Fin (k + 1))).filter (fun c : Fin (k + 1) => inΛ p b c k ∧ ¬ inB p b c k),
          T c k ≤ ∑ c ∈ (Finset.univ : Finset (Fin (k + 1))).filter
            (fun c : Fin (k + 1) => inΛ p b c k ∧ ¬ inB p b c k), η :=
          Finset.sum_le_sum fun c hc => hq c (Finset.mem_filter.1 hc).2
      _ = _ * η := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * η := by gcongr; exact_mod_cast hone
      _ = η := one_mul η
  have hDl0 : ∀ c, 0 ≤ Dl hRL p sp γ τ c := by
    intro c
    unfold Dl
    obtain ⟨hτ0, hτ1⟩ := hτ c
    have h1τ : 0 < 1 - τ c := by linarith
    have hI : (0:ℝ) < p.I c := by have := hD.i0; unfold Par.I; positivity
    have hκ1 : 1 ≤ (1 + 8 / (p.I c : ℝ)) / (1 - τ c) := by
      rw [le_div_iff₀ h1τ]; have : 0 ≤ 8 / (p.I c : ℝ) := by positivity
      linarith
    have := (hD.ξpos c).le; have := (hD.ξpos (c - 1)).le; have := (hγ c).1
    simp only []
    have : 0 ≤ 2 * ((cst hRL p c).V : ℝ) * chiB hRL p sp c * γ c *
      ((1 + 8 / (p.I c : ℝ)) / (1 - τ c)) * |(cst hRL p c).H| := by positivity
    nlinarith
  have hone : ∀ k, ((Finset.univ : Finset (Fin (k + 1))).filter
      (fun c : Fin (k + 1) => inΛ p b c k ∧ ¬ inB p b c k)).card ≤ 1 := by
    intro k
    rw [Finset.card_le_one]
    intro c hc c' hc'
    simp only [Finset.mem_filter] at hc hc'
    exact Fin.ext (last_unique hD hc.2.1 hc.2.2 hc'.2.1 hc'.2.2)
  have hnO : ∀ k (c : Fin (k + 1)), inΛ p b c k ∧ ¬ inB p b c k →
      nOut' hRL p b c k = (lay hRL p b c).o.nOut k := by
    intro k c h; unfold nOut'; rw [if_neg h.2]
  have hnO0 : ∀ k (c : Fin (k + 1)), ¬ (inΛ p b c k ∧ ¬ inB p b c k) → nOut' hRL p b c k = 0 := by
    intro k c h
    unfold nOut'
    split_ifs with hB
    · rfl
    · by_contra hne
      exact h ⟨inΛ_of_out hD (c := c) (k := k) ⟨0, by omega⟩, hB⟩
  have hdens : ∀ k (z : ℝ), ∑ i, max 0 (min (U k i) z - L k i) / A k i ≤ Ψk k z + δ k * √3 ^ k := by
    intro k z
    have hs : (0:ℝ) < √3 ^ k := by positivity
    set g : ℕ → ℕ → ℝ := fun c j => ∑ i : Fin (S.nch (enc c k j)),
      max 0 (min (S.chhi (enc c k j) i + S.ext (enc c k j)) z -
        (S.chlo (enc c k j) i - S.ext (enc c k j))) / a (enc c k j)
    have e1 : ∑ i, max 0 (min (U k i) z - L k i) / A k i =
        ∑ c : Fin (k + 1), ∑ j ∈ Finset.range (nOut' hRL p b c k), g c j := by
      simp only [I, Fintype.sum_sigma]
      apply Finset.sum_congr rfl; intro c _
      rw [← Fin.sum_univ_eq_sum_range (fun j => g c j)]
    have hgc : ∀ c : Fin (k + 1), ∑ j ∈ Finset.range (nOut' hRL p b c k), g c j ≤
        if inΛ p b c k ∧ ¬ inB p b c k then Ψk k z + Dl hRL p sp γ τ c * √3 ^ k else 0 := by
      intro c
      split_ifs with h
      · rw [hnO k c h, ← Fin.sum_univ_eq_sum_range (fun j => g c j)]
        exact layer_dens hD S hDesc hnch τ hτ (fun j => (hγ j).1) a ha c k h.1 h.2 z
      · rw [hnO0 k c h]; simp
    rw [e1]
    refine (Finset.sum_le_sum fun c _ => hgc c).trans ?_
    rw [← Finset.sum_filter]
    simp only [δ]
    rw [← Finset.sum_filter, Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hΨ := (Ψk_le k z).1
    have h1 : ((((Finset.univ : Finset (Fin (k + 1))).filter
      (fun c : Fin (k + 1) => inΛ p b c k ∧ ¬ inB p b c k)).card : ℕ) : ℝ) * Ψk k z ≤ Ψk k z := by
      have := hone k
      have : ((((Finset.univ : Finset (Fin (k + 1))).filter
        (fun c : Fin (k + 1) => inΛ p b c k ∧ ¬ inB p b c k)).card : ℕ) : ℝ) ≤ 1 := by exact_mod_cast this
      nlinarith
    have h2 : ∑ c ∈ (Finset.univ : Finset (Fin (k + 1))).filter
        (fun c : Fin (k + 1) => inΛ p b c k ∧ ¬ inB p b c k), Dl hRL p sp γ τ c * √3 ^ k ≤
        ∑ c ∈ (Finset.univ : Finset (Fin (k + 1))).filter
        (fun c : Fin (k + 1) => inΛ p b c k ∧ ¬ inB p b c k), T c k * √3 ^ k := by
      apply Finset.sum_le_sum; intro c _
      apply mul_le_mul_of_nonneg_right _ hs.le
      simp only [T]
      have : 0 ≤ ((cst hRL p c).V : ℝ) * chiB hRL p sp c / √3 ^ k := by positivity
      linarith
    linarith
  have hnum : ∀ k, (Fintype.card (I k) : ℝ) ≤ δ k * √3 ^ k := by
    intro k
    have hs : (0:ℝ) < √3 ^ k := by positivity
    have e1 : (Fintype.card (I k) : ℝ) =
        ∑ c : Fin (k + 1), ∑ j ∈ Finset.range (nOut' hRL p b c k), (S.nch (enc c k j) : ℝ) := by
      simp only [I, Fintype.card_sigma, Fintype.card_fin]
      push_cast
      apply Finset.sum_congr rfl; intro c _
      exact Fin.sum_univ_eq_sum_range (fun j => (S.nch (enc c k j) : ℝ)) _
    have hgc : ∀ c : Fin (k + 1), ∑ j ∈ Finset.range (nOut' hRL p b c k), (S.nch (enc c k j) : ℝ) ≤
        if inΛ p b c k ∧ ¬ inB p b c k then T c k * √3 ^ k else 0 := by
      intro c
      split_ifs with h
      · rw [hnO k c h]
        have hb : ∀ j ∈ Finset.range ((lay hRL p b c).o.nOut k), (S.nch (enc c k j) : ℝ) ≤
            chiB hRL p sp c := by
          intro j hj
          have := hnch (enc c k j)
          rw [(hDesc.fin c k j (Finset.mem_range.1 hj) h.2).2.2.2.2] at this
          exact_mod_cast this
        refine (Finset.sum_le_sum hb).trans ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hV : ((lay hRL p b c).o.nOut k : ℝ) ≤ (cst hRL p c).V := by
          exact_mod_cast (Dens.layOK hD c).spec.card k
        simp only [T]
        rw [add_mul, div_mul_cancel₀ _ hs.ne']
        have := hDl0 c
        have : 0 ≤ Dl hRL p sp γ τ c * √3 ^ k := by positivity
        have : ((lay hRL p b c).o.nOut k : ℝ) * chiB hRL p sp c ≤ (cst hRL p c).V * chiB hRL p sp c :=
          mul_le_mul_of_nonneg_right hV (by positivity)
        linarith
      · rw [hnO0 k c h]; simp
    rw [e1]
    refine (Finset.sum_le_sum fun c _ => hgc c).trans (le_of_eq ?_)
    simp only [δ]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
  exact count_of_annuli (ptSet S a cr (IsFinal hRL p b)) I r A L U
    (fun k q => hapos _ (hfinal k q)) hcov hlow δ hδ hdens hnum

end Basis
