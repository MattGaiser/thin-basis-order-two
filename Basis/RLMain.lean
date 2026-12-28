import Basis.RLSpec
import Basis.RLNum
import Basis.LocalLemma

/-! # The replacement lemma from the sparse sets: `SparseProp → RLProp` (b1). -/

noncomputable section
namespace Basis
namespace RL
open Classical
open scoped Pointwise

lemma not_ret_iff {Q : ℕ} (S1 S2 : Finset (ZMod Q)) (p : ZMod Q × ZMod Q) (hp : p ∈ S1 ×ˢ S2) :
    ¬ Ret S1 S2 p.1 p.2 ↔ ∃ q ∈ S1 ×ˢ S2, q ≠ p ∧ q.1 + q.2 = p.1 + p.2 := by
  unfold Ret
  constructor
  · intro h
    push_neg at h
    obtain ⟨a, ha, b, hb, hs, hne⟩ := h
    refine ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, fun e => ?_, hs⟩
    rw [Prod.ext_iff] at e
    exact hne e.1 e.2
  · rintro ⟨q, hq, hne, hs⟩ h
    obtain ⟨h1, h2⟩ := h q.1 (Finset.mem_product.1 hq).1 q.2 (Finset.mem_product.1 hq).2 hs
    exact hne (Prod.ext h1 h2)

namespace Cfg
variable (c : Cfg)

lemma Vtx_empty {k : ℕ} (hk : c.k1 ≤ k) : IsEmpty (c.Vtx k) := by
  constructor
  intro x
  have := c.hk1 k hk
  exact absurd x.1.1.2 (by omega)

lemma convK_zero {k : ℕ} (hk : c.k1 ≤ k) (ω : c.Ω) (l : ℕ) : c.convK ω k l = 0 := by
  unfold convK
  have := c.hk1 k hk
  have : IsEmpty (Fin (c.nIn k)) := by rw [this]; infer_instance
  simp

lemma NE_zero {k : ℕ} (hk : c.k1 ≤ k) (ω : c.Ω) (l : ℕ) : c.NE ω k l = 0 := by
  unfold NE
  have := c.Vtx_empty hk
  simp

lemma convK_nonneg (ω : c.Ω) (k l : ℕ) : 0 ≤ c.convK ω k l :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    MeasureTheory.integral_nonneg fun s => abs_nonneg _

lemma NE_nonneg {β0 B0 : ℝ} (hβ : 0 < β0) (hgood : ∀ k a, (c.inp k a).Good k β0 B0)
    (ω : c.Ω) (k l : ℕ) : 0 ≤ c.NE ω k l := by
  unfold NE
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (c.vstep_mass_le hβ hgood ω x).1 (c.vstep_mass_le hβ hgood ω y).1

/-- The local lemma step: one choice of translations satisfies every annulus-pair bound. -/
theorem exists_good {β0 B0 : ℝ} (hβ : 0 < β0) (hgood : ∀ k a, (c.inp k a).Good k β0 B0)
    (ξ : ℝ) (hξ : 0 < ξ)
    (havgC : ∀ k l, l ≤ k → k ≤ l + c.R → avg (fun ω => c.convK ω k l) ≤
      (1 / (8 * (c.R + 1) * (6 * c.R + 1))) * ξ * (√3 ^ k * √3 ^ l))
    (havgN : ∀ k l, l ≤ k → k ≤ l + c.R → avg (fun ω => c.NE ω k l) ≤
      (1 / (8 * (c.R + 1) * (6 * c.R + 1))) * ξ * (√3 ^ k * √3 ^ l)) :
    ∃ ω : c.Ω, ∀ k l, l ≤ k → k ≤ l + c.R →
      c.convK ω k l ≤ ξ * (√3 ^ k * √3 ^ l) ∧ c.NE ω k l ≤ ξ * (√3 ^ k * √3 ^ l) := by
  set θ : ℝ := 1 / (8 * (c.R + 1) * (6 * c.R + 1))
  have hθ : 0 < θ := by positivity
  set τ : ℕ → ℕ → ℝ := fun k l => ξ * (√3 ^ k * √3 ^ l)
  have hτ : ∀ k l, 0 < τ k l := fun k l => by positivity
  set Lj : ℕ → Finset ℕ := fun j => (Finset.range (j + 1)).filter (fun l => j ≤ l + c.R)
  let A : Fin c.k1 → Finset c.Ω := fun j => Finset.univ.filter (fun ω =>
    ∃ l ∈ Lj j, τ j l < c.convK ω j l ∨ τ j l < c.NE ω j l)
  have hLj : ∀ j l, l ∈ Lj j → l ≤ j ∧ j ≤ l + c.R := by
    intro j l hl
    simp only [Lj, Finset.mem_filter, Finset.mem_range] at hl
    omega
  have hdep : ∀ j : Fin c.k1, ∀ ω ω' : c.Ω, (∀ i ∈ c.Sw j, ω i = ω' i) → (ω ∈ A j ↔ ω' ∈ A j) := by
    intro j ω ω' h
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨l, hl, hb⟩ <;> refine ⟨l, hl, ?_⟩ <;>
      obtain ⟨h1, h2⟩ := hLj j l hl
    · rwa [← c.convK_dep ω ω' h1 h2 h, ← c.NE_dep ω ω' h1 h2 h]
    · rwa [c.convK_dep ω ω' h1 h2 h, c.NE_dep ω ω' h1 h2 h]
  have hD : ∀ j : Fin c.k1, (Finset.univ.filter fun j' : Fin c.k1 => j' ≠ j ∧
      (c.Sw j ∩ c.Sw j').Nonempty).card ≤ 6 * c.R := by
    intro j
    have hsub : (Finset.univ.filter fun j' : Fin c.k1 => j' ≠ j ∧ (c.Sw j ∩ c.Sw j').Nonempty).map
        Fin.valEmbedding ⊆ (Finset.Icc ((j : ℕ) - 3 * c.R) (j + 3 * c.R)).erase j := by
      intro z hz
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply] at hz
      obtain ⟨j', ⟨hne, hint⟩, rfl⟩ := hz
      have := c.Sw_inter hint
      rw [Finset.mem_erase, Finset.mem_Icc]
      exact ⟨fun e => hne (Fin.ext e), by omega, by omega⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_map, Finset.card_erase_of_mem (by simp [Finset.mem_Icc]), Nat.card_Icc] at this
    omega
  have hp : ∀ j : Fin c.k1, ((A j).card : ℝ) / Fintype.card c.Ω ≤ 1 / (4 * (6 * c.R + 1)) := by
    intro j
    have hΩ : (0:ℝ) < Fintype.card c.Ω := by exact_mod_cast Fintype.card_pos
    have hsub : A j ⊆ (Lj j).biUnion (fun l =>
        Finset.univ.filter (fun ω => τ j l < c.convK ω j l) ∪
        Finset.univ.filter (fun ω => τ j l < c.NE ω j l)) := by
      intro ω hω
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hω
      obtain ⟨l, hl, hb⟩ := hω
      rw [Finset.mem_biUnion]
      refine ⟨l, hl, ?_⟩
      rcases hb with hb | hb
      · exact Finset.mem_union_left _ (by simp [hb])
      · exact Finset.mem_union_right _ (by simp [hb])
    have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hterm : ∀ l ∈ Lj j, (((Finset.univ.filter (fun ω => τ j l < c.convK ω j l) ∪
        Finset.univ.filter (fun ω => τ j l < c.NE ω j l)).card : ℕ) : ℝ) / Fintype.card c.Ω ≤ 2 * θ := by
      intro l hl
      obtain ⟨h1, h2⟩ := hLj j l hl
      have m1 := markov_card (fun ω => c.convK_nonneg ω j l) (hτ j l)
      have m2 := markov_card (fun ω => c.NE_nonneg hβ hgood ω j l) (hτ j l)
      have a1 : avg (fun ω => c.convK ω j l) / τ j l ≤ θ := by
        rw [div_le_iff₀ (hτ j l)]; have := havgC j l h1 h2; simp only [τ]; linarith
      have a2 : avg (fun ω => c.NE ω j l) / τ j l ≤ θ := by
        rw [div_le_iff₀ (hτ j l)]; have := havgN j l h1 h2; simp only [τ]; linarith
      have hu := Finset.card_union_le (Finset.univ.filter (fun ω => τ j l < c.convK ω j l))
        (Finset.univ.filter (fun ω => τ j l < c.NE ω j l))
      have : (((Finset.univ.filter (fun ω => τ j l < c.convK ω j l) ∪
          Finset.univ.filter (fun ω => τ j l < c.NE ω j l)).card : ℕ) : ℝ) ≤
          (Finset.univ.filter (fun ω => τ j l < c.convK ω j l)).card +
          (Finset.univ.filter (fun ω => τ j l < c.NE ω j l)).card := by exact_mod_cast hu
      rw [div_le_iff₀ hΩ] at m1 m2 ⊢
      rw [div_le_iff₀ (hτ j l)] at a1 a2
      have e1 : avg (fun ω => c.convK ω j l) / τ j l * Fintype.card c.Ω ≤ θ * Fintype.card c.Ω := by
        apply mul_le_mul_of_nonneg_right _ hΩ.le
        rw [div_le_iff₀ (hτ j l)]; exact a1
      have e2 : avg (fun ω => c.NE ω j l) / τ j l * Fintype.card c.Ω ≤ θ * Fintype.card c.Ω := by
        apply mul_le_mul_of_nonneg_right _ hΩ.le
        rw [div_le_iff₀ (hτ j l)]; exact a2
      linarith
    have hLc : ((Lj j).card : ℝ) ≤ c.R + 1 := by
      have : Lj j ⊆ Finset.Icc ((j : ℕ) - c.R) j := by
        intro l hl; have := hLj j l hl; rw [Finset.mem_Icc]; omega
      have h2 := Finset.card_le_card this
      rw [Nat.card_Icc] at h2
      have : (Lj j).card ≤ c.R + 1 := by omega
      exact_mod_cast this
    calc ((A j).card : ℝ) / Fintype.card c.Ω
        ≤ (∑ l ∈ Lj j, ((Finset.univ.filter (fun ω => τ j l < c.convK ω j l) ∪
          Finset.univ.filter (fun ω => τ j l < c.NE ω j l)).card : ℝ)) / Fintype.card c.Ω := by
          apply div_le_div_of_nonneg_right _ hΩ.le; exact_mod_cast hcard
      _ = ∑ l ∈ Lj j, ((Finset.univ.filter (fun ω => τ j l < c.convK ω j l) ∪
          Finset.univ.filter (fun ω => τ j l < c.NE ω j l)).card : ℝ) / Fintype.card c.Ω :=
          Finset.sum_div _ _ _
      _ ≤ ∑ _l ∈ Lj j, 2 * θ := Finset.sum_le_sum fun l hl => hterm l hl
      _ = (Lj j).card * (2 * θ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (c.R + 1) * (2 * θ) := mul_le_mul_of_nonneg_right hLc (by positivity)
      _ = 1 / (4 * (6 * c.R + 1)) := by simp only [θ]; field_simp; ring
  obtain ⟨ω, hω⟩ := lovasz_local_lemma_symm (Ω := fun _ : c.ι => ZMod c.Q) (fun j : Fin c.k1 => c.Sw j) A
    hdep (6 * c.R) hD (1 / (4 * (6 * c.R + 1))) hp (by push_cast; field_simp; linarith)
  refine ⟨ω, fun k l h1 h2 => ?_⟩
  by_cases hk : k < c.k1
  · have := hω ⟨k, hk⟩
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and, not_or,
      not_lt] at this
    exact this l (by simp only [Lj, Finset.mem_filter, Finset.mem_range]; omega)
  · push_neg at hk
    rw [c.convK_zero hk, c.NE_zero hk]
    exact ⟨(hτ k l).le, (hτ k l).le⟩

end Cfg

/-- **The replacement lemma** (layers.md) from the sparse cyclic sets. -/
theorem rl_of_sparse (hSp : SparseProp) : RLProp := by
  intro R K B0 β0 ξ hR hβ hξ
  set K' : ℕ := max K 1
  set B0' : ℝ := max B0 β0
  have hB0' : 0 < B0' := lt_max_of_lt_right hβ
  have hK' : (1:ℝ) ≤ K' := by exact_mod_cast le_max_right K 1
  set P : ℕ := 10 * R + 20
  set θ : ℝ := 1 / (8 * (R + 1) * (6 * R + 1))
  have hθ : 0 < θ := by positivity
  set κ : ℝ := θ * ξ
  have hκ : 0 < κ := by positivity
  set Mc : ℝ := (K' : ℝ) ^ 2 * B0' ^ 2
  have hMc : 0 < Mc := by positivity
  obtain ⟨L, hL⟩ := exists_nat_gt (max (3 * K' * B0' / ξ) (64 * Mc / κ))
  obtain ⟨t, ht⟩ := exists_nat_gt (max (max (64 * Mc / κ) ((512 * Mc * (3 ^ R + 1) / κ) ^ 2))
    (16 * K' * B0' ^ 2 / κ))
  obtain ⟨B, hB⟩ := exists_nat_gt (128 * Mc / κ)
  have hL1 : 3 * K' * B0' / ξ < L := lt_of_le_of_lt (le_max_left _ _) hL
  have hL2 : 64 * Mc / κ < L := lt_of_le_of_lt (le_max_right _ _) hL
  have ht1 : 64 * Mc / κ < t := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) ht
  have ht2 : (512 * Mc * (3 ^ R + 1) / κ) ^ 2 < t :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) ht
  have ht3 : 16 * K' * B0' ^ 2 / κ < t := lt_of_le_of_lt (le_max_right _ _) ht
  have hLpos : 0 < L := by have : (0:ℝ) < L := lt_trans (by positivity) hL2; exact_mod_cast this
  have htpos : 0 < t := by have : (0:ℝ) < t := lt_trans (by positivity) ht1; exact_mod_cast this
  have hBpos : 0 < B := by have : (0:ℝ) < B := lt_trans (by positivity) hB; exact_mod_cast this
  set H0 : ℕ := B * 3 ^ (3 * R + 1)
  set G : ℝ := K' * (2 * L) * t
  set ε : ℝ := κ / (64 * Mc * (1 + (2 * H0 + 2) + ((2 * R + 1) * G) ^ 2 * (2 * H0 + 1)))
  have hε : 0 < ε := by positivity
  obtain ⟨Q0, hQ0⟩ := exists_nat_gt (128 * Mc / κ)
  have htl : 4 ≤ K' * (2 * L) * t * P := by
    have h1 : 1 ≤ K' := le_max_right K 1
    have h2 : 1 ≤ K' * (2 * L) * t := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc 4 ≤ 1 * P := by omega
      _ ≤ (K' * (2 * L) * t) * P := Nat.mul_le_mul_right _ h2
  obtain ⟨Q, n, hQne, hQQ0, hcop, hQn, S, hcard, hS2, hS3, hS4⟩ :=
    hSp (K' * (2 * L) * t * P) htl ε hε H0 Q0
  have hQpos : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hnpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h] at hQn; omega
    · exact h
  refine ⟨K' * (2 * L) * t * n, B0' * Q / (n * t), β0 * Q / (n * t), 2 * L * Q / B + 1,
    by positivity, ?_⟩
  intro k0 k1 nIn inp hK hk hgood
  let c : Cfg := {
    R := R, K := K', L := L, t := t, B := B, P := P, Q := Q, n := n, k1 := k1,
    hL := hLpos, ht := htpos, hB := hBpos, hP := by omega, hQ := hQpos, hn := hnpos,
    h3 := hcop, S := S, hS := hcard, nIn := nIn,
    hnIn := fun k => (hK k).trans (le_max_left K 1),
    hk1 := fun k h => hk k (Or.inr h), inp := inp }
  have hgood' : ∀ k a, (c.inp k a).Good k β0 B0' := by
    intro k a
    obtain ⟨g1, g2, g3, g4, g5⟩ := hgood k a
    exact ⟨g1, g2, g3, g4, g5.trans (le_max_left _ _)⟩
  have hQn' : (c.Q : ℝ) ≤ 2 * c.n ^ 2 := by show (Q:ℝ) ≤ 2 * (n:ℝ) ^ 2; exact_mod_cast hQn
  have hnon : ∀ i j : Fin c.tl, i ≠ j →
      ((((c.S i) ×ˢ (c.S j)).filter (fun p => ¬ Ret (c.S i) (c.S j) p.1 p.2)).card : ℝ) ≤
        ε * c.n ^ 2 := by
    intro i j hij
    have := hS2 i j hij
    convert this using 3
    exact Finset.filter_congr fun p hp => not_ret_iff _ _ p hp
  have hdiff : ∀ i j : Fin c.tl, ((c.S i - c.S j).card : ℝ) ≤ ε * c.Q := fun i j => hS3 i j
  have hshift : ∀ i j : Fin c.tl, i ≠ j → ∀ (u : (ZMod c.Q)ˣ) (h : ℤ), 0 < |h| → |h| ≤ c.H0 →
      ((((c.S i) ×ˢ (c.S j)).filter (fun p => p.1 - p.2 + (u : ZMod c.Q) * h ∈ c.S i - c.S j)).card
        : ℝ) ≤ ε * c.n ^ 2 := fun i j hij u h h1 h2 => hS4 i j hij u h h1 h2
  -- averages
  have havgC : ∀ k l, l ≤ k → k ≤ l + c.R → avg (fun ω => c.convK ω k l) ≤
      (1 / (8 * (c.R + 1) * (6 * c.R + 1))) * ξ * (√3 ^ k * √3 ^ l) := by
    intro k l h1 h2
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h1
    have h2' : k ≤ l + R := h2
    refine (c.avg_convK hβ hB0'.le hgood' r hr (by show r ≤ R; omega) hQn' ε hε.le hnon).trans ?_
    have := conv_const_ok (Mc := Mc) (κ := κ) (L := L) (t := t) (ε := ε) R hMc hκ hε.le hL2 ht1 ht2
      (by
        apply div_le_div_of_nonneg_left hκ.le (by positivity)
        have : 0 ≤ (2 * (H0:ℝ) + 2) + ((2 * R + 1) * G) ^ 2 * (2 * H0 + 1) := by positivity
        nlinarith)
    have e : (c.K : ℝ) ^ 2 * ((4 * B0' ^ 2) * (2 / c.L + (2 / c.t + 2 * ε + 16 * (3 ^ c.R + 1) /
        √(c.t:ℝ))) * (√3 ^ k * √3 ^ l)) =
        (Mc * (4 * (2 / L + (2 / t + 2 * ε + 16 * (3 ^ R + 1) / √(t:ℝ))))) * (√3 ^ k * √3 ^ l) := by
      simp only [Mc]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have havgN : ∀ k l, l ≤ k → k ≤ l + c.R → avg (fun ω => c.NE ω k l) ≤
      (1 / (8 * (c.R + 1) * (6 * c.R + 1))) * ξ * (√3 ^ k * √3 ^ l) := by
    intro k l h1 h2
    refine (c.avg_NE hβ hB0'.le hgood' h1 h2 ε hε.le hnon hdiff hshift).trans ?_
    have hQb : 128 * Mc / κ < (Q:ℝ) := lt_of_lt_of_le hQ0 (by exact_mod_cast hQQ0)
    have := NE_const_ok (B0 := B0') (K := K') (L := L) (t := t) (n := n) (κ := κ) (ε := ε)
      (B := B) (Q := Q) (H0 := H0) (a := √3 ^ k) (b := √3 ^ l) R hB0' hK'
      (by exact_mod_cast hLpos) (by exact_mod_cast hnpos) hκ hε.le (by positivity) (by positivity)
      (by positivity) ht3 hB hQb le_rfl
    exact this
  obtain ⟨ω, hω⟩ := c.exists_good hβ hgood' ξ hξ havgC havgN
  refine ⟨c.out ω, c.out_spec ω hβ hB0'.le hgood' ?_ (fun k l h1 h2 => (hω k l h1 h2).1)
    (fun k l h1 h2 => (hω k l h1 h2).2)⟩
  show 3 * (K' : ℝ) * B0' / L ≤ ξ
  rw [div_lt_iff₀ hξ] at hL1
  rw [div_le_iff₀ (by exact_mod_cast hLpos)]; linarith

end RL
end Basis
