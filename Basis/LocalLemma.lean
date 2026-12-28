import Mathlib

/-!
# A symmetric Lovász local lemma on a finite product space (counting version)

Sample space `∀ i, Ω i` (finite product of finite nonempty types) with uniform counting.
Events `A j` (`j : J`, `J` finite) depend only on coordinates in `S j`.  If every `j` has
at most `D` "neighbours" `j' ≠ j` with `S j ∩ S j'` nonempty, and
`#(A j) / #Ω ≤ p` with `4 * p * (D + 1) ≤ 1`, then some `ω` avoids every `A j`.

Proof: by strong induction on `|T|`, `#(A j ∩ G T) ≤ 2p #(G T)` for `j ∉ T`, where
`G T` is the set of `ω` avoiding all `A t`, `t ∈ T`.  Independence of `A j` and `G N₂`
(for `N₂` non-neighbours of `j`) is proved by a splicing involution on pairs.
-/

namespace Basis

open Finset

section LocalLemma

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
  [∀ i, DecidableEq (Ω i)]

/-- Splice: coordinates in `S` from `ω`, others from `ω'`. -/
def llSplice (S : Finset ι) (ω ω' : ∀ i, Ω i) : ∀ i, Ω i :=
  fun i => if i ∈ S then ω i else ω' i

/-- Independence (counting form): if `A` depends only on coordinates in `S` and `B` only on
coordinates outside `S`, then `#A * #B = #(A ∩ B) * #Ω`. -/
theorem ll_card_indep (S : Finset ι) (A B : Finset (∀ i, Ω i))
    (hA : ∀ ω ω' : ∀ i, Ω i, (∀ i ∈ S, ω i = ω' i) → (ω ∈ A ↔ ω' ∈ A))
    (hB : ∀ ω ω' : ∀ i, Ω i, (∀ i ∉ S, ω i = ω' i) → (ω ∈ B ↔ ω' ∈ B)) :
    A.card * B.card = (A ∩ B).card * Fintype.card (∀ i, Ω i) := by
  rw [← card_product, ← card_univ, ← card_product]
  have h1 : ∀ ω ω' : ∀ i, Ω i, ∀ i ∈ S, llSplice S ω ω' i = ω i := by
    intro ω ω' i hi; simp [llSplice, hi]
  have h2 : ∀ ω ω' : ∀ i, Ω i, ∀ i ∉ S, llSplice S ω ω' i = ω' i := by
    intro ω ω' i hi; simp [llSplice, hi]
  have inv : ∀ ω ω' : ∀ i, Ω i,
      llSplice S (llSplice S ω ω') (llSplice S ω' ω) = ω := by
    intro ω ω'; funext i; by_cases hi : i ∈ S <;> simp [llSplice, hi]
  refine card_nbij' (fun q => (llSplice S q.1 q.2, llSplice S q.2 q.1))
    (fun q => (llSplice S q.1 q.2, llSplice S q.2 q.1)) ?_ ?_ ?_ ?_
  · rintro ⟨ω, ω'⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, coe_inter, Set.mem_inter_iff, coe_univ,
      Set.mem_univ, and_true] at h ⊢
    exact ⟨(hA _ _ (h1 ω ω')).2 h.1, (hB _ _ (h2 ω ω')).2 h.2⟩
  · rintro ⟨ω, ω'⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, coe_inter, Set.mem_inter_iff, coe_univ,
      Set.mem_univ, and_true] at h ⊢
    exact ⟨(hA _ _ (h1 ω ω')).2 h.1, (hB _ _ (h2 ω' ω)).2 h.2⟩
  · rintro ⟨ω, ω'⟩ _; simp [inv]
  · rintro ⟨ω, ω'⟩ _; simp [inv]

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The good set: points avoiding `A t` for all `t ∈ T`. -/
def llGood (A : J → Finset (∀ i, Ω i)) (T : Finset J) : Finset (∀ i, Ω i) :=
  univ.filter fun ω => ∀ t ∈ T, ω ∉ A t

theorem ll_good_insert (A : J → Finset (∀ i, Ω i)) (T : Finset J) (j : J) :
    (llGood A (insert j T)).card = (llGood A T).card - (A j ∩ llGood A T).card := by
  have : llGood A (insert j T) = llGood A T \ (A j ∩ llGood A T) := by
    ext ω; simp [llGood]; tauto
  rw [this, card_sdiff_of_subset inter_subset_right]

/-- Main inductive claim. -/
theorem ll_claim [∀ i, Nonempty (Ω i)] (S : J → Finset ι) (A : J → Finset (∀ i, Ω i))
    (hdep : ∀ j, ∀ ω ω' : ∀ i, Ω i, (∀ i ∈ S j, ω i = ω' i) → (ω ∈ A j ↔ ω' ∈ A j))
    (D : ℕ) (hD : ∀ j, (univ.filter fun j' => j' ≠ j ∧ (S j ∩ S j').Nonempty).card ≤ D)
    (p : ℝ) (hp0 : 0 ≤ p) (hpD : 4 * p * D ≤ 1)
    (hp : ∀ j, ((A j).card : ℝ) ≤ p * Fintype.card (∀ i, Ω i)) :
    ∀ n, ∀ T : Finset J, T.card = n → ∀ j ∉ T,
      ((A j ∩ llGood A T).card : ℝ) ≤ 2 * p * (llGood A T).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hT j hj
  set N1 := T.filter fun t => (S j ∩ S t).Nonempty
  set N2 := T.filter fun t => ¬ (S j ∩ S t).Nonempty
  have hN : N2 ⊆ T := filter_subset _ _
  -- independence of A j and G N2
  have hind := ll_card_indep (S j) (A j) (llGood A N2) (hdep j) (by
    intro ω ω' h
    simp only [llGood, mem_filter, mem_univ, true_and]
    refine forall₂_congr fun t ht => not_congr (hdep t ω ω' fun i hi => h i ?_)
    intro hiS
    exact (mem_filter.1 ht).2 ⟨i, mem_inter.2 ⟨hiS, hi⟩⟩)
  have hΩ : (0 : ℝ) ≤ Fintype.card (∀ i, Ω i) := Nat.cast_nonneg _
  have hpos : (0 : ℝ) < Fintype.card (∀ i, Ω i) := by exact_mod_cast Fintype.card_pos
  -- step 1: #(A j ∩ G N2) ≤ p #(G N2)
  have s1 : ((A j ∩ llGood A N2).card : ℝ) ≤ p * (llGood A N2).card := by
    have h : ((A j).card : ℝ) * (llGood A N2).card
        = (A j ∩ llGood A N2).card * Fintype.card (∀ i, Ω i) := by exact_mod_cast hind
    have h' : ((A j).card : ℝ) * (llGood A N2).card
        ≤ p * Fintype.card (∀ i, Ω i) * (llGood A N2).card :=
      mul_le_mul_of_nonneg_right (hp j) (Nat.cast_nonneg _)
    refine le_of_mul_le_mul_right ?_ hpos
    nlinarith
  -- step 2: union bound
  have s2 : llGood A N2 ⊆ llGood A T ∪ N1.biUnion (fun t => A t ∩ llGood A N2) := by
    intro ω hω
    by_cases hT' : ω ∈ llGood A T
    · exact mem_union_left _ hT'
    · refine mem_union_right _ ?_
      simp only [llGood, mem_filter, mem_univ, true_and, not_forall, not_not] at hT' hω
      obtain ⟨t, ht, hωt⟩ := hT'
      have htN1 : t ∈ N1 := by
        refine mem_filter.2 ⟨ht, ?_⟩
        by_contra hc
        exact hω t (mem_filter.2 ⟨ht, hc⟩) hωt
      refine mem_biUnion.2 ⟨t, htN1, mem_inter.2 ⟨hωt, ?_⟩⟩
      simpa [llGood] using hω
  have s3 : ∀ t ∈ N1, ((A t ∩ llGood A N2).card : ℝ) ≤ 2 * p * (llGood A N2).card := by
    intro t ht
    have htT : t ∈ T := (mem_filter.1 ht).1
    have htN2 : t ∉ N2 := fun h => (mem_filter.1 h).2 (mem_filter.1 ht).2
    have hlt : N2.card < n := hT ▸ card_lt_card ⟨hN, fun h => htN2 (h htT)⟩
    exact ih _ hlt N2 rfl t htN2
  have s4 : N1.card ≤ D := by
    refine le_trans (card_le_card ?_) (hD j)
    intro t ht
    refine mem_filter.2 ⟨mem_univ _, ?_, (mem_filter.1 ht).2⟩
    rintro rfl; exact hj (mem_filter.1 ht).1
  have s5 : ((llGood A N2).card : ℝ) ≤ 2 * (llGood A T).card := by
    have a1 : ((llGood A N2).card : ℝ) ≤ (llGood A T).card
        + ∑ t ∈ N1, ((A t ∩ llGood A N2).card : ℝ) := by
      have := (card_le_card s2).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left card_biUnion_le _))
      exact_mod_cast this
    have a2 : ∑ t ∈ N1, ((A t ∩ llGood A N2).card : ℝ)
        ≤ N1.card * (2 * p * (llGood A N2).card) := by
      simpa using sum_le_sum s3
    have a3 : (N1.card : ℝ) ≤ D := by exact_mod_cast s4
    have g0 : (0 : ℝ) ≤ (llGood A N2).card := Nat.cast_nonneg _
    have a4 : (N1.card : ℝ) * (2 * p * (llGood A N2).card)
        ≤ D * (2 * p * (llGood A N2).card) :=
      mul_le_mul_of_nonneg_right a3 (by positivity)
    nlinarith
  have s6 : (A j ∩ llGood A T).card ≤ (A j ∩ llGood A N2).card := by
    refine card_le_card (inter_subset_inter_left ?_)
    intro ω hω
    simp only [llGood, mem_filter, mem_univ, true_and] at hω ⊢
    exact fun t ht => hω t (hN ht)
  have s6' : ((A j ∩ llGood A T).card : ℝ) ≤ (A j ∩ llGood A N2).card := by exact_mod_cast s6
  nlinarith

/-- **Symmetric Lovász local lemma** (counting version, `4 p (D+1) ≤ 1`). -/
theorem lovasz_local_lemma_symm [∀ i, Nonempty (Ω i)]
    (S : J → Finset ι) (A : J → Finset (∀ i, Ω i))
    (hdep : ∀ j, ∀ ω ω' : ∀ i, Ω i, (∀ i ∈ S j, ω i = ω' i) → (ω ∈ A j ↔ ω' ∈ A j))
    (D : ℕ) (hD : ∀ j, (univ.filter fun j' => j' ≠ j ∧ (S j ∩ S j').Nonempty).card ≤ D)
    (p : ℝ) (hp : ∀ j, ((A j).card : ℝ) / Fintype.card (∀ i, Ω i) ≤ p)
    (hpD : 4 * p * (D + 1) ≤ 1) :
    ∃ ω : ∀ i, Ω i, ∀ j, ω ∉ A j := by
  by_cases hp0 : 0 ≤ p
  swap
  · exact ⟨Classical.arbitrary (∀ i, Ω i), fun j => absurd ((div_nonneg (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)).trans (hp j)) hp0⟩
  have hpos : (0 : ℝ) < Fintype.card (∀ i, Ω i) := by exact_mod_cast Fintype.card_pos
  have hp' : ∀ j, ((A j).card : ℝ) ≤ p * Fintype.card (∀ i, Ω i) :=
    fun j => (div_le_iff₀ hpos).1 (hp j)
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hclaim := ll_claim S A hdep D hD p hp0 (by nlinarith) hp'
  have key : ∀ T : Finset J, 0 < (llGood A T).card := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa [llGood] using (Fintype.card_pos : 0 < Fintype.card (∀ i, Ω i))
    | insert j T hj ihT =>
      have hc := hclaim _ T rfl j hj
      have hle : (A j ∩ llGood A T).card ≤ (llGood A T).card := card_le_card inter_subset_right
      have : (0 : ℝ) < (llGood A (insert j T)).card := by
        rw [ll_good_insert, Nat.cast_sub hle]
        have : (0 : ℝ) < (llGood A T).card := by exact_mod_cast ihT
        nlinarith
      exact_mod_cast this
  obtain ⟨ω, hω⟩ := card_pos.1 (key univ)
  exact ⟨ω, fun j => by simpa [llGood] using (mem_filter.1 hω).2 j (mem_univ j)⟩

end LocalLemma

end Basis
