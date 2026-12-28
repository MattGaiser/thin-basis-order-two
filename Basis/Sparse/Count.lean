import Mathlib

/-! # Counting in product sets: conditional slice bounds (proof.md §S, (S2) and (S4) counts). -/

namespace Basis.Sparse
open Finset Function

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [DecidableEq α]

/-- If `F` is invariant under changing coordinate `k`, and every `k`-slice of `G` inside `F`
has relative size `≤ num/den`, then `#(F ∩ G) ≤ (num/den) #F`. -/
theorem card_inter_slice (s : ι → Finset α) (k : ι) (F G : Finset (ι → α))
    (hF : F ⊆ Fintype.piFinset s) (hFinv : ∀ ω ∈ F, ∀ a ∈ s k, update ω k a ∈ F)
    (num den : ℕ) (hG : ∀ ω ∈ F, #{a ∈ s k | update ω k a ∈ G} * den ≤ num * #(s k)) :
    #(F ∩ G) * den ≤ num * #F := by
  classical
  set T := (F ×ˢ s k).filter (fun p => update p.1 k p.2 ∈ G) with hT
  have h1 : #T = #((F ∩ G) ×ˢ s k) := by
    refine card_nbij' (fun p => (update p.1 k p.2, p.1 k)) (fun p => (update p.1 k p.2, p.1 k))
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [hT, coe_filter, mem_product, Set.mem_setOf_eq] at hp
      simp only [coe_product, coe_inter, Set.mem_prod, Set.mem_inter_iff, mem_coe]
      exact ⟨⟨hFinv _ hp.1.1 _ hp.1.2, hp.2⟩, Fintype.mem_piFinset.1 (hF hp.1.1) k⟩
    · intro p hp
      simp only [coe_product, coe_inter, Set.mem_prod, Set.mem_inter_iff, mem_coe] at hp
      simp only [hT, coe_filter, mem_product, Set.mem_setOf_eq, update_idem, update_eq_self]
      exact ⟨⟨hFinv _ hp.1.1 _ hp.2, Fintype.mem_piFinset.1 (hF hp.1.1) k⟩, hp.1.2⟩
    · intro p _; simp
    · intro p _; simp
  have h2 : #T = ∑ ω ∈ F, #{a ∈ s k | update ω k a ∈ G} := by
    rw [hT, card_filter, sum_product]
    exact sum_congr rfl fun ω _ => (card_filter _ _).symm
  have h3 : #T * den ≤ num * #(s k) * #F := by
    rw [h2, sum_mul]
    calc ∑ ω ∈ F, #{a ∈ s k | update ω k a ∈ G} * den ≤ ∑ ω ∈ F, num * #(s k) :=
          sum_le_sum fun ω hω => hG ω hω
      _ = num * #(s k) * #F := by rw [sum_const, smul_eq_mul, mul_comm]
  rw [h1, card_product] at h3
  rcases Nat.eq_zero_or_pos #(s k) with h0 | hpos
  · have : F = ∅ := by
      rw [card_eq_zero] at h0
      refine eq_empty_of_forall_notMem fun ω hω => ?_
      have := Fintype.mem_piFinset.1 (hF hω) k
      rw [h0] at this; simp at this
    simp [this]
  · have : #(F ∩ G) * den * #(s k) ≤ num * #F * #(s k) := by
      calc #(F ∩ G) * den * #(s k) = #(F ∩ G) * #(s k) * den := by ring
        _ ≤ num * #(s k) * #F := h3
        _ = num * #F * #(s k) := by ring
    exact le_of_mul_le_mul_right this hpos

/-- single-coordinate events -/
theorem card_coord (s : ι → Finset α) (k : ι) (P : α → Prop) [DecidablePred P] (num den : ℕ)
    (hP : #{a ∈ s k | P a} * den ≤ num * #(s k)) :
    #{ω ∈ Fintype.piFinset s | P (ω k)} * den ≤ num * #(Fintype.piFinset s) := by
  classical
  have := card_inter_slice s k (Fintype.piFinset s) ((Fintype.piFinset s).filter (fun ω => P (ω k)))
    subset_rfl (fun ω hω a ha => by
      rw [Fintype.mem_piFinset] at hω ⊢
      intro i; by_cases hi : i = k
      · subst hi; simpa using ha
      · rw [update_of_ne hi]; exact hω i) num den (fun ω hω => by
      convert hP using 3
      ext a
      simp only [mem_filter, update_self, and_congr_right_iff]
      intro ha
      constructor
      · exact fun h => h.2
      · intro h; refine ⟨?_, h⟩
        rw [Fintype.mem_piFinset] at hω ⊢
        intro i; by_cases hi : i = k
        · subst hi; simpa using ha
        · rw [update_of_ne hi]; exact hω i)
  rwa [inter_filter, inter_self] at this

/-- union bound -/
theorem card_filter_exists_le {β : Type*} (Ω : Finset β) (H : Finset ι) (P : ι → β → Prop)
    [∀ h, DecidablePred (P h)] :
    #{ω ∈ Ω | ∃ h ∈ H, P h ω} ≤ ∑ h ∈ H, #{ω ∈ Ω | P h ω} := by
  classical
  calc #{ω ∈ Ω | ∃ h ∈ H, P h ω} ≤ #(H.biUnion fun h => {ω ∈ Ω | P h ω}) := by
        apply card_le_card
        intro ω hω
        simp only [mem_filter] at hω
        obtain ⟨h, hh, hp⟩ := hω.2
        exact mem_biUnion.2 ⟨h, hh, mem_filter.2 ⟨hω.1, hp⟩⟩
    _ ≤ _ := card_biUnion_le

end Basis.Sparse
