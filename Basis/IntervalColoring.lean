import Mathlib

/-!
# Interval colouring lemma (basis.md §4, proof.md Lemma 4.1) — b2

For a finite family of closed real intervals `[l a, r a]` and `m ≥ 1` there is a colouring by
`Fin m` such that every point lying in at least `m` intervals sees every colour.

Proof (different from the sweep in basis.md, easier to formalise): induction adding the interval
with the largest left endpoint, with the stronger invariant
`#colours at x ≥ min m (depth x)` for every real `x`.
-/

open Classical

namespace B2

variable {ι : Type*}

/-- The intervals of the family `s` containing `x`. -/
noncomputable def act (l r : ι → ℝ) (s : Finset ι) (x : ℝ) : Finset ι :=
  s.filter (fun a => l a ≤ x ∧ x ≤ r a)

theorem act_anti (l r : ι → ℝ) (s : Finset ι) (L : ℝ) (hL : ∀ a ∈ s, l a ≤ L)
    {x y : ℝ} (hx : L ≤ x) (hxy : x ≤ y) : act l r s y ⊆ act l r s x := by
  intro a ha
  simp only [act, Finset.mem_filter] at ha ⊢
  exact ⟨ha.1, le_trans (hL a ha.1) hx, le_trans hxy ha.2.2⟩

theorem coloring_strong (l r : ι → ℝ) (m : ℕ) (hm : 0 < m) (s : Finset ι) :
    ∃ col : ι → Fin m, ∀ x : ℝ,
      min m (act l r s x).card ≤ ((act l r s x).image col).card := by
  induction s using Finset.induction_on_max_value l with
  | empty => exact ⟨fun _ => ⟨0, hm⟩, fun x => by simp [act]⟩
  | insert a s ha hmax ih =>
    obtain ⟨col, hcol⟩ := ih
    -- a free colour for the new interval
    have hfree : ∃ c : Fin m, ∀ x, l a ≤ x → (act l r s x).card < m →
        c ∉ (act l r s x).image col := by
      let C := s.powerset.filter (fun t => ∃ x, l a ≤ x ∧ act l r s x = t ∧ t.card < m)
      by_cases hC : C.Nonempty
      · obtain ⟨U, hU, hUmax⟩ := Finset.exists_max_image C Finset.card hC
        obtain ⟨x', hx'L, hUx', hcard⟩ := (Finset.mem_filter.1 hU).2
        subst hUx'
        have hlt : ((act l r s x').image col).card < (Finset.univ : Finset (Fin m)).card := by
          simpa using lt_of_le_of_lt Finset.card_image_le hcard
        obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        refine ⟨c, fun x hxL hxm => ?_⟩
        have hsub : act l r s x ⊆ act l r s x' := by
          rcases le_total x' x with h | h
          · exact act_anti l r s (l a) hmax hx'L h
          · have h1 : act l r s x' ⊆ act l r s x := act_anti l r s (l a) hmax hxL h
            have hxC : act l r s x ∈ C := by
              refine Finset.mem_filter.2 ⟨?_, x, hxL, rfl, hxm⟩
              exact Finset.mem_powerset.2 (Finset.filter_subset _ _)
            have h2 := hUmax _ hxC
            exact (Finset.eq_of_subset_of_card_le h1 h2).symm.subset
        exact fun hmem => hc (Finset.image_subset_image hsub hmem)
      · refine ⟨⟨0, hm⟩, fun x hxL hxm => ?_⟩
        exfalso; apply hC
        refine ⟨act l r s x, Finset.mem_filter.2 ⟨?_, x, hxL, rfl, hxm⟩⟩
        exact Finset.mem_powerset.2 (Finset.filter_subset _ _)
    obtain ⟨c, hc⟩ := hfree
    refine ⟨Function.update col a c, fun x => ?_⟩
    have hna : ∀ t ⊆ s, t.image (Function.update col a c) = t.image col := by
      intro t ht
      apply Finset.image_congr
      intro b hb
      have : b ≠ a := fun h => ha (h ▸ ht hb)
      simp [Function.update_of_ne this]
    have hact_s : act l r s x ⊆ s := Finset.filter_subset _ _
    by_cases hx : l a ≤ x ∧ x ≤ r a
    · have hins : act l r (insert a s) x = insert a (act l r s x) := by
        simp [act, Finset.filter_insert, hx]
      have hanot : a ∉ act l r s x := fun h => ha (hact_s h)
      rw [hins, Finset.image_insert, Function.update_self, hna _ hact_s,
        Finset.card_insert_of_notMem hanot]
      by_cases hbig : m ≤ (act l r s x).card
      · have := hcol x
        rw [min_eq_left hbig] at this
        rw [min_eq_left (by omega)]
        exact le_trans this (Finset.card_le_card (Finset.subset_insert _ _))
      · rw [not_le] at hbig
        have h1 := hcol x
        rw [min_eq_right hbig.le] at h1
        have h2 : ((act l r s x).image col).card = (act l r s x).card :=
          le_antisymm Finset.card_image_le h1
        rw [Finset.card_insert_of_notMem (hc x hx.1 hbig), h2]
        exact min_le_right _ _
    · have hins : act l r (insert a s) x = act l r s x := by
        simp [act, Finset.filter_insert, hx]
      rw [hins, hna _ hact_s]
      exact hcol x

/-- **Interval colouring lemma** (basis.md §4). -/
theorem interval_coloring (l r : ι → ℝ) (m : ℕ) (hm : 0 < m) (s : Finset ι) :
    ∃ col : ι → Fin m, ∀ x : ℝ, m ≤ (act l r s x).card →
      ∀ c : Fin m, ∃ a ∈ act l r s x, col a = c := by
  obtain ⟨col, hcol⟩ := coloring_strong l r m hm s
  refine ⟨col, fun x hx c => ?_⟩
  have h := hcol x
  rw [min_eq_left hx] at h
  have huniv : (act l r s x).image col = Finset.univ :=
    Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by simpa using h))
  have : c ∈ (act l r s x).image col := huniv ▸ Finset.mem_univ c
  simpa using this

end B2
