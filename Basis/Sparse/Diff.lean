import Basis.Sparse.S2

/-! # (S3): difference sets (proof.md §S (S3)). -/

namespace Basis.Sparse
open Finset
open scoped Pointwise

namespace Params
variable (S : Params)

/-- `pc` only depends on the digits of its own block -/
lemma pc_congr (i : ℕ) (x x' : ℕ → ℕ) {k : ℕ} (hk : k < S.D)
    (h : ∀ k' < S.D, S.blk k' = S.blk k → x k' = x' k') : S.pc i x k = S.pc i x' k := by
  by_cases hs : S.spec i k
  · obtain ⟨h1, h2⟩ := hs
    have hxk := h k hk rfl
    rcases h2 with h2 | h2
    · rw [S.pc_pos x h1 h2, S.pc_pos x' h1 h2, hxk]
    · rw [S.pc_neg x h1 h2, S.pc_neg x' h1 h2, hxk]
  · apply S.pc_echo_congr hs
    intro c' hc'
    have hpv := prv_lt (π := S.pk k) S.np_pos
    have hbl := S.blk_lt hk
    apply h _ (S.pos_lt hbl hpv hc')
    exact (S.decode hpv hc').1

lemma card_image_le_of_factor {α β γ : Type*} [DecidableEq β] [DecidableEq γ] (s : Finset α)
    (f : α → β) (φ : α → γ) (h : ∀ x ∈ s, ∀ y ∈ s, φ x = φ y → f x = f y) :
    #(s.image f) ≤ #(s.image φ) := by
  classical
  rcases s.eq_empty_or_nonempty with hs | ⟨x0, hx0⟩
  · simp [hs]
  let g : β → α := fun z => if hz : ∃ x ∈ s, f x = z then hz.choose else x0
  have hg : ∀ z ∈ s.image f, g z ∈ s ∧ f (g z) = z := by
    intro z hz
    have hz' : ∃ x ∈ s, f x = z := by simpa using hz
    simp only [g, dif_pos hz']
    exact hz'.choose_spec
  apply card_le_card_of_injOn (fun z => φ (g z))
  · intro z hz; exact mem_image_of_mem _ (hg z hz).1
  · intro z1 h1 z2 h2 he
    rw [← (hg z1 h1).2, ← (hg z2 h2).2]
    exact h _ (hg z1 h1).1 _ (hg z2 h2).1 he

lemma card_le_pairs (r : ℕ) : #{ab ∈ range r ×ˢ range r | ab.1 ≤ ab.2} * 2 ≤ r * (r + 1) := by
  set F := {ab ∈ range r ×ˢ range r | ab.1 ≤ ab.2}
  set G := F.image Prod.swap
  have hG : #G = #F := card_image_of_injective _ Prod.swap_injective
  have hU : #(F ∪ G) ≤ r * r := by
    have : F ∪ G ⊆ range r ×ˢ range r := by
      intro ab hab
      rcases mem_union.1 hab with h | h
      · exact (mem_filter.1 h).1
      · obtain ⟨cd, hcd, rfl⟩ := mem_image.1 h
        have := (mem_filter.1 hcd).1
        rw [mem_product] at this ⊢; exact ⟨this.2, this.1⟩
    simpa using card_le_card this
  have hI : #(F ∩ G) ≤ r := by
    have : F ∩ G ⊆ (range r).image (fun a => (a, a)) := by
      intro ab hab
      obtain ⟨h1, h2⟩ := mem_inter.1 hab
      obtain ⟨cd, hcd, rfl⟩ := mem_image.1 h2
      have a1 := mem_filter.1 h1; have a2 := mem_filter.1 hcd
      simp only [Prod.fst_swap, Prod.snd_swap] at a1
      rw [mem_product] at a2
      exact mem_image.2 ⟨cd.2, a2.1.2, by ext <;> simp <;> omega⟩
    exact (card_le_card this).trans card_image_le |>.trans (by simp)
  have := card_union_add_card_inter F G
  nlinarith

/-- **(S3), i ≠ j** -/
theorem diff_ne {i j : ℕ} (hi : i < S.t) (hj : j < S.t) (hij : i ≠ j) :
    #(S.Sset i - S.Sset j) * 2 ^ S.L ≤ S.Q := by
  classical
  set n0 := i * S.t + j with hn0
  have hn0t : n0 < S.t * S.t := by
    have : (i + 1) * S.t ≤ S.t * S.t := Nat.mul_le_mul_right _ hi
    rw [add_mul] at this; omega
  have hn0k : n0 / S.t = i := by
    rw [hn0, show i * S.t + j = j + S.t * i by ring, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt hj, zero_add]
  have hn0l : n0 % S.t = j := by
    rw [hn0, show i * S.t + j = j + S.t * i by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  let f : (Fin S.D → ℕ × ℕ) → ZMod S.Q := fun ω => S.elem i (S.fx ω) - S.elem j (S.fy ω)
  let φ : (Fin S.D → ℕ × ℕ) → (Fin S.D → ℕ × ℕ) := fun ω h =>
    if S.blk h = n0 then (min (ω h).1 (S.r h - 1 - (ω h).2), max (ω h).1 (S.r h - 1 - (ω h).2))
    else ω h
  -- the difference set is the image of `f`
  have hsub : S.Sset i - S.Sset j ⊆ S.Om.image f := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.1 hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
    refine mem_image.2 ⟨fun h => (x h, y h), ?_, rfl⟩
    simp only [Om, Fintype.mem_piFinset, mem_product]
    exact fun h => ⟨Fintype.mem_piFinset.1 hx h, Fintype.mem_piFinset.1 hy h⟩
  -- factorisation
  have hfac : ∀ ω ∈ S.Om, ∀ ω' ∈ S.Om, φ ω = φ ω' → f ω = f ω' := by
    intro ω hω ω' hω' he
    apply S.e.injective
    have hb : ∀ h : Fin S.D, (ω h).1 < S.r h ∧ (ω h).2 < S.r h ∧ (ω' h).1 < S.r h ∧
        (ω' h).2 < S.r h := fun h => by
      have := Fintype.mem_piFinset.1 hω h; have := Fintype.mem_piFinset.1 hω' h
      simp only [mem_product, mem_range] at *; omega
    have hpt : ∀ h : Fin S.D, (S.blk h = n0 → ((ω h).1 = (ω' h).1 ∧ (ω h).2 = (ω' h).2) ∨
        ((ω h).1 = S.r h - 1 - (ω' h).2 ∧ S.r h - 1 - (ω h).2 = (ω' h).1)) ∧
        (S.blk h ≠ n0 → (ω h).1 = (ω' h).1 ∧ (ω h).2 = (ω' h).2) := by
      intro h
      have e := congrFun he h
      have := hb h
      constructor
      · intro hh
        simp only [φ, if_pos hh, Prod.mk.injEq] at e
        omega
      · intro hh
        simp only [φ, if_neg hh] at e
        rw [e]; exact ⟨rfl, rfl⟩
    funext o
    rcases o with _ | h
    · show S.e (S.elem i (S.fx ω) - S.elem j (S.fy ω)) none =
        S.e (S.elem i (S.fx ω') - S.elem j (S.fy ω')) none
      rw [map_sub, map_sub, Pi.sub_apply, Pi.sub_apply, e_elem_none, e_elem_none, e_elem_none,
        e_elem_none]
      have : ∀ k ∈ range S.D, S.ext (S.fx ω) k * rho S.r k + S.ext (S.fy ω') k * rho S.r k =
          S.ext (S.fx ω') k * rho S.r k + S.ext (S.fy ω) k * rho S.r k := by
        intro k hk
        have hk' := mem_range.1 hk
        simp only [S.ext_val _ hk', fx, fy]
        have h1 := hpt ⟨k, hk'⟩; have h2 := hb ⟨k, hk'⟩
        rw [← add_mul, ← add_mul]; congr 1
        by_cases hh : S.blk k = n0
        · have := h1.1 hh; omega
        · have := h1.2 hh; omega
      have h2 := sum_congr rfl this
      rw [sum_add_distrib, sum_add_distrib] at h2
      have h3 : ((low S.r (S.ext (S.fx ω)) S.D : ℕ) : ZMod S.R) + low S.r (S.ext (S.fy ω')) S.D =
          ((low S.r (S.ext (S.fx ω')) S.D : ℕ) : ZMod S.R) + low S.r (S.ext (S.fy ω)) S.D := by
        unfold low; rw [← Nat.cast_add, ← Nat.cast_add, h2]
      show ((low S.r (S.ext (S.fx ω)) S.D : ℕ) : ZMod S.R) - low S.r (S.ext (S.fy ω)) S.D =
        ((low S.r (S.ext (S.fx ω')) S.D : ℕ) : ZMod S.R) - low S.r (S.ext (S.fy ω')) S.D
      linear_combination h3
    · show S.e (S.elem i (S.fx ω) - S.elem j (S.fy ω)) (some h) =
        S.e (S.elem i (S.fx ω') - S.elem j (S.fy ω')) (some h)
      rw [map_sub, map_sub, Pi.sub_apply, Pi.sub_apply, e_elem_some, e_elem_some, e_elem_some,
        e_elem_some]
      by_cases hh : S.blk h = n0
      · have hbk : S.bk h = i := by rw [bk, hh, hn0k]
        have hbl : S.bl h = j := by rw [bl, hh, hn0l]
        have hne : S.bk h ≠ S.bl h := by rw [hbk, hbl]; exact hij
        rw [S.pc_pos _ hne hbk.symm, S.pc_pos _ hne hbk.symm, S.pc_neg _ hne hbl.symm,
          S.pc_neg _ hne hbl.symm]
        simp only [S.ext_val _ h.2, fx, fy, Fin.eta]
        rcases (hpt h).1 hh with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [e1, e2]
        · have := hb h
          have e3 : S.r h - 1 - (ω h).2 = (ω' h).1 := e2
          have e4 : (ω h).1 = S.r h - 1 - (ω' h).2 := e1
          rw [e3, e4]
          show (S.g h ^ (S.r h - 1 - (ω' h).2) - -(S.g h ^ (ω' h).1) : ZMod (S.p h)) =
            S.g h ^ (ω' h).1 - -(S.g h ^ (S.r h - 1 - (ω' h).2))
          ring
      · have hc : ∀ k' < S.D, S.blk k' = S.blk h →
            S.ext (S.fx ω) k' = S.ext (S.fx ω') k' ∧ S.ext (S.fy ω) k' = S.ext (S.fy ω') k' := by
          intro k' hk' hbk
          simp only [S.ext_val _ hk', fx, fy]
          exact (hpt ⟨k', hk'⟩).2 (by simp only; rw [hbk]; exact hh)
        rw [S.pc_congr i _ _ h.2 (fun k' hk' hb => (hc k' hk' hb).1),
          S.pc_congr j _ _ h.2 (fun k' hk' hb => (hc k' hk' hb).2)]
  -- counting
  set T : Fin S.D → Finset (ℕ × ℕ) := fun h =>
    if S.blk h = n0 then {ab ∈ range (S.r h) ×ˢ range (S.r h) | ab.1 ≤ ab.2}
    else range (S.r h) ×ˢ range (S.r h) with hT
  have himg : S.Om.image φ ⊆ Fintype.piFinset T := by
    intro z hz
    obtain ⟨ω, hω, rfl⟩ := mem_image.1 hz
    rw [Fintype.mem_piFinset]
    intro h
    have := Fintype.mem_piFinset.1 hω h
    rw [mem_product, mem_range, mem_range] at this
    have hr := S.r_pos h
    simp only [φ, hT]
    split_ifs
    · rw [mem_filter, mem_product, mem_range, mem_range]; simp only; omega
    · rw [mem_product, mem_range, mem_range]; exact this
  have hc1 : #(S.Sset i - S.Sset j) ≤ ∏ h, #(T h) :=
    (card_le_card hsub).trans ((card_image_le_of_factor _ f φ hfac).trans
      ((card_le_card himg).trans (Fintype.card_piFinset T).le))
  have hBset : S.L ≤ #(univ.filter fun h : Fin S.D => S.blk h = n0) := by
    have : (range S.L).card ≤ #(univ.filter fun h : Fin S.D => S.blk h = n0) := by
      apply card_le_card_of_injOn (fun w => if hw : w < S.L then
        (⟨n0 * S.L + w, by
          have := S.pos_lt (n := n0) (π := w / S.d) (c := w % S.d) hn0t
            (by rw [Nat.div_lt_iff_lt_mul (by have := S.hd; omega)]; exact hw)
            (Nat.mod_lt _ (by have := S.hd; omega))
          rw [add_assoc, mul_comm (w / S.d), Nat.div_add_mod] at this; exact this⟩ : Fin S.D)
        else ⟨0, by have := S.L_pos; have : 0 < S.t * S.t := by have := S.ht; positivity
                    exact Nat.mul_pos this S.L_pos⟩)
      · intro w hw
        have hw' := mem_range.1 hw
        simp only [dif_pos hw', coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
        exact S.blk_add hw'
      · intro w1 h1 w2 h2 he
        have h1' := mem_range.1 h1; have h2' := mem_range.1 h2
        simp only [dif_pos h1', dif_pos h2', Fin.mk.injEq] at he
        omega
    simpa using this
  have hprod : (∏ h, #(T h)) * 2 ^ #(univ.filter fun h : Fin S.D => S.blk h = n0) ≤ S.Q := by
    rw [Q_eq, R_eq, ← prod_mul_distrib]
    have : (2 : ℕ) ^ #(univ.filter fun h : Fin S.D => S.blk h = n0) =
        ∏ h : Fin S.D, (if S.blk h = n0 then 2 else 1) := by
      rw [prod_ite, prod_const, prod_const_one, mul_one]
    rw [this, ← prod_mul_distrib]
    apply prod_le_prod'
    intro h _
    have hp := S.r_add_one h
    simp only [hT]
    split_ifs
    · have := card_le_pairs (S.r h); rw [← hp]; linarith
    · rw [card_product, card_range, mul_one, ← hp]; nlinarith
  calc #(S.Sset i - S.Sset j) * 2 ^ S.L ≤ (∏ h, #(T h)) *
      2 ^ #(univ.filter fun h : Fin S.D => S.blk h = n0) :=
        Nat.mul_le_mul hc1 (Nat.pow_le_pow_right (by norm_num) hBset)
    _ ≤ S.Q := hprod

/-- **(S3), i = j**: a blank position kills all differences. -/
theorem diff_eq {i : ℕ} (hi : i < S.t) {h0 : Fin S.D} (hb : ¬ S.spec i h0)
    (hpk : S.pk h0 = 2 * i) : #(S.Sset i - S.Sset i) * S.p h0 ≤ S.Q := by
  classical
  haveI : ∀ o, NeZero (S.a o) := fun o => ⟨by
    rcases o with _ | h
    · exact S.R_pos.ne'
    · have := S.p_two_le h; show S.p h ≠ 0; omega⟩
  have hsub : (S.Sset i - S.Sset i).image S.e ⊆
      {g ∈ Fintype.piFinset (fun o : Option (Fin S.D) => (univ : Finset (ZMod (S.a o)))) |
        g (some h0) = 0} := by
    intro g hg
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hg
    obtain ⟨a, ha, b, hb', rfl⟩ := mem_sub.1 hz
    obtain ⟨x, -, rfl⟩ := mem_image.1 ha
    obtain ⟨y, -, rfl⟩ := mem_image.1 hb'
    rw [mem_filter]
    refine ⟨by simp, ?_⟩
    rw [map_sub, Pi.sub_apply, e_elem_some, e_elem_some, S.pc_blank _ hb (Or.inl hpk),
      S.pc_blank _ hb (Or.inl hpk)]
    exact sub_self _
  have h1 := card_le_card hsub
  rw [card_image_of_injective _ S.e.injective] at h1
  have h1' := Fintype.card_filter_piFinset_eq_of_mem
    (fun o : Option (Fin S.D) => (univ : Finset (ZMod (S.a o)))) (some h0)
    (mem_univ (0 : ZMod (S.a (some h0))))
  replace h1 := h1.trans (le_of_eq (by convert h1'))
  have h2 : (∏ o ∈ univ.erase (some h0), #(univ : Finset (ZMod (S.a o)))) * S.p h0 = S.Q := by
    rw [Q, ← mul_prod_erase univ S.a (mem_univ (some h0)), mul_comm]
    congr 1
    · exact prod_congr rfl fun o _ => by rw [card_univ, ZMod.card]
  calc #(S.Sset i - S.Sset i) * S.p h0 ≤
      (∏ o ∈ univ.erase (some h0), #(univ : Finset (ZMod (S.a o)))) * S.p h0 :=
        Nat.mul_le_mul_right _ h1
    _ = S.Q := h2

end Params

end Basis.Sparse
