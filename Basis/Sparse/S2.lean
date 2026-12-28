import Basis.Sparse.Recovery

/-! # (S2): good pairs are recovered; colliding pairs ≤ 2·#bad; #bad is small. -/

namespace Basis.Sparse
open Finset

namespace Params
variable (S : Params)

def fx (ω : Fin S.D → ℕ × ℕ) : Fin S.D → ℕ := fun h => (ω h).1
def fy (ω : Fin S.D → ℕ × ℕ) : Fin S.D → ℕ := fun h => (ω h).2

/-- good pairs (proof.md §S (S2), with margins at every position) -/
def good (i j : ℕ) (ω : Fin S.D → ℕ × ℕ) : Prop :=
  ∀ h : Fin S.D, S.m ≤ (ω h).1 ∧ (ω h).1 + S.m < S.r h ∧ S.m ≤ (ω h).2 ∧ (ω h).2 + S.m < S.r h ∧
    ((S.blk h = i * S.t + j ∨ S.blk h = j * S.t + i) → ((ω h).1 + (ω h).2) % S.r h ≠ S.r h - 1)

lemma ext_val (z : Fin S.D → ℕ) {k : ℕ} (hk : k < S.D) : S.ext z k = z ⟨k, hk⟩ := by
  simp [ext, hk]

theorem recover {i j : ℕ} (hi : i < S.t) (hj : j < S.t) (hij : i ≠ j)
    {ω ω' : Fin S.D → ℕ × ℕ} (hg : S.good i j ω) (hg' : S.good i j ω')
    (hsum : S.elem i (S.fx ω) + S.elem j (S.fy ω) = S.elem i (S.fx ω') + S.elem j (S.fy ω')) :
    ω = ω' := by
  set X := S.ext (S.fx ω) with hXd
  set Y := S.ext (S.fy ω) with hYd
  set X' := S.ext (S.fx ω') with hX'd
  set Y' := S.ext (S.fy ω') with hY'd
  have hX : ∀ k < S.D, S.m ≤ X k ∧ X k + S.m < S.r k := fun k hk => by
    rw [hXd, ext_val _ _ hk]; exact ⟨(hg ⟨k, hk⟩).1, (hg ⟨k, hk⟩).2.1⟩
  have hY : ∀ k < S.D, S.m ≤ Y k ∧ Y k + S.m < S.r k := fun k hk => by
    rw [hYd, ext_val _ _ hk]; exact ⟨(hg ⟨k, hk⟩).2.2.1, (hg ⟨k, hk⟩).2.2.2.1⟩
  have hX' : ∀ k < S.D, S.m ≤ X' k ∧ X' k + S.m < S.r k := fun k hk => by
    rw [hX'd, ext_val _ _ hk]; exact ⟨(hg' ⟨k, hk⟩).1, (hg' ⟨k, hk⟩).2.1⟩
  have hY' : ∀ k < S.D, S.m ≤ Y' k ∧ Y' k + S.m < S.r k := fun k hk => by
    rw [hY'd, ext_val _ _ hk]; exact ⟨(hg' ⟨k, hk⟩).2.2.1, (hg' ⟨k, hk⟩).2.2.2.1⟩
  have hs : ∀ k < S.D, (S.blk k = i * S.t + j ∨ S.blk k = j * S.t + i) →
      (X k + Y k) % S.r k ≠ S.r k - 1 := fun k hk hb => by
    rw [hXd, hYd, ext_val _ _ hk, ext_val _ _ hk]; exact (hg ⟨k, hk⟩).2.2.2.2 hb
  have hpk : ∀ k < S.D, S.pc i X k + S.pc j Y k = S.pc i X' k + S.pc j Y' k := by
    intro k hk
    have := congrFun (congrArg S.e hsum) (some ⟨k, hk⟩)
    simp only [map_add, Pi.add_apply, e_elem_some] at this
    exact this
  have hR := congrFun (congrArg S.e hsum) none
  simp only [map_add, Pi.add_apply, e_elem_none] at hR
  have hR' : ((low S.r X S.D : ℕ) : ZMod (rho S.r S.D)) + ((low S.r Y S.D : ℕ) : ZMod (rho S.r S.D)) =
      ((low S.r X' S.D : ℕ) : ZMod (rho S.r S.D)) + ((low S.r Y' S.D : ℕ) : ZMod (rho S.r S.D)) := hR
  have hdvd : (rho S.r S.D : ℤ) ∣ ∑ k ∈ range S.D,
      (((X k : ℤ) - X' k) + ((Y k : ℤ) - Y' k)) * rho S.r k := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have : ∑ k ∈ range S.D, (((X k : ℤ) - X' k) + ((Y k : ℤ) - Y' k)) * rho S.r k =
        (((low S.r X S.D : ℕ) : ℤ) + ((low S.r Y S.D : ℕ) : ℤ)) -
        (((low S.r X' S.D : ℕ) : ℤ) + ((low S.r Y' S.D : ℕ) : ℤ)) := by
      simp only [low]; push_cast
      simp only [add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]; ring
    rw [this]; push_cast; rw [hR', sub_self]
  obtain ⟨c, hc0, hcb, hrec⟩ := carry S.r_pos S.D
    (fun k => ((X k : ℤ) - X' k) + ((Y k : ℤ) - Y' k)) (fun k hk => by
      have := hX k hk; have := hX' k hk; have := hY k hk; have := hY' k hk
      rw [abs_le]; constructor <;> omega) hdvd
  have key : ∀ n ≤ S.t * S.t, ∀ k < n * S.L, X k = X' k ∧ Y k = Y' k := by
    intro n
    induction n with
    | zero => intro _ k hk; simp at hk
    | succ n ih =>
      intro hn k hk
      have ih' := ih (by omega)
      have hcn : c (n * S.L) = 0 := by
        apply carry_zero_of hc0 hrec S.r_pos (n * S.L)
        · have : (n + 1) * S.L ≤ S.t * S.t * S.L := Nat.mul_le_mul_right _ hn
          rw [add_mul] at this; show _ ≤ S.t * S.t * S.L; omega
        · intro i' hi'
          obtain ⟨h1, h2⟩ := ih' i' hi'
          show ((X i' : ℤ) - X' i') + ((Y i' : ℤ) - Y' i') = 0
          rw [h1, h2]; ring
      by_cases hk' : k < n * S.L
      · exact ih' k hk'
      · have := S.block_claim hi hj hij X Y X' Y' hX hY hX' hY' hs hpk c hcb hrec (by omega) hcn
          (k - n * S.L) (by rw [add_mul] at hk; omega)
        rwa [Nat.add_sub_cancel' (by omega)] at this
  funext h
  have := key (S.t * S.t) le_rfl h h.2
  rw [hXd, hYd, hX'd, hY'd, ext_val _ _ h.2, ext_val _ _ h.2, ext_val _ _ h.2,
    ext_val _ _ h.2] at this
  exact Prod.ext this.1 this.2

open Classical in
/-- colliding pairs `≤ 2 #bad` -/
theorem collide_le {i j : ℕ} (hi : i < S.t) (hj : j < S.t) (hij : i ≠ j) :
    #{ω ∈ S.Om | ∃ ω' ∈ S.Om, ω' ≠ ω ∧
      S.elem i (S.fx ω') + S.elem j (S.fy ω') = S.elem i (S.fx ω) + S.elem j (S.fy ω)} ≤
    2 * #{ω ∈ S.Om | ¬ S.good i j ω} := by
  set Cs := {ω ∈ S.Om | ∃ ω' ∈ S.Om, ω' ≠ ω ∧
      S.elem i (S.fx ω') + S.elem j (S.fy ω') = S.elem i (S.fx ω) + S.elem j (S.fy ω)}
  set Bd := {ω ∈ S.Om | ¬ S.good i j ω}
  have h1 : #Cs ≤ #(Cs.filter (fun ω => S.good i j ω)) + #Bd := by
    have := card_filter_add_card_filter_not (s := Cs) (fun ω => S.good i j ω)
    have h2 : #(Cs.filter (fun ω => ¬ S.good i j ω)) ≤ #Bd := by
      apply card_le_card; intro ω hω
      simp only [Cs, Bd, mem_filter] at hω ⊢; exact ⟨hω.1.1, hω.2⟩
    omega
  have h3 : #(Cs.filter (fun ω => S.good i j ω)) ≤ #Bd := by
    have hpart : ∀ ω ∈ Cs.filter (fun ω => S.good i j ω), ∃ ω' ∈ S.Om, ω' ≠ ω ∧
        S.elem i (S.fx ω') + S.elem j (S.fy ω') = S.elem i (S.fx ω) + S.elem j (S.fy ω) :=
      fun ω hω => by simp only [Cs, mem_filter] at hω; exact hω.1.2
    choose! f hf using hpart
    apply card_le_card_of_injOn f
    · intro ω hω
      obtain ⟨hf1, hf2, hf3⟩ := hf ω hω
      refine Finset.mem_filter.2 ⟨hf1, fun hgd => hf2 ?_⟩
      have hgω : S.good i j ω := (Finset.mem_filter.1 hω).2
      exact S.recover hi hj hij hgd hgω hf3
    · intro ω1 h1 ω2 h2 he
      have g1 : S.good i j ω1 := by simp only [Cs, mem_filter, coe_filter] at h1; exact h1.2
      have g2 : S.good i j ω2 := by simp only [Cs, mem_filter, coe_filter] at h2; exact h2.2
      have e1 := (hf ω1 h1).2.2
      have e2 := (hf ω2 h2).2.2
      rw [he] at e1
      exact S.recover hi hj hij g1 g2 (e1.symm.trans e2)
  omega

/-- bad digit pairs at one position -/
lemma bad_pairs_le (r m : ℕ) (cond : Prop) [Decidable cond] :
    #{ab ∈ range r ×ˢ range r | ¬ (m ≤ ab.1 ∧ ab.1 + m < r ∧ m ≤ ab.2 ∧ ab.2 + m < r ∧
      (cond → (ab.1 + ab.2) % r ≠ r - 1))} ≤ (4 * m + 1) * r := by
  have hsub : {ab ∈ range r ×ˢ range r | ¬ (m ≤ ab.1 ∧ ab.1 + m < r ∧ m ≤ ab.2 ∧ ab.2 + m < r ∧
      (cond → (ab.1 + ab.2) % r ≠ r - 1))} ⊆
      (range m ×ˢ range r ∪ Ico (r - m) r ×ˢ range r) ∪ (range r ×ˢ range m ∪ range r ×ˢ Ico (r - m) r)
        ∪ {ab ∈ range r ×ˢ range r | (ab.1 + ab.2) % r = r - 1} := by
    intro ab hab
    rw [Finset.mem_filter, mem_product, mem_range, mem_range] at hab
    simp only [mem_union, mem_product, mem_range, mem_Ico, Finset.mem_filter]
    by_cases h5 : (ab.1 + ab.2) % r = r - 1
    · right; exact ⟨⟨hab.1.1, hab.1.2⟩, h5⟩
    · left
      have : ¬ (m ≤ ab.1 ∧ ab.1 + m < r ∧ m ≤ ab.2 ∧ ab.2 + m < r) := fun h =>
        hab.2 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun _ => h5⟩
      omega
  refine (card_le_card hsub).trans ?_
  have c1 : #(range m ×ˢ range r) ≤ m * r := by simp
  have c2 : #(Ico (r - m) r ×ˢ range r) ≤ m * r := by
    rw [card_product, Nat.card_Ico, card_range]; exact Nat.mul_le_mul_right _ (by omega)
  have c3 : #(range r ×ˢ range m) ≤ m * r := by simp [mul_comm]
  have c4 : #(range r ×ˢ Ico (r - m) r) ≤ m * r := by
    rw [card_product, Nat.card_Ico, card_range, mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
  have c5 : #{ab ∈ range r ×ˢ range r | (ab.1 + ab.2) % r = r - 1} ≤ r := by
    have : #{ab ∈ range r ×ˢ range r | (ab.1 + ab.2) % r = r - 1} ≤ #(range r) := by
      apply card_le_card_of_injOn Prod.fst
      · intro ab hab
        exact (mem_product.1 (Finset.mem_filter.1 hab).1).1
      · intro ab h1 ab' h2 he
        have h1' := Finset.mem_filter.1 (Finset.mem_coe.1 h1)
        have h2' := Finset.mem_filter.1 (Finset.mem_coe.1 h2)
        rw [mem_product, mem_range, mem_range] at h1' h2'
        have he' : ab.1 = ab'.1 := he
        have : ab.1 + ab.2 ≡ ab.1 + ab'.2 [MOD r] := by
          unfold Nat.ModEq; rw [h1'.2]; rw [he', h2'.2]
        have := Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' _ this) h1'.1.2 h2'.1.2
        exact Prod.ext he' this
    simpa using this
  have := card_union_le (range m ×ˢ range r ∪ Ico (r - m) r ×ˢ range r ∪
    (range r ×ˢ range m ∪ range r ×ˢ Ico (r - m) r))
    {ab ∈ range r ×ˢ range r | (ab.1 + ab.2) % r = r - 1}
  have := card_union_le (range m ×ˢ range r ∪ Ico (r - m) r ×ˢ range r)
    (range r ×ˢ range m ∪ range r ×ˢ Ico (r - m) r)
  have := card_union_le (range m ×ˢ range r) (Ico (r - m) r ×ˢ range r)
  have := card_union_le (range r ×ˢ range m) (range r ×ˢ Ico (r - m) r)
  nlinarith

/-- the bad event at one position -/
def badAt (i j : ℕ) (h : Fin S.D) (ab : ℕ × ℕ) : Prop :=
  ¬ (S.m ≤ ab.1 ∧ ab.1 + S.m < S.r h ∧ S.m ≤ ab.2 ∧ ab.2 + S.m < S.r h ∧
    ((S.blk h = i * S.t + j ∨ S.blk h = j * S.t + i) → (ab.1 + ab.2) % S.r h ≠ S.r h - 1))

open Classical in
/-- `#bad · (P − 1) ≤ D (4m+1) #Ω` -/
theorem bad_le (i j : ℕ) :
    #{ω ∈ S.Om | ¬ S.good i j ω} * (S.P - 1) ≤ S.D * ((4 * S.m + 1) * #S.Om) := by
  have hsub : {ω ∈ S.Om | ¬ S.good i j ω} ⊆
      {ω ∈ S.Om | ∃ h ∈ (univ : Finset (Fin S.D)), S.badAt i j h (ω h)} := by
    intro ω hω
    rw [Finset.mem_filter] at hω ⊢
    refine ⟨hω.1, ?_⟩
    by_contra hne
    push Not at hne
    exact hω.2 fun h => by have := hne h (mem_univ _); unfold badAt at this; push Not at this; exact this
  have h1 : #{ω ∈ S.Om | ¬ S.good i j ω} ≤ ∑ h : Fin S.D, #{ω ∈ S.Om | S.badAt i j h (ω h)} :=
    (card_le_card hsub).trans (by
      convert card_filter_exists_le S.Om univ (fun h ω => S.badAt i j h (ω h)) <;> rfl)
  have h2 : ∀ h : Fin S.D, #{ω ∈ S.Om | S.badAt i j h (ω h)} * (S.P - 1) ≤
      (4 * S.m + 1) * #S.Om := by
    intro h
    have hc := card_coord (fun h : Fin S.D => range (S.r h) ×ˢ range (S.r h)) h
      (S.badAt i j h) (4 * S.m + 1) (S.r h) (by
        have := bad_pairs_le (S.r h) S.m (S.blk h = i * S.t + j ∨ S.blk h = j * S.t + i)
        rw [card_product, card_range]
        have hs : {ab ∈ range (S.r h) ×ˢ range (S.r h) | S.badAt i j h ab} ⊆
            {ab ∈ range (S.r h) ×ˢ range (S.r h) | ¬ (S.m ≤ ab.1 ∧ ab.1 + S.m < S.r h ∧
              S.m ≤ ab.2 ∧ ab.2 + S.m < S.r h ∧
              ((S.blk h = i * S.t + j ∨ S.blk h = j * S.t + i) →
                (ab.1 + ab.2) % S.r h ≠ S.r h - 1))} := by
          intro ab hab; rw [Finset.mem_filter] at hab ⊢; exact hab
        have h3 := (card_le_card hs).trans this
        calc _ ≤ (4 * S.m + 1) * S.r h * S.r h := Nat.mul_le_mul_right _ h3
          _ = _ := by ring)
    have hr : S.P - 1 ≤ S.r h := by have := S.hP1 h h.2; have := S.r_add_one h; omega
    exact (Nat.mul_le_mul_left _ hr).trans hc
  calc #{ω ∈ S.Om | ¬ S.good i j ω} * (S.P - 1) ≤
      (∑ h : Fin S.D, #{ω ∈ S.Om | S.badAt i j h (ω h)}) * (S.P - 1) := Nat.mul_le_mul_right _ h1
    _ = ∑ h : Fin S.D, #{ω ∈ S.Om | S.badAt i j h (ω h)} * (S.P - 1) := sum_mul _ _ _
    _ ≤ ∑ _h : Fin S.D, (4 * S.m + 1) * #S.Om := sum_le_sum fun h _ => h2 h
    _ = _ := by simp

end Params

end Basis.Sparse
