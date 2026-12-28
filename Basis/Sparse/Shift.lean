import Basis.Sparse.Diff

/-! # (S4): shifted differences (proof.md §S (S4)). -/

namespace Basis.Sparse
open Finset Function
open scoped Pointwise

namespace Params
variable (S : Params)

lemma shift_aux {F : Type*} [CommRing F] (a b a' b' Δ : F) (h : a - -b + Δ = a' - -b') :
    a' + b' = a + b + Δ := by linear_combination -h

/-- the `R`-component of a shift -/
noncomputable def qR (q : ZMod S.Q) : ZMod S.R := S.e q none

/-- the local shift event at position `h` -/
def shE (q : ZMod S.Q) (h : Fin S.D) (ω : Fin S.D → ℕ × ℕ) : Prop :=
  shiftE (S.r h) (S.g h) (S.e q (some h))
    (kap S.r (S.ext (S.fx ω)) (S.ext (S.fy ω)) ((S.qR q).val : ℤ) h) (ω h).1 (ω h).2

lemma ext_update_lt (ω : Fin S.D → ℕ × ℕ) (k : Fin S.D) (a : ℕ × ℕ) {i : ℕ} (hi : i < k) :
    S.ext (S.fx (update ω k a)) i = S.ext (S.fx ω) i ∧
    S.ext (S.fy (update ω k a)) i = S.ext (S.fy ω) i := by
  have hiD : i < S.D := lt_trans hi k.2
  simp only [S.ext_val _ hiD, fx, fy]
  have : (⟨i, hiD⟩ : Fin S.D) ≠ k := fun h => by rw [← h] at hi; exact lt_irrefl _ hi
  rw [update_of_ne this]; exact ⟨rfl, rfl⟩

lemma shE_update_lt (q : ZMod S.Q) (ω : Fin S.D → ℕ × ℕ) (k : Fin S.D) (a : ℕ × ℕ)
    {h : Fin S.D} (hh : h < k) : S.shE q h (update ω k a) ↔ S.shE q h ω := by
  have hne : h ≠ k := ne_of_lt hh
  unfold shE
  rw [update_of_ne hne,
    kap_congr _ _ (S.ext (S.fx ω)) (S.ext (S.fy ω)) _ _
      (fun i hi => (S.ext_update_lt ω k a (lt_trans hi hh)).1)
      (fun i hi => (S.ext_update_lt ω k a (lt_trans hi hh)).2)]

lemma shE_update_self (q : ZMod S.Q) (ω : Fin S.D → ℕ × ℕ) (k : Fin S.D) (a : ℕ × ℕ) :
    S.shE q k (update ω k a) ↔ shiftE (S.r k) (S.g k) (S.e q (some k))
      (kap S.r (S.ext (S.fx ω)) (S.ext (S.fy ω)) ((S.qR q).val : ℤ) k) a.1 a.2 := by
  unfold shE
  rw [update_self,
    kap_congr _ _ (S.ext (S.fx ω)) (S.ext (S.fy ω)) _ _
      (fun i hi => (S.ext_update_lt ω k a hi).1) (fun i hi => (S.ext_update_lt ω k a hi).2)]

lemma Om_update {ω : Fin S.D → ℕ × ℕ} (hω : ω ∈ S.Om) (k : Fin S.D) {a : ℕ × ℕ}
    (ha : a ∈ range (S.r k) ×ˢ range (S.r k)) : update ω k a ∈ S.Om := by
  rw [Om, Fintype.mem_piFinset] at hω ⊢
  intro h
  by_cases hh : h = k
  · subst hh; rw [update_self]; exact ha
  · rw [update_of_ne hh]; exact hω h

open Classical in
/-- iterated conditional bound over the positions `[s0, s0 + w)` -/
theorem iter_bound (q : ZMod S.Q) (s0 wm : ℕ)
    (hloc : ∀ k : Fin S.D, s0 ≤ k → (k : ℕ) < s0 + wm → ∀ ω ∈ S.Om,
      #{ab ∈ range (S.r k) ×ˢ range (S.r k) | shiftE (S.r k) (S.g k) (S.e q (some k))
        (kap S.r (S.ext (S.fx ω)) (S.ext (S.fy ω)) ((S.qR q).val : ℤ) k)
          ab.1 ab.2} * 8 ≤ 7 * #(range (S.r k) ×ˢ range (S.r k))) :
    ∀ w ≤ wm, s0 + w ≤ S.D →
      #{ω ∈ S.Om | ∀ h : Fin S.D, s0 ≤ h → (h : ℕ) < s0 + w → S.shE q h ω} * 8 ^ w ≤
        7 ^ w * #S.Om := by
  intro w
  induction w with
  | zero =>
    intro _ _
    simp only [pow_zero, mul_one, one_mul]
    exact card_le_card (filter_subset _ _)
  | succ w ih =>
    intro hwm hw
    have ih' := ih (by omega) (by omega)
    set k : Fin S.D := ⟨s0 + w, by omega⟩ with hk
    set F := {ω ∈ S.Om | ∀ h : Fin S.D, s0 ≤ h → (h : ℕ) < s0 + w → S.shE q h ω} with hF
    set G := {ω ∈ S.Om | S.shE q k ω} with hG
    have hFG : {ω ∈ S.Om | ∀ h : Fin S.D, s0 ≤ h → (h : ℕ) < s0 + (w + 1) → S.shE q h ω} =
        F ∩ G := by
      ext ω
      simp only [hF, hG, mem_inter, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun h a b => h2 h a (by omega)⟩, h1, h2 k (by simp [hk]) (by simp [hk])⟩
      · rintro ⟨⟨h1, h2⟩, -, h3⟩
        refine ⟨h1, fun h a b => ?_⟩
        by_cases hb : (h : ℕ) < s0 + w
        · exact h2 h a hb
        · have : h = k := Fin.ext (by simp [hk]; omega)
          rw [this]; exact h3
    have hslice := card_inter_slice (fun h : Fin S.D => range (S.r h) ×ˢ range (S.r h)) k F G
      (fun ω hω => (Finset.mem_filter.1 hω).1)
      (fun ω hω a ha => by
        have hω' := Finset.mem_filter.1 hω
        refine Finset.mem_filter.2 ⟨S.Om_update hω'.1 k ha, fun h h1 h2 => ?_⟩
        rw [S.shE_update_lt q ω k a (by rw [Fin.lt_def]; simp [hk]; omega)]
        exact hω'.2 h h1 h2)
      7 8 (fun ω hω => by
        have hω' := Finset.mem_filter.1 hω
        refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (hloc k (by simp [hk]) (by simp [hk]; omega) ω hω'.1)
        intro ab hab
        have hab' := Finset.mem_filter.1 hab
        refine Finset.mem_filter.2 ⟨hab'.1, ?_⟩
        exact (S.shE_update_self q ω k ab).1 (Finset.mem_filter.1 hab'.2).2)
    rw [hFG]
    calc #(F ∩ G) * 8 ^ (w + 1) = (#(F ∩ G) * 8) * 8 ^ w := by ring
      _ ≤ (7 * #F) * 8 ^ w := Nat.mul_le_mul_right _ hslice
      _ = 7 * (#F * 8 ^ w) := by ring
      _ ≤ 7 * (7 ^ w * #S.Om) := Nat.mul_le_mul_left _ ih'
      _ = 7 ^ (w + 1) * #S.Om := by ring

open Classical in
/-- **(S4)** for one shift `q` that is nonzero at every position of block `(i, j)`. -/
theorem shift_bound {i j : ℕ} (hi : i < S.t) (hj : j < S.t) (hij : i ≠ j) (q : ZMod S.Q)
    (hq : ∀ h : Fin S.D, S.blk h = i * S.t + j → S.e q (some h) ≠ 0) :
    #{ω ∈ S.Om | ∃ ω' ∈ S.Om, S.elem i (S.fx ω) - S.elem j (S.fy ω) + q =
      S.elem i (S.fx ω') - S.elem j (S.fy ω')} * 8 ^ S.L ≤ 7 ^ S.L * #S.Om := by
  set n0 := i * S.t + j with hn0
  have hn0t : n0 < S.t * S.t := by
    have : (i + 1) * S.t ≤ S.t * S.t := Nat.mul_le_mul_right _ hi
    rw [add_mul] at this; omega
  have hn0k : n0 / S.t = i := by
    rw [hn0, show i * S.t + j = j + S.t * i by ring, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt hj, zero_add]
  have hn0l : n0 % S.t = j := by
    rw [hn0, show i * S.t + j = j + S.t * i by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  have hend : n0 * S.L + S.L ≤ S.D := by
    have : (n0 + 1) * S.L ≤ S.t * S.t * S.L := Nat.mul_le_mul_right _ hn0t
    rw [add_mul, one_mul] at this; exact this
  have hblk : ∀ h : Fin S.D, (n0 * S.L ≤ h ∧ (h : ℕ) < n0 * S.L + S.L) ↔ S.blk h = n0 := by
    intro h
    constructor
    · rintro ⟨h1, h2⟩
      have := S.blk_add (n := n0) (w := h - n0 * S.L) (by omega)
      rwa [Nat.add_sub_cancel' h1] at this
    · intro hb
      have := S.pos_eq h
      have := S.pk_lt h; have := S.cd_lt h
      have : (S.pk h + 1) * S.d ≤ S.L := Nat.mul_le_mul_right _ (S.pk_lt h)
      rw [hb] at *
      constructor
      · omega
      · rw [add_mul] at this; omega
  -- reduction to the local events
  have hsub : {ω ∈ S.Om | ∃ ω' ∈ S.Om, S.elem i (S.fx ω) - S.elem j (S.fy ω) + q =
      S.elem i (S.fx ω') - S.elem j (S.fy ω')} ⊆
      {ω ∈ S.Om | ∀ h : Fin S.D, n0 * S.L ≤ h → (h : ℕ) < n0 * S.L + S.L → S.shE q h ω} := by
    intro ω hω
    obtain ⟨hω1, ω', hω', heq⟩ := Finset.mem_filter.1 hω
    refine Finset.mem_filter.2 ⟨hω1, fun h h1 h2 => ?_⟩
    have hdig : ∀ (z : Fin S.D → ℕ × ℕ), z ∈ S.Om → ∀ k < S.D,
        S.ext (S.fx z) k < S.r k ∧ S.ext (S.fy z) k < S.r k := by
      intro z hz k hk
      have := Fintype.mem_piFinset.1 hz ⟨k, hk⟩
      rw [mem_product, mem_range, mem_range] at this
      simp only [S.ext_val _ hk, fx, fy]; exact this
    -- R-component
    have hR := congrFun (congrArg S.e heq) none
    rw [map_add, map_sub, map_sub, Pi.add_apply, Pi.sub_apply, Pi.sub_apply, e_elem_none,
      e_elem_none, e_elem_none, e_elem_none] at hR
    set qv : ℤ := ((S.qR q).val : ℤ) with hqv
    have hdvd : (rho S.r S.D : ℤ) ∣ ((low S.r (S.ext (S.fx ω')) S.D : ℤ) -
        low S.r (S.ext (S.fy ω')) S.D) - ((low S.r (S.ext (S.fx ω)) S.D : ℤ) -
        low S.r (S.ext (S.fy ω)) S.D + qv) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      haveI : NeZero S.R := ⟨S.R_pos.ne'⟩
      have hq' : ((qv : ℤ) : ZMod (rho S.r S.D)) = S.qR q := by
        rw [hqv]; push_cast; exact ZMod.natCast_zmod_val (S.qR q)
      push_cast
      rw [hq']
      have hR' : ((low S.r (S.ext (S.fx ω)) S.D : ℕ) : ZMod S.R) - low S.r (S.ext (S.fy ω)) S.D +
          S.qR q =
          ((low S.r (S.ext (S.fx ω')) S.D : ℕ) : ZMod S.R) - low S.r (S.ext (S.fy ω')) S.D := hR
      show ((low S.r (S.ext (S.fx ω')) S.D : ℕ) : ZMod S.R) - low S.r (S.ext (S.fy ω')) S.D -
        (((low S.r (S.ext (S.fx ω)) S.D : ℕ) : ZMod S.R) - low S.r (S.ext (S.fy ω)) S.D +
          S.qR q) = 0
      rw [hR', sub_self]
    obtain ⟨e, he, hdk⟩ := borrow S.r_pos S.D _ _ _ _ (fun k hk => (hdig ω hω1 k hk).1)
      (fun k hk => (hdig ω hω1 k hk).2) (fun k hk => (hdig ω' hω' k hk).1)
      (fun k hk => (hdig ω' hω' k hk).2) qv hdvd h h.2
    -- p-component
    have hP := congrFun (congrArg S.e heq) (some h)
    rw [map_add, map_sub, map_sub, Pi.add_apply, Pi.sub_apply, Pi.sub_apply, e_elem_some,
      e_elem_some, e_elem_some, e_elem_some] at hP
    have hb := (hblk h).1 ⟨h1, h2⟩
    have hbk : S.bk h = i := by rw [bk, hb, hn0k]
    have hbl : S.bl h = j := by rw [bl, hb, hn0l]
    have hne : S.bk h ≠ S.bl h := by rw [hbk, hbl]; exact hij
    rw [S.pc_pos _ hne hbk.symm, S.pc_pos _ hne hbk.symm, S.pc_neg _ hne hbl.symm,
      S.pc_neg _ hne hbl.symm] at hP
    simp only [S.ext_val _ h.2, fx, fy, Fin.eta] at hP hdk
    have hd' := hdig ω' hω' h h.2
    simp only [S.ext_val _ h.2, fx, fy, Fin.eta] at hd'
    refine ⟨(ω' h).1, hd'.1, (ω' h).2, hd'.2, e, he, hdk, ?_⟩
    exact shift_aux _ _ _ _ _ hP
  have hloc : ∀ k : Fin S.D, n0 * S.L ≤ k → (k : ℕ) < n0 * S.L + S.L → ∀ ω ∈ S.Om,
      #{ab ∈ range (S.r k) ×ˢ range (S.r k) | shiftE (S.r k) (S.g k) (S.e q (some k))
        (kap S.r (S.ext (S.fx ω)) (S.ext (S.fy ω)) ((S.qR q).val : ℤ) k)
          ab.1 ab.2} * 8 ≤ 7 * #(range (S.r k) ×ˢ range (S.r k)) := by
    intro k hk hk2 ω _
    haveI : Fact (S.p k).Prime := ⟨S.hprime k⟩
    exact shift_slice (by have := S.hP1 k k.2; have := S.hP13; omega) (S.r_add_one k)
      (S.hg k k.2) _ (hq k ((hblk k).1 ⟨hk, hk2⟩))
  have := S.iter_bound q (n0 * S.L) S.L hloc S.L le_rfl hend
  exact le_trans (Nat.mul_le_mul_right _ (card_le_card hsub)) this

end Params

end Basis.Sparse
