import Basis.Asm.Assign7

/-! # Stage D, part 8: counting pieces (Lemma 4.3 ⇒ 5.2), the bridge to `Gd`, first selection -/

namespace Basis
open Classical MeasureTheory

namespace Asg

/-- generic piece count over a family of pairs (Lemma 4.3 summed) -/
lemma count_ge (P : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (A B Hf WL WH : (ℕ × ℕ) → (ℕ × ℕ) → ℝ)
    (hH : ∀ e ∈ P, 0 < Hf e.1 e.2) (s : ℝ) :
    ∑ e ∈ P, (max 0 (min (B e.1 e.2) (s - WL e.1 e.2) - max (A e.1 e.2) (s - WH e.1 e.2)) /
      Hf e.1 e.2 - 2) ≤
    ((B2.act (fun i : Idx => Kl (A i.1 i.2.1) (Hf i.1 i.2.1) i.2.2 ⟨WL i.1 i.2.1, 0, 0⟩)
      (fun i : Idx => Kr (A i.1 i.2.1) (Hf i.1 i.2.1) i.2.2 ⟨0, WH i.1 i.2.1, 0⟩)
      (P.biUnion (fun e => (Finset.range ⌊(B e.1 e.2 - A e.1 e.2) / Hf e.1 e.2⌋₊).image
        (fun r => (e.1, e.2, r)))) s).card : ℝ) := by
  set G := P.biUnion (fun e => (goodPieces (A e.1 e.2) (B e.1 e.2) (Hf e.1 e.2)
    (s - WH e.1 e.2) (s - WL e.1 e.2)).image (fun r => (e.1, e.2, r)))
  have hsub : G ⊆ B2.act (fun i : Idx => Kl (A i.1 i.2.1) (Hf i.1 i.2.1) i.2.2 ⟨WL i.1 i.2.1, 0, 0⟩)
      (fun i : Idx => Kr (A i.1 i.2.1) (Hf i.1 i.2.1) i.2.2 ⟨0, WH i.1 i.2.1, 0⟩)
      (P.biUnion (fun e => (Finset.range ⌊(B e.1 e.2 - A e.1 e.2) / Hf e.1 e.2⌋₊).image
        (fun r => (e.1, e.2, r)))) s := by
    intro x hx
    simp only [G, Finset.mem_biUnion, Finset.mem_image, goodPieces, Finset.mem_filter,
      Finset.mem_range] at hx
    obtain ⟨e, he, r, ⟨hr, h1, h2⟩, rfl⟩ := hx
    unfold B2.act; rw [Finset.mem_filter]
    refine ⟨Finset.mem_biUnion.2 ⟨e, he, Finset.mem_image.2 ⟨r, Finset.mem_range.2 hr, rfl⟩⟩, ?_, ?_⟩
    · simp only [Kl]; linarith
    · simp only [Kr]; linarith
  have hcard : (G.card : ℝ) = ∑ e ∈ P, ((goodPieces (A e.1 e.2) (B e.1 e.2) (Hf e.1 e.2)
      (s - WH e.1 e.2) (s - WL e.1 e.2)).card : ℝ) := by
    rw [Finset.card_biUnion]
    · push_cast
      refine Finset.sum_congr rfl (fun e _ => ?_)
      rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
    · intro x _ y _ hxy
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz hz'
      simp only [Finset.mem_image] at hz hz'
      obtain ⟨r, -, rfl⟩ := hz
      obtain ⟨r', -, h⟩ := hz'
      simp only [Prod.mk.injEq] at h
      exact hxy (Prod.ext h.1.symm h.2.1.symm)
  refine le_trans ?_ (le_trans (le_of_eq hcard.symm) (by exact_mod_cast Finset.card_le_card hsub))
  refine Finset.sum_le_sum (fun e he => ?_)
  have hp := piece_count (A e.1 e.2) (B e.1 e.2) (Hf e.1 e.2) (s - WH e.1 e.2) (s - WL e.1 e.2)
    (hH e he)
  have h0 : (0:ℝ) ≤ (goodPieces (A e.1 e.2) (B e.1 e.2) (Hf e.1 e.2) (s - WH e.1 e.2)
    (s - WL e.1 e.2)).card := Nat.cast_nonneg _
  rcases le_total 0 (min (B e.1 e.2) (s - WL e.1 e.2) - max (A e.1 e.2) (s - WH e.1 e.2)) with
    hc | hc
  · rw [max_eq_right hc]; exact hp
  · rw [max_eq_left hc, zero_div]; linarith

namespace ACtx
variable (C : ACtx)

/-! ## bridge between `LV` and flattened vertices -/

def fl {c : ℕ} (v : LV C.hRL C.p C.b c) : ℕ × ℕ := (v.1, v.2.1)

lemma fl_vld {c : ℕ} (v : LV C.hRL C.p C.b c) : C.vld c (C.fl v) := v.2.2

lemma st_fl {c : ℕ} (v : LV C.hRL C.p C.b c) : C.st c (C.fl v) = (C.L c).o.st v := by
  rw [C.st_eq (C.fl_vld v)]; rfl

lemma ad_fl {c : ℕ} (v w : LV C.hRL C.p C.b c) : C.ad c (C.fl v) (C.fl w) ↔ (C.L c).o.adj v w :=
  ⟨fun ⟨_, _, ha⟩ => ha, fun ha => ⟨v.2.2, w.2.2, ha⟩⟩

lemma fl_inj {c : ℕ} {v w : LV C.hRL C.p C.b c} (h : C.fl v = C.fl w) : v = w := by
  obtain ⟨k, a⟩ := v; obtain ⟨k', a'⟩ := w
  simp only [fl, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  rw [Fin.ext h]

lemma par_fl (i : ℕ) (v : LV C.hRL C.p C.b (i+1)) (hv : Basis.inB C.p C.b i v.1) :
    C.fl (parentV C.hRL C.p C.b i v hv) = C.par i (C.fl v) := by
  have e : C.pin (i+1) (C.fl v) = ((lay C.hRL C.p C.b (i+1)).o.par v.1 v.2).val := by
    unfold pin; rw [dif_pos (show (C.fl v).2 < C.nO (i + 1) (C.fl v).1 from C.fl_vld v)]; rfl
  unfold par; rw [e]; rfl

lemma elig_iff {i n : ℕ} (v w : LV C.hRL C.p C.b i) :
    Elig C.hRL C.p C.b i n v w ↔ C.el i n (C.fl v) (C.fl w) := by
  unfold Elig el
  rw [C.st_fl, C.st_fl, C.ad_fl]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  cases i with
  | zero => simp only [ParentOK, true_iff]; intro ℓ h; omega
  | succ i =>
    simp only [ParentOK]
    constructor
    · intro h ℓ hℓ hv hw
      obtain rfl : i = ℓ := by omega
      have := (C.ad_fl _ _).2 (h hv hw)
      rw [← C.par_fl i v hv, ← C.par_fl i w hw]; exact this
    · intro h hv hw
      have := h i rfl hv hw
      rw [← C.par_fl i v hv, ← C.par_fl i w hw] at this
      exact (C.ad_fl _ _).1 this

lemma ori_total {c : ℕ} {u w : ℕ × ℕ} (h : u ≠ w) : C.ori c u w ∨ C.ori c w u := by
  unfold ori
  by_cases h1 : C.inB c u.1 <;> by_cases h2 : C.inB c w.1
  · rcases lt_trichotomy u.1 w.1 with h3 | h3 | h3
    · exact Or.inl (Or.inr ⟨by tauto, Or.inl h3⟩)
    · rcases lt_trichotomy u.2 w.2 with h4 | h4 | h4
      · exact Or.inl (Or.inr ⟨by tauto, Or.inr ⟨h3, h4⟩⟩)
      · exact absurd (Prod.ext h3 h4) h
      · exact Or.inr (Or.inr ⟨by tauto, Or.inr ⟨h3.symm, h4⟩⟩)
    · exact Or.inr (Or.inr ⟨by tauto, Or.inl h3⟩)
  · exact Or.inl (Or.inl ⟨h1, h2⟩)
  · exact Or.inr (Or.inl ⟨h2, h1⟩)
  · rcases lt_trichotomy u.1 w.1 with h3 | h3 | h3
    · exact Or.inl (Or.inr ⟨by tauto, Or.inl h3⟩)
    · rcases lt_trichotomy u.2 w.2 with h4 | h4 | h4
      · exact Or.inl (Or.inr ⟨by tauto, Or.inr ⟨h3, h4⟩⟩)
      · exact absurd (Prod.ext h3 h4) h
      · exact Or.inr (Or.inr ⟨by tauto, Or.inr ⟨h3.symm, h4⟩⟩)
    · exact Or.inr (Or.inr ⟨by tauto, Or.inl h3⟩)

/-- primary edges of layer `i`, sum annulus `n`, bucket `β` -/
noncomputable def Ebk (i n β : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (C.win i n ×ˢ C.win i n).filter (fun e => C.pe i n e.1 e.2 ∧ C.eb i e.1 e.2 = β)

lemma mem_win (H : C.Hyp) {i n : ℕ} {u : ℕ × ℕ} (hu : C.vld i u) (h1 : u.1 ≤ n)
    (h2 : n ≤ u.1 + C.I i + 1) : u ∈ C.win i n := by
  simp only [win, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  exact ⟨u.1, ⟨by omega, h1⟩, u.2, hu, rfl⟩

lemma conv_ne_zero {a b : Step} {s : ℝ} (h : a.conv b s ≠ 0) :
    a.lo + b.lo < s ∧ s < a.hi + b.hi := by
  by_contra hc
  rw [not_and_or, not_lt, not_lt] at hc
  exact h (Step.conv_eq_zero_of_not_mem a b hc)

/-- `G_n(s)` is at most the sum over the primary edges of the bucket of `s` -/
lemma Gd_le (H : C.Hyp) {i n : ℕ} (hP : C.Prim i n) (s : ℝ) :
    Gd C.hRL C.p C.b i n s ≤
      ∑ e ∈ C.Ebk i n (C.bk i s), (C.st i e.1).conv (C.st i e.2) s := by
  set f : LV C.hRL C.p C.b i → LV C.hRL C.p C.b i → ℝ :=
    fun v w => ((lay C.hRL C.p C.b i).o.st v).conv ((lay C.hRL C.p C.b i).o.st w) s
  have hsplit : ∀ v w, (if Elig C.hRL C.p C.b i n v w then f v w / 2 else 0) =
      (if Elig C.hRL C.p C.b i n v w ∧ C.ori i (C.fl v) (C.fl w) then f v w / 2 else 0) +
      (if Elig C.hRL C.p C.b i n w v ∧ C.ori i (C.fl w) (C.fl v) then f w v / 2 else 0) := by
    intro v w
    have hfs : f w v = f v w := Step.conv_comm _ _ _
    by_cases hE : Elig C.hRL C.p C.b i n v w
    · have hE' : Elig C.hRL C.p C.b i n w v := by
        rw [C.elig_iff] at hE ⊢; exact C.el_symm H hE
      have hne : C.fl v ≠ C.fl w := C.ad_ne H ((C.elig_iff v w).1 hE).1
      rcases C.ori_total hne with ho | ho
      · rw [if_pos hE, if_pos ⟨hE, ho⟩, if_neg (fun h => C.ori_asymm ho h.2)]; ring
      · rw [if_pos hE, if_neg (fun h => C.ori_asymm ho h.2), if_pos ⟨hE', ho⟩, hfs]; ring
    · have hE' : ¬ Elig C.hRL C.p C.b i n w v := by
        rw [C.elig_iff] at hE ⊢; exact fun h => hE (C.el_symm H h)
      rw [if_neg hE, if_neg (fun h => hE h.1), if_neg (fun h => hE' h.1)]; ring
  have hGd : Gd C.hRL C.p C.b i n s = ∑ v ∈ vset C.hRL C.p C.b i, ∑ w ∈ vset C.hRL C.p C.b i,
      (if Elig C.hRL C.p C.b i n v w ∧ C.ori i (C.fl v) (C.fl w) then f v w else 0) := by
    unfold Gd
    simp_rw [show ∀ v w, (if Elig C.hRL C.p C.b i n v w then
      ((lay C.hRL C.p C.b i).o.st v).conv ((lay C.hRL C.p C.b i).o.st w) s / 2 else 0) =
      (if Elig C.hRL C.p C.b i n v w then f v w / 2 else 0) from fun _ _ => rfl, hsplit,
      Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun v w => if Elig C.hRL C.p C.b i n w v ∧
      C.ori i (C.fl w) (C.fl v) then f w v / 2 else 0)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    split_ifs <;> ring
  rw [hGd, ← Finset.sum_product']
  rw [← Finset.sum_filter]
  set T := ((vset C.hRL C.p C.b i ×ˢ vset C.hRL C.p C.b i).filter
    (fun x => Elig C.hRL C.p C.b i n x.1 x.2 ∧ C.ori i (C.fl x.1) (C.fl x.2)))
  have hnn : ∀ e : (ℕ × ℕ) × (ℕ × ℕ), C.vld i e.1 → C.vld i e.2 →
      0 ≤ (C.st i e.1).conv (C.st i e.2) s := fun e h1 h2 =>
    Step.conv_nonneg (C.d_pos H h1).le (C.d_pos H h2).le s
  calc ∑ x ∈ T, f x.1 x.2 = ∑ x ∈ T.filter (fun x => f x.1 x.2 ≠ 0), f x.1 x.2 := by
        rw [Finset.sum_filter_ne_zero]
    _ = ∑ e ∈ (T.filter (fun x => f x.1 x.2 ≠ 0)).image (fun x => (C.fl x.1, C.fl x.2)),
          (C.st i e.1).conv (C.st i e.2) s := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl (fun x _ => ?_)
          simp only [f, C.st_fl]
        · intro x _ y _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (C.fl_inj h.1) (C.fl_inj h.2)
    _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro e he
          simp only [Finset.mem_image, Finset.mem_filter, T, Finset.mem_product] at he
          obtain ⟨x, ⟨⟨-, hE, ho⟩, hf⟩, rfl⟩ := he
          rw [C.elig_iff] at hE
          obtain ⟨a1, a2, a3, a4⟩ := C.el_ann H hE
          simp only [Ebk, Finset.mem_filter, Finset.mem_product]
          refine ⟨⟨C.mem_win H (C.fl_vld _) a1 a3, C.mem_win H (C.fl_vld _) a2 a4⟩,
            ⟨hP, hE, ho⟩, ?_⟩
          simp only [f, ← C.st_fl] at hf
          obtain ⟨b1, b2⟩ := conv_ne_zero hf
          exact (C.bk_edge H hE.1 b1.le b2.le).symm
        · intro e he _
          simp only [Ebk, Finset.mem_filter, Finset.mem_product] at he
          exact hnn e (C.ad_vld he.2.1.2.1.1).1 (C.ad_vld he.2.1.2.1.1).2

end ACtx
end Asg
end Basis
