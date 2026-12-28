import Basis.Arith.Lem

namespace Basis
namespace Arith
open Finset

namespace Ctx
variable (C : Ctx)

/-- all steps before `n` are good -/
def HG (n : ℕ) (g : ℕ → Ch) : Prop := ∀ w < n, C.Good w (trunc w g)

variable {C}

lemma HG.vok {n : ℕ} {g : ℕ → Ch} (hg : C.HG n g) {w : ℕ} (hw : w < n) : C.VOK w (g w) := by
  have := (hg w hw).v; rwa [trunc_of_le g le_rfl] at this

lemma HG.dl {n : ℕ} {g : ℕ → Ch} (hg : C.HG n g) {w w' : ℕ} (hw : w < n) (hw' : w' < n)
    (hb : w ∈ C.ball2 w') (hne : w ≠ w') : (g w).l ≠ (g w').l := by
  rcases lt_or_gt_of_ne hne with h | h
  · have := (hg w' hw').dl w hb h
    rw [trunc_of_le g le_rfl, trunc_of_le g h.le] at this; exact this.symm
  · have := (hg w hw).dl w' (C.mem_ball2_symm hb) h
    rwa [trunc_of_le g le_rfl, trunc_of_le g h.le] at this

lemma HG.dq {n : ℕ} {g : ℕ → Ch} (hg : C.HG n g) {w w' : ℕ} (hw : w < n) (hw' : w' < n)
    (hb : w ∈ C.S.nbr w') {q : ℕ} (hq : q = (g w).q1 ∨ q = (g w).q2)
    (hq' : q = (g w').q1 ∨ q = (g w').q2) : False := by
  have hne : w ≠ w' := fun e => C.hB.irrefl w (by rw [e] at hb ⊢; exact hb)
  rcases lt_or_gt_of_ne hne with h | h
  · have := (hg w' hw').dq w hb h
    rw [trunc_of_le g le_rfl, trunc_of_le g h.le] at this
    rcases hq with rfl | rfl <;> rcases hq' with e | e <;> tauto
  · have := (hg w hw).dq w' (C.hB.symm _ _ hb) h
    rw [trunc_of_le g le_rfl, trunc_of_le g h.le] at this
    rcases hq with rfl | rfl <;> rcases hq' with e | e <;> tauto

/-- `l_w ∤ D z y` for `w ≠ y` within distance 2 -/
lemma HG.ndvd {n : ℕ} {g : ℕ → Ch} (hg : C.HG n g) {w y : ℕ} (z : ℕ) (hw : w < n) (hy : y < n)
    (hb : w ∈ C.ball2 y) (hne : w ≠ y) : ¬ (g w).l ∣ C.D g z y := by
  have hvw := hg.vok hw
  have hc := C.cls_ball2 (C.mem_ball2_symm hb)
  exact C.ndvdD z (hg.vok hy) hvw.lp (VOK.l_gt_Pm C hvw hc) (VOK.l_gt_Qm C hvw hc)
    (hg.dl hw hy hb hne)

/-! ### choice of the tuning pair -/

lemma choose_q {n : ℕ} (g : ℕ → Ch) : ∃ c1 c2, c1 < C.p.K (C.S.cls n) ∧ c2 < C.p.K (C.S.cls n) ∧
    c1 ≠ c2 ∧ ∀ w ∈ C.S.nbr n, ∀ i ∈ ({c1, c2} : Finset ℕ),
      C.p.tp (C.S.cls n) i ≠ (g w).q1 ∧ C.p.tp (C.S.cls n) i ≠ (g w).q2 := by
  classical
  set j := C.S.cls n
  set Ex : Finset ℕ := (C.S.nbr n).biUnion (fun w => {(g w).q1, (g w).q2}) with hEx
  have hEc : Ex.card ≤ 2 * C.p.Δ j := by
    calc Ex.card ≤ (C.S.nbr n).card * 2 :=
          card_biUnion_le_card_mul _ _ _ (fun w _ => card_le_two)
      _ ≤ 2 * C.p.Δ j := by have h' : (C.S.nbr n).card ≤ C.p.Δ j := C.hB.deg n; omega
  have hB : ((range (C.p.K j)).filter (fun c => C.p.tp j c ∈ Ex)).card ≤ Ex.card :=
    card_le_card_of_injOn (C.p.tp j) (fun c hc => (mem_filter.1 hc).2)
      (fun a _ b _ e => C.p.tp_inj j e)
  have hsum := card_filter_add_card_filter_not (s := range (C.p.K j))
    (fun c => C.p.tp j c ∈ Ex)
  rw [card_range] at hsum
  have hGc : 1 < ((range (C.p.K j)).filter (fun c => ¬ C.p.tp j c ∈ Ex)).card := by
    have : C.p.K j = 2 * C.p.Δ j + 2 := rfl
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 hGc
  rw [mem_filter, mem_range] at ha hb
  refine ⟨a, b, ha.1, hb.1, hab, fun w hw i hi => ?_⟩
  have hnot : C.p.tp j i ∉ Ex := by
    rcases mem_insert.1 hi with rfl | hi
    · exact ha.2
    · rw [mem_singleton] at hi; subst hi; exact hb.2
  constructor <;> intro e <;> apply hnot <;> rw [hEx, mem_biUnion] <;> exact ⟨w, hw, by simp [e]⟩

/-! ### the relation difference (one variable changed) -/

lemma Rel_sub {ℓ n z : ℕ} {g1 g2 : ℕ → Ch} (h : C.ι z → ℤ) (y0 : C.ι z) (hy0 : y0.1 = n)
    (hg : ∀ y, y ≠ n → g1 y = g2 y) :
    C.Rel ℓ g1 z h - C.Rel ℓ g2 z h = (h y0 : ZMod ℓ) * (C.sg z y0 : ZMod ℓ) *
      (((C.D g1 z y0 : ZMod ℓ))⁻¹ - ((C.D g2 z y0 : ZMod ℓ))⁻¹) := by
  unfold Rel
  rw [← sum_sub_distrib, sum_eq_single y0]
  · ring
  · intro y _ hy
    have : y.1 ≠ n := fun e => hy (Subtype.ext (e.trans hy0.symm))
    unfold D N; rw [hg _ this]; ring
  · intro h; exact absurd (mem_univ _) h

end Ctx
end Arith
end Basis
