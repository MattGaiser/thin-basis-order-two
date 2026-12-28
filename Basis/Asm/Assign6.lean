import Basis.Asm.Assign5

/-! # Stage D, part 6: chunks, CRT residues, and demands from used pairs (Lemma 6.7 ⇒ (10)) -/

namespace Basis
open Classical MeasureTheory

namespace Asg
namespace ACtx
variable (C : ACtx)

/-! ## chunks -/

lemma lo_mem_bps (c : ℕ) (u : ℕ × ℕ) : (C.st c u).lo ∈ C.bps c u := Finset.mem_insert_self _ _
lemma hi_mem_bps (c : ℕ) (u : ℕ × ℕ) : (C.st c u).hi ∈ C.bps c u :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

lemma bps_range (H : C.Hyp) {c : ℕ} {u : ℕ × ℕ} (hu : C.vld c u) {z : ℝ} (hz : z ∈ C.bps c u) :
    (C.st c u).lo ≤ z ∧ z ≤ (C.st c u).hi := by
  have := (C.st_good H hu).2.1
  simp only [bps, Finset.mem_insert, Finset.mem_filter] at hz
  rcases hz with rfl | rfl | ⟨-, h1, h2⟩
  · exact ⟨le_rfl, this.le⟩
  · exact ⟨this.le, le_rfl⟩
  · exact ⟨h1.le, h2.le⟩

lemma bps_card (H : C.Hyp) {c : ℕ} {u : ℕ × ℕ} (hu : C.vld c u) : 2 ≤ (C.bps c u).card := by
  have h := (C.st_good H hu).2.1
  have : ({(C.st c u).lo, (C.st c u).hi} : Finset ℝ) ⊆ C.bps c u := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact C.lo_mem_bps c u
    · exact C.hi_mem_bps c u
  have := Finset.card_le_card this
  rwa [Finset.card_pair h.ne] at this

lemma mem_bps_of (c : ℕ) (u : ℕ × ℕ) {O : Obj} (hO : O ∈ C.objs c u) {z : ℝ}
    (hz : z ∈ (C.role c u O).bp) (h1 : (C.st c u).lo ≤ z) (h2 : z ≤ (C.st c u).hi) :
    z ∈ C.bps c u := by
  rcases h1.lt_or_eq with h1 | rfl
  · rcases h2.lt_or_eq with h2 | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.2
        ⟨Finset.mem_biUnion.2 ⟨O, hO, hz⟩, h1, h2⟩))
    · exact C.hi_mem_bps c u
  · exact C.lo_mem_bps c u

lemma ept_mem (c : ℕ) (u : ℕ × ℕ) (i : Fin (C.bps c u).card) : C.ept c u i ∈ C.bps c u :=
  Finset.orderEmbOfFin_mem _ _ _

lemma ept_surj (c : ℕ) (u : ℕ × ℕ) {z : ℝ} (hz : z ∈ C.bps c u) :
    ∃ i, C.ept c u i = z := by
  have : z ∈ Set.range (C.ept c u) := by
    unfold ept; rw [Finset.range_orderEmbOfFin]; exact hz
  exact this

lemma ept_zero (H : C.Hyp) {c : ℕ} {u : ℕ × ℕ} (hu : C.vld c u) (i : Fin (C.bps c u).card)
    (hi : i.1 = 0) : C.ept c u i = (C.st c u).lo := by
  have h2 := C.bps_card H hu
  have : i = ⟨0, by omega⟩ := Fin.ext hi
  rw [this]
  unfold ept; rw [Finset.orderEmbOfFin_zero rfl (by omega)]
  refine le_antisymm (Finset.min'_le _ _ (C.lo_mem_bps c u)) ?_
  exact Finset.le_min' _ _ _ (fun z hz => (C.bps_range H hu hz).1)

lemma ept_last (H : C.Hyp) {c : ℕ} {u : ℕ × ℕ} (hu : C.vld c u) (i : Fin (C.bps c u).card)
    (hi : i.1 + 1 = (C.bps c u).card) : C.ept c u i = (C.st c u).hi := by
  have h2 := C.bps_card H hu
  have : i = ⟨(C.bps c u).card - 1, by omega⟩ := Fin.ext (by simp; omega)
  rw [this]
  unfold ept; rw [Finset.orderEmbOfFin_last rfl (by omega)]
  refine le_antisymm ?_ (Finset.le_max' _ _ (C.hi_mem_bps c u))
  exact Finset.max'_le _ _ _ (fun z hz => (C.bps_range H hu hz).2)

lemma ept_lt (c : ℕ) (u : ℕ × ℕ) {i j : Fin (C.bps c u).card} (h : i < j) :
    C.ept c u i < C.ept c u j := (C.ept c u).strictMono h

lemma ept_le_iff (c : ℕ) (u : ℕ × ℕ) {i j : Fin (C.bps c u).card} :
    C.ept c u i ≤ C.ept c u j ↔ i ≤ j := (C.ept c u).le_iff_le

/-- a chunk meeting `(α, β)` (consecutive boundaries) lies inside `[α, β]` -/
lemma chunk_inside (c : ℕ) (u : ℕ × ℕ) {α β : ℝ} (hα : α ∈ C.bps c u) (hβ : β ∈ C.bps c u)
    {i j : Fin (C.bps c u).card} (hij : j.1 = i.1 + 1) (h1 : C.ept c u i < β)
    (h2 : α < C.ept c u j) : α ≤ C.ept c u i ∧ C.ept c u j ≤ β := by
  obtain ⟨a, rfl⟩ := C.ept_surj c u hα
  obtain ⟨b, rfl⟩ := C.ept_surj c u hβ
  rw [(C.ept c u).lt_iff_lt] at h1 h2
  rw [C.ept_le_iff, C.ept_le_iff]
  constructor
  · rw [Fin.lt_def] at h2; rw [Fin.le_def]; omega
  · rw [Fin.lt_def] at h1; rw [Fin.le_def]; omega

lemma chunk_mid {x : ℕ} (hF : C.FinV x) {α β : ℝ} (hα : α ∈ C.bps (dc x) (du x))
    (hβ : β ∈ C.bps (dc x) (du x)) (j : Fin (C.nch x)) (h1 : C.chlo x j < β)
    (h2 : α < C.chhi x j) : α < (C.chlo x j + C.chhi x j) / 2 ∧ (C.chlo x j + C.chhi x j) / 2 < β := by
  simp only [chlo, chhi, dif_pos hF] at h1 h2 ⊢
  have hl := C.ept_lt (dc x) (du x) (i := ⟨j.1, by have := C.nch_lt x hF j; omega⟩)
    (j := ⟨j.1 + 1, C.nch_lt x hF j⟩) (by rw [Fin.lt_def]; simp)
  obtain ⟨k1, k2⟩ := C.chunk_inside (dc x) (du x) hα hβ (i := ⟨j.1, by have := C.nch_lt x hF j; omega⟩)
    (j := ⟨j.1 + 1, C.nch_lt x hF j⟩) rfl h1 h2
  constructor <;> linarith

/-! ## CRT -/

lemma crt_spec (H : C.Hyp) {c : ℕ} {u : ℕ × ℕ} (z : ℝ) {q : ℕ} (hq : q ∈ C.prs c u) :
    C.crt c u z ≡ C.rv c u q z [ZMOD q] := by
  have hP : ∀ q ∈ C.prs c u, q.Prime := fun q hq => C.prs_prime H hq
  have h : (∀ q ∈ C.prs c u, q ≠ 0) ∧
      Set.Pairwise (C.prs c u : Set ℕ) (Function.onFun Nat.Coprime id) :=
    ⟨fun q hq => (hP q hq).ne_zero, fun a ha b hb hab =>
      (Nat.coprime_primes (hP a ha) (hP b hb)).2 hab⟩
  simp only [crt, dif_pos h]
  set k := Nat.chineseRemainderOfFinset (fun q => ((C.rv c u q z) % q).toNat) id (C.prs c u)
    h.1 h.2
  have hk := k.2 q hq
  simp only [id] at hk
  have hq0 : (0:ℤ) < q := by exact_mod_cast (hP q hq).pos
  have e : (((C.rv c u q z % q).toNat : ℕ) : ℤ) = C.rv c u q z % q :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hq0.ne')
  have := (Int.natCast_modEq_iff.2 hk)
  rw [e] at this
  exact this.trans (Int.mod_modEq _ _)

/-! ## index bookkeeping -/

lemma finV_enc {c : ℕ} {u : ℕ × ℕ} (hu : C.vld c u) (hf : ¬ C.inB c u.1) :
    C.FinV (enc c u.1 u.2) := by
  simp only [FinV, dc_enc, du_enc, Prod.mk.eta]; exact ⟨hu, hf⟩

lemma S_lo {c : ℕ} {u : ℕ × ℕ} (hu : C.vld c u) (hf : ¬ C.inB c u.1) :
    C.S.lo (enc c u.1 u.2) = (C.st c u).lo := by
  simp only [S, if_pos (C.finV_enc hu hf), dc_enc, du_enc, Prod.mk.eta]
lemma S_hi {c : ℕ} {u : ℕ × ℕ} (hu : C.vld c u) (hf : ¬ C.inB c u.1) :
    C.S.hi (enc c u.1 u.2) = (C.st c u).hi := by
  simp only [S, if_pos (C.finV_enc hu hf), dc_enc, du_enc, Prod.mk.eta]
lemma S_t {c : ℕ} {u : ℕ × ℕ} (hu : C.vld c u) (hf : ¬ C.inB c u.1) :
    C.S.t (enc c u.1 u.2) = C.tt c u := by
  simp only [S, if_pos (C.finV_enc hu hf), dc_enc, du_enc, Prod.mk.eta]
lemma S_P {c : ℕ} {u : ℕ × ℕ} (hu : C.vld c u) (hf : ¬ C.inB c u.1) :
    C.S.P (enc c u.1 u.2) = C.PP c u := by
  simp only [S, if_pos (C.finV_enc hu hf), dc_enc, du_enc, Prod.mk.eta]
lemma S_cls {c : ℕ} {u : ℕ × ℕ} (hu : C.vld c u) (hf : ¬ C.inB c u.1) :
    C.S.cls (enc c u.1 u.2) = c := by
  simp only [S, if_pos (C.finV_enc hu hf), dc_enc, du_enc, Prod.mk.eta]
lemma S_nbr {c : ℕ} {u : ℕ × ℕ} (hu : C.vld c u) (hf : ¬ C.inB c u.1) :
    C.S.nbr (enc c u.1 u.2) = C.nbrs c u := by
  simp only [S, if_pos (C.finV_enc hu hf), dc_enc, du_enc, Prod.mk.eta]

lemma Vle (H : C.Hyp) {c c' : ℕ} (h : c' + 1 = c ∨ c' = c ∨ c' = c + 1) :
    (C.cs c').V ≤ Vs C.hRL C.p c := by
  unfold Vs
  rcases h with rfl | rfl | rfl
  · simp only [Nat.add_sub_cancel]; dsimp only [ACtx.cs]; omega
  · dsimp only [ACtx.cs]; omega
  · dsimp only [ACtx.cs]; omega

lemma nbr_of_used (H : C.Hyp) {c c' i n : ℕ} {u v : ℕ × ℕ} (hU : C.UsedAt c u c' v i n)
    (hu : C.vld c u) (hfu : ¬ C.inB c u.1) (hv : C.vld c' v) (hfv : ¬ C.inB c' v.1) :
    enc c' v.1 v.2 ∈ C.S.nbr (enc c u.1 u.2) := by
  rw [C.S_nbr hu hfu]
  obtain ⟨g1, g2, g3, g4⟩ := C.usedAt_near hU
  have hcc : c' + 1 = c ∨ c' = c ∨ c' = c + 1 := by omega
  refine Finset.mem_image.2 ⟨(c', v), Finset.mem_filter.2 ⟨?_, hv, hfv, Or.inl ⟨i, n, hU⟩⟩, rfl⟩
  simp only [nbox, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc,
    Finset.mem_range]
  have hV := lt_of_lt_of_le (lt_of_lt_of_le hv (C.nO_le H c' v.1)) (C.Vle H hcc)
  refine ⟨by omega, ⟨?_, ?_⟩, hV⟩ <;> simp only [ACtx.I, Par.I] at * <;> omega

/-- **Demand from a used pair** (Lemma 6.7 ⇒ condition (10) of `CovSys.Demand`). -/
lemma demand_of (H : C.Hyp) {c c' i n : ℕ} {u v : ℕ × ℕ} (hU : C.UsedAt c u c' v i n)
    (hu : C.vld c u) (hfu : ¬ C.inB c u.1) (hv : C.vld c' v) (hfv : ¬ C.inB c' v.1)
    (s : ℤ) {α β : ℝ} (hab : α < β) (hα : (C.st c u).lo ≤ α) (hβ : β ≤ (C.st c u).hi)
    (hs1 : (s : ℝ) - (C.st c' v).hi ≤ α) (hs2 : β ≤ (s : ℝ) - (C.st c' v).lo)
    (hbα : α ∈ C.bps c u) (hbβ : β ∈ C.bps c u)
    (Q0 : Finset ℕ) (hQ0 : Q0 ⊆ C.prs c u ∩ C.prs c' v)
    (hlen : 1 / ((∏ q ∈ Q0, q : ℕ) * C.tt c u * C.tt c' v) < β - α)
    (hres : ∀ O, C.PairObj c u c' v i n O → ∀ z, α < z → z < β →
      C.rv c u (C.prm O) z ≡ s [ZMOD C.prm O])
    (hres' : ∀ O, C.PairObj c u c' v i n O → ∀ z, C.rv c' v (C.prm O) z ≡ 0 [ZMOD C.prm O]) :
    C.S.Demand s (enc c u.1 u.2) (enc c' v.1 v.2) α β := by
  have hP : ∀ q ∈ C.prs c u ∩ C.prs c' v, q.Prime := fun q hq =>
    C.prs_prime H (Finset.mem_inter.1 hq).1
  have hM : C.S.M (enc c u.1 u.2) (enc c' v.1 v.2) = ∏ q ∈ C.prs c u ∩ C.prs c' v, q := by
    simp only [CovSys.M, C.S_P hu hfu, C.S_P hv hfv, PP]
    exact gcd_prod _ _ (fun q hq => C.prs_prime H hq) (fun q hq => C.prs_prime H hq)
  have hFx := C.finV_enc hu hfu
  have hFy := C.finV_enc hv hfv
  have htx : 0 < C.tt c u := by
    unfold tt; have := C.d_pos H hu; have := C.I_ge H c; positivity
  have hty : 0 < C.tt c' v := by
    unfold tt; have := C.d_pos H hv; have := C.I_ge H c'; positivity
  refine ⟨C.nbr_of_used H hU hu hfu hv hfv, by rw [C.S_lo hu hfu]; exact hα,
    by rw [C.S_hi hu hfu]; exact hβ, by rw [C.S_hi hv hfv]; exact hs1,
    by rw [C.S_lo hv hfv]; exact hs2, ?_, ?_, ?_⟩
  · -- length
    rw [hM, C.S_t hu hfu, C.S_t hv hfv]
    refine lt_of_le_of_lt ?_ hlen
    have h0 : 0 < ∏ q ∈ Q0, q := Finset.prod_pos (fun q hq => (hP q (hQ0 hq)).pos)
    have hd : ∏ q ∈ Q0, q ≤ ∏ q ∈ C.prs c u ∩ C.prs c' v, q :=
      Nat.le_of_dvd (Finset.prod_pos (fun q hq => (hP q hq).pos)) (Finset.prod_dvd_prod_of_subset _ _ _ hQ0)
    have hd' : ((∏ q ∈ Q0, q : ℕ) : ℝ) ≤ ((∏ q ∈ C.prs c u ∩ C.prs c' v, q : ℕ) : ℝ) := by
      exact_mod_cast hd
    have h0' : (0:ℝ) < ((∏ q ∈ Q0, q : ℕ) : ℝ) := by exact_mod_cast h0
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd' htx.le) hty.le
  · -- left chunks
    intro j h1 h2
    rw [hM]
    have hrw : C.S.res (enc c u.1 u.2) j =
        C.crt c u ((C.S.chlo (enc c u.1 u.2) j + C.S.chhi (enc c u.1 u.2) j) / 2) := by
      simp only [S, if_pos hFx, dc_enc, du_enc, Prod.mk.eta]
    rw [hrw]
    have hα' : α ∈ C.bps (dc (enc c u.1 u.2)) (du (enc c u.1 u.2)) := by
      rw [dc_enc, du_enc, Prod.mk.eta]; exact hbα
    have hβ' : β ∈ C.bps (dc (enc c u.1 u.2)) (du (enc c u.1 u.2)) := by
      rw [dc_enc, du_enc, Prod.mk.eta]; exact hbβ
    obtain ⟨k1, k2⟩ := C.chunk_mid hFx hα' hβ' j h1 h2
    refine modEq_prod _ hP (fun q hq => ?_)
    obtain ⟨O, hO, rfl⟩ := C.prs_common H hU hfu hfv (Finset.mem_inter.1 hq).1
      (Finset.mem_inter.1 hq).2
    exact (C.crt_spec H _ (Finset.mem_inter.1 hq).1).trans (hres O hO _ k1 k2)
  · -- right chunks
    intro j
    rw [hM]
    have hrw : C.S.res (enc c' v.1 v.2) j =
        C.crt c' v ((C.S.chlo (enc c' v.1 v.2) j + C.S.chhi (enc c' v.1 v.2) j) / 2) := by
      simp only [S, if_pos hFy, dc_enc, du_enc, Prod.mk.eta]
    rw [hrw]
    refine modEq_prod _ hP (fun q hq => ?_)
    obtain ⟨O, hO, rfl⟩ := C.prs_common H hU hfu hfv (Finset.mem_inter.1 hq).1
      (Finset.mem_inter.1 hq).2
    exact (C.crt_spec H _ (Finset.mem_inter.1 hq).2).trans (hres' O hO _)

end ACtx
end Asg
end Basis
