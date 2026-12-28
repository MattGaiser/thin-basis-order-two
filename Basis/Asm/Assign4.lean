import Basis.Asm.Assign3

/-! # Stage D, part 4: windows, uniqueness of prescriptions (Lemma 6.5), touch characterisation -/

namespace Basis
open Classical MeasureTheory

namespace Asg
namespace ACtx
variable (C : ACtx)

lemma I_succ (ℓ : ℕ) : C.I (ℓ + 1) = C.I ℓ + 1 := by simp only [ACtx.I, Par.I]; omega
@[simp] lemma par_fst (ℓ : ℕ) (u : ℕ × ℕ) : (C.par ℓ u).1 = u.1 := rfl

lemma gw_nonneg (H : C.Hyp) {ℓ : ℕ} {U : ℕ × ℕ} (hU : C.vld ℓ U) : 0 ≤ C.gw ℓ U := by
  obtain ⟨-, h, -⟩ := C.st_good H hU
  unfold gw; exact div_nonneg (by linarith) (Nat.cast_nonneg _)

lemma gw_mul (H : C.Hyp) (ℓ : ℕ) (U : ℕ × ℕ) :
    C.p.Kc ℓ * C.gw ℓ U = (C.st ℓ U).hi - (C.st ℓ U).lo := by
  unfold gw; have : (C.p.Kc ℓ : ℝ) ≠ 0 := by exact_mod_cast (C.Kc_pos H ℓ).ne'
  field_simp

lemma child_in (H : C.Hyp) {ℓ : ℕ} {u : ℕ × ℕ} (hu : C.vld (ℓ+1) u) (hB : C.inB ℓ u.1) :
    (C.st ℓ (C.par ℓ u)).lo ≤ (C.st (ℓ+1) u).lo ∧ (C.st (ℓ+1) u).hi ≤ (C.st ℓ (C.par ℓ u)).hi := by
  obtain ⟨hv, hs, h1, h2⟩ := C.child_facts H hu hB
  have hg := C.gw_nonneg H hv
  have hm := C.gw_mul H ℓ (C.par ℓ u)
  have hs' : ((C.sig ℓ u : ℕ) : ℝ) + 1 ≤ C.p.Kc ℓ := by exact_mod_cast hs
  constructor
  · nlinarith [mul_nonneg (Nat.cast_nonneg (C.sig ℓ u) : (0:ℝ) ≤ C.sig ℓ u) hg]
  · nlinarith [mul_le_mul_of_nonneg_right hs' hg]

lemma ann_in (H : C.Hyp) {ℓ : ℕ} {X Y : ℕ × ℕ} (h : C.ad ℓ X Y) {s : ℝ}
    (h1 : (C.st ℓ X).lo + (C.st ℓ Y).lo ≤ s) (h2 : s ≤ (C.st ℓ X).hi + (C.st ℓ Y).hi) :
    annulus s = annulus ((C.st ℓ X).lo + (C.st ℓ Y).lo) := by
  obtain ⟨hX, hY⟩ := C.ad_vld h
  obtain ⟨a1, -⟩ := C.st_good H hX; obtain ⟨b1, -⟩ := C.st_good H hY
  have p1 : (0:ℝ) < 3 ^ X.1 := by positivity
  have p2 : (0:ℝ) < 3 ^ Y.1 := by positivity
  exact C.bk_ann H (by linarith) (by linarith) (by rw [C.bk_edge H h h1 h2]; rfl)

/-- children of an edge's ends: sum annulus as for the parents -/
lemma child_pair_ann (H : C.Hyp) {ℓ : ℕ} {u y : ℕ × ℕ} (hu : C.vld (ℓ+1) u) (hy : C.vld (ℓ+1) y)
    (hBu : C.inB ℓ u.1) (hBy : C.inB ℓ y.1) (ha : C.ad ℓ (C.par ℓ u) (C.par ℓ y)) :
    annulus ((C.st (ℓ+1) u).lo + (C.st (ℓ+1) y).lo) =
      annulus ((C.st ℓ (C.par ℓ u)).lo + (C.st ℓ (C.par ℓ y)).lo) := by
  obtain ⟨a1, a2⟩ := C.child_in H hu hBu
  obtain ⟨b1, b2⟩ := C.child_in H hy hBy
  obtain ⟨-, c2, -⟩ := C.st_good H hu
  obtain ⟨-, d2, -⟩ := C.st_good H hy
  exact C.ann_in H ha (by linarith) (by linarith)

lemma eb_mem' (H : C.Hyp) {ℓ n : ℕ} {u v : ℕ × ℕ} (h : C.ad ℓ u v)
    (hn : annulus ((C.st ℓ u).lo + (C.st ℓ v).lo) = n) : C.eb ℓ u v ∈ C.bset ℓ n := by
  obtain ⟨hu, hv⟩ := C.ad_vld h
  obtain ⟨a1, -⟩ := C.st_good H hu; obtain ⟨b1, -⟩ := C.st_good H hv
  have p1 : (0:ℝ) < 3 ^ u.1 := by positivity
  have p2 : (0:ℝ) < 3 ^ v.1 := by positivity
  exact (C.bset_spec H ℓ n).2 _ (by linarith) hn

lemma bobj_OK' (H : C.Hyp) {ℓ n : ℕ} {u v : ℕ × ℕ} (h : C.ad ℓ u v)
    (hn : annulus ((C.st ℓ u).lo + (C.st ℓ v).lo) = n) : C.OK (C.bobj ℓ n u v) := by
  unfold OK bobj nsup; simp only
  have := C.bidx_lt H (C.eb_mem' H h hn); dsimp only [ACtx.cs] at *; omega

/-- the two-child pair `(u,y)` has sum annulus `n` -/
lemma tc_ann (H : C.Hyp) {ℓ n : ℕ} {u y : ℕ × ℕ} (hBu : C.inB ℓ u.1) (hBy : C.inB ℓ y.1)
    (ha : C.ad (ℓ+1) u y) (hp : C.el ℓ n (C.par ℓ u) (C.par ℓ y)) :
    annulus ((C.st (ℓ+1) u).lo + (C.st (ℓ+1) y).lo) = n := by
  rw [C.child_pair_ann H (C.ad_vld ha).1 (C.ad_vld ha).2 hBu hBy hp.1, C.el_sum_ann H hp]

/-! ## windows of objects -/

lemma src_win (H : C.Hyp) {c : ℕ} {u : ℕ × ℕ} {O : Obj} {ρ : Role} (h : C.Src c u O ρ) :
    C.OK O ∧ (O.1 + 1 = c ∨ O.1 = c ∨ O.1 = c + 1) ∧ u.1 ≤ O.2.1 ∧ O.2.1 ≤ u.1 + C.I c + 1 := by
  rcases h with ⟨n, z, hp, rfl, -⟩ | ⟨n, z, hp, rfl, -⟩ | ⟨n, z, hp, -, rfl, -⟩ |
    ⟨ℓ, n, Z, rfl, hB, hp, rfl, -⟩ | ⟨ℓ, n, Z, rfl, hB, hp, rfl, -⟩ |
    ⟨ℓ, n, y, rfl, hB, hBy, ha, hp, -, rfl, -⟩ | ⟨ℓ, n, y, rfl, hB, hBy, ha, hp, -, rfl, -⟩ |
    ⟨ℓ, n, Z, rfl, hB, hp, -, -, rfl, -⟩
  · have := C.el_ann H hp.2.1
    exact ⟨C.bobj_OK H hp.2.1, by simp [bobj], by simp [bobj]; omega, by simp [bobj]; omega⟩
  · have := C.el_ann H hp.2.1
    exact ⟨C.bobj_OK H hp.2.1, by simp [bobj], by simp [bobj]; omega, by simp [bobj]; omega⟩
  · have := C.el_ann H hp.2.1
    exact ⟨C.sobj_OK H hp.2.1, by simp [sobj], by simp [sobj]; omega, by simp [sobj]; omega⟩
  · have := C.el_ann H hp.2.1; have := C.I_succ ℓ; simp only [par_fst] at *
    exact ⟨C.bobj_OK H hp.2.1, by simp [bobj], by simp [bobj]; omega, by simp [bobj]; omega⟩
  · have := C.el_ann H hp.2.1; have := C.I_succ ℓ; simp only [par_fst] at *
    exact ⟨C.bobj_OK H hp.2.1, by simp [bobj], by simp [bobj]; omega, by simp [bobj]; omega⟩
  · have := C.el_ann H hp.2.1; have := C.I_succ ℓ; simp only [par_fst] at *
    exact ⟨C.bobj_OK' H ha (C.tc_ann H hB hBy ha hp.2.1), by simp [bobj], by simp [bobj]; omega,
      by simp [bobj]; omega⟩
  · have := C.el_ann H hp.2.1; have := C.I_succ ℓ; simp only [par_fst] at *
    exact ⟨C.bobj_OK' H ha (C.tc_ann H hBy hB ha hp.2.1), by simp [bobj], by simp [bobj]; omega,
      by simp [bobj]; omega⟩
  · have := C.el_ann H hp.2.1; have := C.I_succ ℓ; simp only [par_fst] at *
    exact ⟨C.sobj_OK H hp.2.1, by simp [sobj], by simp [sobj]; omega, by simp [sobj]; omega⟩

lemma mem_objs {c : ℕ} {u : ℕ × ℕ} {O : Obj} :
    O ∈ C.objs c u ↔ O ∈ C.box c u.1 ∧ C.OK O ∧ ∃ ρ, C.Src c u O ρ := by
  simp only [objs, Finset.mem_filter]

lemma mem_objs_of (H : C.Hyp) {c : ℕ} {u : ℕ × ℕ} {O : Obj} {ρ : Role} (h : C.Src c u O ρ) :
    O ∈ C.objs c u := by
  obtain ⟨hk, h1, h2, h3⟩ := C.src_win H h
  refine C.mem_objs.2 ⟨?_, hk, ρ, h⟩
  simp only [box, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc,
    Finset.mem_range]
  unfold OK at hk
  refine ⟨by omega, ⟨h2, h3⟩, ?_⟩
  rcases h1 with h1 | h1 | h1
  · have : O.1 = c - 1 := by omega
    rw [this] at hk; omega
  · rw [h1] at hk; omega
  · rw [h1] at hk; omega

/-- objects of one vertex with equal primes are equal (Lemma 8.2) -/
lemma obj_eq (H : C.Hyp) {c : ℕ} {u : ℕ × ℕ} {O O' : Obj} (hO : O ∈ C.objs c u)
    (hO' : O' ∈ C.objs c u) (he : C.prm O = C.prm O') : O = O' := by
  obtain ⟨-, hk, ρ, hs⟩ := C.mem_objs.1 hO
  obtain ⟨-, hk', ρ', hs'⟩ := C.mem_objs.1 hO'
  obtain ⟨-, h1, h2, h3⟩ := C.src_win H hs
  obtain ⟨-, -, h2', h3'⟩ := C.src_win H hs'
  apply C.prm_inj H hk hk' _ _ he <;> simp only [per, ACtx.I, Par.I] at * <;> omega

/-! ## uniqueness of the prescription per object (Lemma 6.5) -/

lemma tags (H : C.Hyp) {c : ℕ} {u : ℕ × ℕ} {O : Obj} {ρ : Role} (hf : ¬ C.inB c u.1)
    (h : C.Src c u O ρ) :
    (O.1 = c ∧ C.Prim c O.2.1 ∧ O.2.2 < (C.cs c).Nb ∧ (C.SA1 c u O ρ ∨ C.SA2 c u O ρ)) ∨
    (O.1 = c + 1 ∧ C.SA3 c u O ρ) ∨
    (O.1 + 1 = c ∧ (C.SB1 c u O ρ ∨ C.SB2 c u O ρ)) ∨
    (O.1 = c ∧ 1 ≤ c ∧ C.Prim (c - 1) O.2.1 ∧ O.2.2 < (C.cs c).Nb ∧
      (C.SB3 c u O ρ ∨ C.SB4 c u O ρ)) ∨
    (O.1 = c ∧ (C.cs c).Nb ≤ O.2.2 ∧ C.SB5 c u O ρ) := by
  rcases h with h | h | h | h | h | h | h | h
  · left; obtain ⟨n, z, hp, rfl, hρ⟩ := h
    exact ⟨rfl, hp.1, C.bidx_lt H (C.eb_mem H hp.2.1), Or.inl ⟨n, z, hp, rfl, hρ⟩⟩
  · left; obtain ⟨n, z, hp, rfl, hρ⟩ := h
    exact ⟨rfl, hp.1, C.bidx_lt H (C.eb_mem H hp.2.1), Or.inr ⟨n, z, hp, rfl, hρ⟩⟩
  · right; left; obtain ⟨n, z, hp, hz, rfl, hρ⟩ := h
    exact ⟨rfl, n, z, hp, hz, rfl, hρ⟩
  · right; right; left; obtain ⟨ℓ, n, Z, rfl, hB, hp, rfl, hr⟩ := h
    exact ⟨rfl, Or.inl ⟨ℓ, n, Z, rfl, hB, hp, rfl, hr⟩⟩
  · right; right; left; obtain ⟨ℓ, n, Z, rfl, hB, hp, rfl, hr⟩ := h
    exact ⟨rfl, Or.inr ⟨ℓ, n, Z, rfl, hB, hp, rfl, hr⟩⟩
  · right; right; right; left; obtain ⟨ℓ, n, y, rfl, hB, hBy, ha, hp, hr, rfl, hρ⟩ := h
    exact ⟨rfl, by omega, by simpa [bobj] using hp.1,
      C.bidx_lt H (C.eb_mem' H ha (C.tc_ann H hB hBy ha hp.2.1)),
      Or.inl ⟨ℓ, n, y, rfl, hB, hBy, ha, hp, hr, rfl, hρ⟩⟩
  · right; right; right; left; obtain ⟨ℓ, n, y, rfl, hB, hBy, ha, hp, hr, rfl, hρ⟩ := h
    have : C.eb (ℓ+1) y u = C.eb (ℓ+1) u y := C.eb_comm _ _ _
    refine ⟨rfl, by omega, by simpa [bobj] using hp.1, ?_,
      Or.inr ⟨ℓ, n, y, rfl, hB, hBy, ha, hp, hr, rfl, hρ⟩⟩
    exact C.bidx_lt H (C.eb_mem' H ha (C.tc_ann H hBy hB ha hp.2.1))
  · right; right; right; right; obtain ⟨ℓ, n, Z, rfl, hB, hp, hZ, hr, rfl, hρ⟩ := h
    exact ⟨rfl, by simp [sobj], ℓ, n, Z, rfl, hB, hp, hZ, hr, rfl, hρ⟩

lemma uniqA (H : C.Hyp) {c : ℕ} {u : ℕ × ℕ} {O : Obj} {ρ ρ' : Role}
    (h : C.SA1 c u O ρ ∨ C.SA2 c u O ρ) (h' : C.SA1 c u O ρ' ∨ C.SA2 c u O ρ') : ρ = ρ' := by
  rcases h with ⟨n, z, hp, rfl, rfl⟩ | ⟨n, z, hp, rfl, rfl⟩ <;>
    rcases h' with ⟨n', z', hp', hO, rfl⟩ | ⟨n', z', hp', hO, rfl⟩
  · simp only [bobj, Prod.mk.injEq] at hO; obtain ⟨-, rfl, hO⟩ := hO
    have := C.matching H hp.2.1.1 hp'.2.1.1
      (C.bidx_inj (C.eb_mem H hp.2.1) (C.eb_mem H hp'.2.1) hO)
    subst this; rfl
  · simp only [bobj, Prod.mk.injEq] at hO; obtain ⟨-, rfl, hO⟩ := hO
    rw [C.eb_comm c z' u] at hO
    have := C.matching H hp.2.1.1 (C.ad_symm H hp'.2.1.1)
      (C.bidx_inj (C.eb_mem H hp.2.1) (by rw [C.eb_comm]; exact C.eb_mem H hp'.2.1) hO)
    subst this; exact absurd hp'.2.2 (C.ori_asymm hp.2.2)
  · simp only [bobj, Prod.mk.injEq] at hO; obtain ⟨-, rfl, hO⟩ := hO
    rw [C.eb_comm c z u] at hO
    have := C.matching H (C.ad_symm H hp.2.1.1) hp'.2.1.1
      (C.bidx_inj (by rw [C.eb_comm]; exact C.eb_mem H hp.2.1) (C.eb_mem H hp'.2.1) hO)
    subst this; exact absurd hp'.2.2 (C.ori_asymm hp.2.2)
  · rfl

lemma uniqB12 (H : C.Hyp) {c : ℕ} {u : ℕ × ℕ} {O : Obj} {ρ ρ' : Role}
    (h : C.SB1 c u O ρ ∨ C.SB2 c u O ρ) (h' : C.SB1 c u O ρ' ∨ C.SB2 c u O ρ') : ρ = ρ' := by
  rcases h with ⟨ℓ, n, Z, rfl, hB, hp, rfl, rfl⟩ | ⟨ℓ, n, Z, rfl, hB, hp, rfl, rfl⟩ <;>
    rcases h' with ⟨ℓ', n', Z', hc, hB', hp', hO, rfl⟩ | ⟨ℓ', n', Z', hc, hB', hp', hO, rfl⟩ <;>
    obtain rfl : ℓ = ℓ' := by omega
  · simp only [bobj, Prod.mk.injEq] at hO; obtain ⟨-, rfl, hO⟩ := hO
    have := C.matching H hp.2.1.1 hp'.2.1.1
      (C.bidx_inj (C.eb_mem H hp.2.1) (C.eb_mem H hp'.2.1) hO)
    subst this; rfl
  · simp only [bobj, Prod.mk.injEq] at hO; obtain ⟨-, rfl, hO⟩ := hO
    rw [C.eb_comm ℓ Z'] at hO
    have := C.matching H hp.2.1.1 (C.ad_symm H hp'.2.1.1)
      (C.bidx_inj (C.eb_mem H hp.2.1) (by rw [C.eb_comm]; exact C.eb_mem H hp'.2.1) hO)
    subst this; exact absurd hp'.2.2 (C.ori_asymm hp.2.2)
  · simp only [bobj, Prod.mk.injEq] at hO; obtain ⟨-, rfl, hO⟩ := hO
    rw [C.eb_comm ℓ Z] at hO
    have := C.matching H (C.ad_symm H hp.2.1.1) hp'.2.1.1
      (C.bidx_inj (by rw [C.eb_comm]; exact C.eb_mem H hp.2.1) (C.eb_mem H hp'.2.1) hO)
    subst this; exact absurd hp'.2.2 (C.ori_asymm hp.2.2)
  · rfl

lemma uniqB34 (H : C.Hyp) {c : ℕ} {u : ℕ × ℕ} {O : Obj} {ρ ρ' : Role}
    (h : C.SB3 c u O ρ ∨ C.SB4 c u O ρ) (h' : C.SB3 c u O ρ' ∨ C.SB4 c u O ρ') : ρ = ρ' := by
  rcases h with ⟨ℓ, n, y, rfl, hB, hBy, ha, hp, hr, rfl, rfl⟩ |
      ⟨ℓ, n, y, rfl, hB, hBy, ha, hp, hr, rfl, rfl⟩ <;>
    rcases h' with ⟨ℓ', n', y', hc, hB', hBy', ha', hp', hr', hO, rfl⟩ |
      ⟨ℓ', n', y', hc, hB', hBy', ha', hp', hr', hO, rfl⟩ <;>
    obtain rfl : ℓ = ℓ' := by omega
  · simp only [bobj, Prod.mk.injEq] at hO; obtain ⟨-, rfl, hO⟩ := hO
    have := C.matching H ha ha' (C.bidx_inj (C.eb_mem' H ha (C.tc_ann H hB hBy ha hp.2.1))
      (C.eb_mem' H ha' (C.tc_ann H hB' hBy' ha' hp'.2.1)) hO)
    subst this; rfl
  · simp only [bobj, Prod.mk.injEq] at hO; obtain ⟨-, rfl, hO⟩ := hO
    rw [C.eb_comm (ℓ+1) y'] at hO
    have := C.matching H ha (C.ad_symm H ha') (C.bidx_inj
      (C.eb_mem' H ha (C.tc_ann H hB hBy ha hp.2.1))
      (by rw [C.eb_comm]; exact C.eb_mem' H ha' (C.tc_ann H hBy' hB' ha' hp'.2.1)) hO)
    subst this; exact absurd hp'.2.2 (C.ori_asymm hp.2.2)
  · simp only [bobj, Prod.mk.injEq] at hO; obtain ⟨-, rfl, hO⟩ := hO
    rw [C.eb_comm (ℓ+1) y] at hO
    have := C.matching H (C.ad_symm H ha) ha' (C.bidx_inj
      (by rw [C.eb_comm]; exact C.eb_mem' H ha (C.tc_ann H hBy hB ha hp.2.1))
      (C.eb_mem' H ha' (C.tc_ann H hB' hBy' ha' hp'.2.1)) hO)
    subst this; exact absurd hp'.2.2 (C.ori_asymm hp.2.2)
  · rfl

lemma uniqB5 (H : C.Hyp) {c : ℕ} {u : ℕ × ℕ} {O : Obj} {ρ ρ' : Role}
    (h : C.SB5 c u O ρ) (h' : C.SB5 c u O ρ') : ρ = ρ' := by
  obtain ⟨ℓ, n, Z, rfl, hB, hp, hZ, hr, rfl, rfl⟩ := h
  obtain ⟨ℓ', n', Z', hc, hB', hp', hZ', hr', hO, rfl⟩ := h'
  obtain rfl : ℓ = ℓ' := by omega
  simp only [sobj, Prod.mk.injEq, add_right_inj] at hO; obtain ⟨-, rfl, hO⟩ := hO
  obtain ⟨-, rfl⟩ := C.eidx_inj H hp.2.1 hp'.2.1 hO
  rfl

/-- **Lemma 6.5**: one prescription per object. -/
lemma src_unique (H : C.Hyp) {c : ℕ} {u : ℕ × ℕ} {O : Obj} {ρ ρ' : Role} (hf : ¬ C.inB c u.1)
    (h : C.Src c u O ρ) (h' : C.Src c u O ρ') : ρ = ρ' := by
  rcases C.tags H hf h with ⟨e1, p1, j1, g⟩ | ⟨e1, g⟩ | ⟨e1, g⟩ | ⟨e1, c1, p1, j1, g⟩ | ⟨e1, j1, g⟩ <;>
  rcases C.tags H hf h' with ⟨e2, p2, j2, g'⟩ | ⟨e2, g'⟩ | ⟨e2, g'⟩ | ⟨e2, c2, p2, j2, g'⟩ |
    ⟨e2, j2, g'⟩ <;>
  first
  | exact C.uniqA H g g'
  | exact C.uniqB12 H g g'
  | exact C.uniqB34 H g g'
  | exact C.uniqB5 H g g'
  | (obtain ⟨_, _, _, _, _, _, rfl⟩ := g; obtain ⟨_, _, _, _, _, _, rfl⟩ := g'; rfl)
  | (exfalso; omega)
  | (exfalso; have := C.prim_unique H p1 p2; omega)

lemma role_eq (H : C.Hyp) {c : ℕ} {u : ℕ × ℕ} {O : Obj} {ρ : Role} (hf : ¬ C.inB c u.1)
    (h : C.Src c u O ρ) : C.role c u O = ρ := by
  have hex : ∃ ρ, C.Src c u O ρ := ⟨ρ, h⟩
  simp only [role, dif_pos hex]
  exact C.src_unique H hf hex.choose_spec h

/-- the residue modulo the prime of a prescribed object -/
lemma rv_eq (H : C.Hyp) {c : ℕ} {u : ℕ × ℕ} {O : Obj} {ρ : Role} (hf : ¬ C.inB c u.1)
    (h : C.Src c u O ρ) (z : ℝ) : C.rv c u (C.prm O) z = ρ.val z := by
  have hO := C.mem_objs_of H h
  have hex : ∃ O' ∈ C.objs c u, C.prm O' = C.prm O := ⟨O, hO, rfl⟩
  simp only [rv, dif_pos hex]
  have e := C.obj_eq H hex.choose_spec.1 hO hex.choose_spec.2
  rw [e, C.role_eq H hf h]

end ACtx
end Asg
end Basis
