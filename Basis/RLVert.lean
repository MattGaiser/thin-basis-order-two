import Basis.RLDet
import Basis.RLMacro

/-! # Plumbing between the configuration and the abstract macros (b1). -/

noncomputable section
namespace Basis
namespace RL
namespace Cfg
open Classical
variable (c : Cfg)

lemma lt_k1 {k : ℕ} (a : Fin (c.nIn k)) : k < c.k1 := by
  by_contra h; push_neg at h
  have := c.hk1 k h
  exact absurd a.2 (by omega)

/-- macro left point and cell width -/
def xm (k : ℕ) (m : ℕ) : ℝ := 3 ^ k * (1 + (m : ℝ) / c.L)
def wk (k : ℕ) : ℝ := 3 ^ k / (c.L * c.Q)

lemma wk_pos (k : ℕ) : 0 < c.wk k := by
  unfold wk; have := c.hL; have := c.hQ; positivity

/-- copy index -/
def cidx {k : ℕ} (a : Fin (c.nIn k)) (m : Fin (2 * c.L)) (j : Fin c.t) : c.ι :=
  (⟨k, c.lt_k1 a⟩, c.slot a, m, j)

lemma tr_eq {k : ℕ} (a : Fin (c.nIn k)) (m : Fin (2 * c.L)) (j : Fin c.t) (ω : c.Ω) :
    c.tr ω k (c.slot a) m j = ω (c.cidx a m j) := by
  unfold tr cidx; rw [dif_pos (c.lt_k1 a)]

/-- the abstract macro of input `a`, macro `m` -/
def mac {k : ℕ} (a : Fin (c.nIn k)) (m : Fin (2 * c.L)) : Mac c.ι c.Q c.t :=
  ⟨c.xm k m, c.wk k, (c.inp k a).ht, c.inv3 ^ k, fun j => c.cidx a m j,
    fun j => c.S (c.lab k (c.slot a) m j)⟩

lemma vstep_eq (ω : c.Ω) {k : ℕ} (x : c.Vtx k) :
    c.vstep ω x = (c.mac x.1.1 x.1.2.1).cell c.n (c.valpha x) (ω (c.cidx x.1.1 x.1.2.1 x.1.2.2.1)) := by
  have hL : (0:ℝ) < c.L := by exact_mod_cast c.hL
  have hQ : (0:ℝ) < c.Q := by exact_mod_cast c.hQ
  unfold vstep cell Mac.cell mac vidx idx vtr Mac.cellH vht
  rw [tr_eq]
  simp only [Ncoord, xm, wk]
  congr 1
  · push_cast; field_simp
  · push_cast; field_simp

def usedSet (k : ℕ) (a : Fin (c.nIn k)) : Finset (Fin (2 * c.L)) :=
  Finset.univ.filter (fun m => c.used k a m)

/-- children of input `a` -/
def ch {k : ℕ} (a : Fin (c.nIn k)) : Finset (c.Vtx k) := Finset.univ.filter (fun x => x.1.1 = a)

lemma sum_elt (lam : Fin c.tl) (f : ZMod c.Q → ℝ) :
    ∑ j : Fin c.n, f (c.elt lam j) = ∑ α ∈ c.S lam, f α := by
  apply Finset.sum_nbij (fun j => c.elt lam j)
  · intro j _; exact c.elt_mem lam j
  · intro i _ j _ h; exact c.elt_inj lam h
  · intro α hα
    refine ⟨Fin.cast (c.hS lam) ((c.S lam).equivFin ⟨α, hα⟩), Finset.mem_coe.2 (Finset.mem_univ _), ?_⟩
    unfold elt; simp
  · intros; rfl

lemma sum_vtx {k : ℕ} (G : c.Vtx k → ℝ) :
    ∑ x : c.Vtx k, G x = ∑ p ∈ (Finset.univ : Finset (Fin (c.nIn k) × Fin (2 * c.L) × Fin c.t × Fin c.n)).filter
      (fun p => c.used k p.1 p.2.1), (if h : c.used k p.1 p.2.1 then G ⟨p, h⟩ else 0) := by
  apply Finset.sum_bij (fun x _ => x.1)
  · intro x _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact x.2
  · intro x _ y _ h; exact Subtype.ext h
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨⟨p, hp⟩, Finset.mem_univ _, rfl⟩
  · intro x _; rw [dif_pos x.2]; rfl

/-- reindexing the children of an input -/
lemma sum_ch {k : ℕ} (a : Fin (c.nIn k)) (F : c.Vtx k → ℝ) :
    ∑ x ∈ c.ch a, F x = ∑ m ∈ c.usedSet k a, ∑ j : Fin c.t, ∑ i : Fin c.n,
      (if h : c.used k a m then F (⟨(a, m, j, i), h⟩ : c.Vtx k) else 0) := by
  unfold ch usedSet
  rw [Finset.sum_filter, sum_vtx, Finset.sum_filter, Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro m _
    rw [Fintype.sum_prod_type]
    by_cases h : c.used k a m
    · simp only [h, if_true, dif_pos h]
    · simp [h]
  · intro b _ hb
    apply Finset.sum_eq_zero; intro q _
    by_cases h : c.used k b q.1 <;> simp [h, hb]
  · intro h; exact absurd (Finset.mem_univ a) h

lemma xm_succ (k m : ℕ) : c.xm k (m + 1) = c.xm k m + 3 ^ k / c.L := by
  unfold xm; push_cast; ring

lemma xm_add (k m i : ℕ) : c.xm k (m + i) = c.xm k m + i * (3 ^ k / c.L) := by
  unfold xm; push_cast; ring

lemma mac_step {k : ℕ} (a : Fin (c.nIn k)) (m : Fin (2 * c.L)) :
    (c.mac a m).step = ⟨c.xm k m, c.xm k (m + 1), (c.inp k a).ht⟩ := by
  unfold Mac.step mac
  have hL : (0:ℝ) < c.L := by exact_mod_cast c.hL
  have hQ : (0:ℝ) < c.Q := by exact_mod_cast c.hQ
  simp only [xm_succ, wk]
  congr 1; field_simp

lemma used_iff {k : ℕ} (a : Fin (c.nIn k)) (m : Fin (2 * c.L)) :
    c.used k a m ↔ (c.inp k a).lo ≤ c.xm k m ∧ c.xm k (m + 1) ≤ (c.inp k a).hi := by
  unfold used xm; push_cast; rfl

lemma step_zero_conv (x d : ℝ) (g : Step) (s : ℝ) : (⟨x, x, d⟩ : Step).conv g s = 0 := by
  unfold Step.conv; dsimp only
  have : min x (s - g.lo) - max x (s - g.hi) ≤ 0 := by
    have := min_le_left x (s - g.lo); have := le_max_left x (s - g.hi); linarith
  rw [max_eq_left this, mul_zero]

lemma step_zero_cdf (x d y : ℝ) : (⟨x, x, d⟩ : Step).cdf y = 0 := by
  unfold Step.cdf; dsimp only
  have : min x y - x ≤ 0 := by have := min_le_left x y; linarith
  rw [max_eq_left this, mul_zero]

/-- Decomposition of an input step into the used macros and two short remainders. -/
lemma input_decomp {k : ℕ} (a : Fin (c.nIn k)) (hlo : 3 ^ k ≤ (c.inp k a).lo)
    (hlh : (c.inp k a).lo ≤ (c.inp k a).hi) (hhi : (c.inp k a).hi ≤ 3 ^ (k + 1)) :
    ∃ Rl Rr : Step, Rl.ht = (c.inp k a).ht ∧ Rr.ht = (c.inp k a).ht ∧ Rl.lo ≤ Rl.hi ∧
      Rr.lo ≤ Rr.hi ∧ (Rl.hi - Rl.lo) + (Rr.hi - Rr.lo) ≤ 2 * (3 ^ k / c.L) ∧
      (∀ g s, (c.inp k a).conv g s = Rl.conv g s + Rr.conv g s +
        ∑ m ∈ c.usedSet k a, (c.mac a m).step.conv g s) ∧
      (∀ y, (c.inp k a).cdf y = Rl.cdf y + Rr.cdf y + ∑ m ∈ c.usedSet k a, (c.mac a m).step.cdf y) := by
  have hL : (0:ℝ) < c.L := by exact_mod_cast c.hL
  set lo := (c.inp k a).lo
  set hi := (c.inp k a).hi
  set d := (c.inp k a).ht
  set w := (3:ℝ) ^ k / c.L with hw
  have hw0 : 0 < w := by positivity
  have hinp : c.inp k a = ⟨lo, hi, d⟩ := rfl
  have hx0 : c.xm k 0 = 3 ^ k := by unfold xm; simp
  have hx2L : c.xm k (2 * c.L) = 3 ^ (k + 1) := by
    unfold xm; push_cast; field_simp; ring
  by_cases hU : (c.usedSet k a).Nonempty
  swap
  · -- no macro fits: the input is short
    rw [Finset.not_nonempty_iff_eq_empty] at hU
    refine ⟨⟨lo, hi, d⟩, ⟨lo, lo, d⟩, rfl, rfl, hlh, le_rfl, ?_, ?_, ?_⟩
    · dsimp only
      by_contra hc; push_neg at hc
      set m := ⌈(lo / 3 ^ k - 1) * c.L⌉₊
      have hm1 : (lo / 3 ^ k - 1) * c.L ≤ m := Nat.le_ceil _
      have hm2 : (m : ℝ) < (lo / 3 ^ k - 1) * c.L + 1 := by
        apply Nat.ceil_lt_add_one
        have : 1 ≤ lo / 3 ^ k := by rw [le_div_iff₀ (by positivity)]; linarith
        nlinarith
      have h3 : (0:ℝ) < 3 ^ k := by positivity
      have e1 : c.xm k m = 3 ^ k + m * w := by unfold xm; rw [hw]; field_simp
      have hxm1 : lo ≤ c.xm k m := by
        rw [e1, hw]
        have : (lo / 3 ^ k - 1) * c.L * (3 ^ k / c.L) = lo - 3 ^ k := by field_simp
        have := mul_le_mul_of_nonneg_right hm1 hw0.le
        rw [hw] at this; linarith
      have hxm2 : c.xm k m < lo + w := by
        rw [e1, hw]
        have : ((lo / 3 ^ k - 1) * c.L + 1) * (3 ^ k / c.L) = lo - 3 ^ k + 3 ^ k / c.L := by
          field_simp
        have := mul_lt_mul_of_pos_right hm2 hw0
        rw [hw] at this; linarith
      have hxm3 : c.xm k (m + 1) ≤ hi := by rw [xm_succ, ← hw]; linarith
      have hm2L : m < 2 * c.L := by
        by_contra h; push_neg at h
        have : c.xm k (2 * c.L) < c.xm k (m + 1) := by
          rw [xm_succ]
          have : c.xm k (2 * c.L) ≤ c.xm k m := by
            unfold xm
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have : ((2 * c.L : ℕ) : ℝ) ≤ m := by exact_mod_cast h
            push_cast at this
            gcongr
          have : (0:ℝ) < 3 ^ k / c.L := by positivity
          linarith
        rw [hx2L] at this; linarith
      have : (⟨m, hm2L⟩ : Fin (2 * c.L)) ∈ c.usedSet k a := by
        unfold usedSet; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [used_iff]; exact ⟨hxm1, hxm3⟩
      rw [hU] at this; simp at this
    · intro g s; rw [hU, step_zero_conv]; simp; rfl
    · intro y; rw [hU, step_zero_cdf]; simp; rfl
  -- nonempty
  set U := c.usedSet k a
  set m0 := U.min' hU
  set m1 := U.max' hU
  have hm0 : m0 ∈ U := Finset.min'_mem U hU
  have hm1 : m1 ∈ U := Finset.max'_mem U hU
  have hu : ∀ m ∈ U, c.used k a m := fun m hm => (Finset.mem_filter.1 hm).2
  have h01 : m0 ≤ m1 := Finset.min'_le_max' U hU
  have u0 := (c.used_iff a m0).1 (hu m0 hm0)
  have u1 := (c.used_iff a m1).1 (hu m1 hm1)
  have hxmono : ∀ i j : ℕ, i ≤ j → c.xm k i ≤ c.xm k j := by
    intro i j hij; unfold xm
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : (i:ℝ) ≤ j := by exact_mod_cast hij
    gcongr
  -- all macros between m0 and m1 are used
  have hint : ∀ m : Fin (2 * c.L), m0 ≤ m → m ≤ m1 → m ∈ U := by
    intro m h1 h2
    simp only [U, usedSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [used_iff]
    exact ⟨u0.1.trans (hxmono _ _ h1), (hxmono _ _ (by omega)).trans u1.2⟩
  have hUeq : U = Finset.univ.filter (fun m : Fin (2 * c.L) => m0 ≤ m ∧ m ≤ m1) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨Finset.min'_le U m h, Finset.le_max' U m h⟩, fun h => hint m h.1 h.2⟩
  set N := (m1 : ℕ) - m0 + 1
  have hsumU : ∀ F : ℕ → ℝ, ∑ m ∈ U, F m = ∑ i ∈ Finset.range N, F (m0 + i) := by
    intro F
    symm
    apply Finset.sum_nbij' (fun i => (⟨(m0 + i) % (2 * c.L), Nat.mod_lt _ (by have := c.hL; omega)⟩ :
      Fin (2 * c.L))) (fun m => (m : ℕ) - m0)
    · intro i hi
      simp only [Finset.mem_range] at hi
      have hlt : (m0 : ℕ) + i < 2 * c.L := by have := m1.2; omega
      rw [hUeq]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Fin.le_def, Fin.le_def]; simp only [Nat.mod_eq_of_lt hlt]; omega
    · intro m hm
      rw [hUeq] at hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      rw [Fin.le_def, Fin.le_def] at hm
      simp only [Finset.mem_range]; omega
    · intro i hi
      simp only [Finset.mem_range] at hi
      have hlt : (m0 : ℕ) + i < 2 * c.L := by have := m1.2; omega
      simp only [Nat.mod_eq_of_lt hlt]; omega
    · intro m hm
      rw [hUeq] at hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      rw [Fin.le_def] at hm
      ext; simp only; rw [Nat.add_sub_cancel' hm.1, Nat.mod_eq_of_lt m.2]
    · intro i hi
      simp only [Finset.mem_range] at hi
      have hlt : (m0 : ℕ) + i < 2 * c.L := by have := m1.2; omega
      simp only [Nat.mod_eq_of_lt hlt]
  have hend : (m0 : ℕ) + N = m1 + 1 := by omega
  have hcellm : ∀ i : ℕ, i < N → (⟨c.xm k (m0 + i), c.xm k (m0 + i + 1), d⟩ : Step) =
      ⟨c.xm k m0 + i * w, c.xm k m0 + i * w + w, d⟩ := by
    intro i _; rw [xm_succ, xm_add]
  -- the two remainders
  refine ⟨⟨lo, c.xm k m0, d⟩, ⟨c.xm k (m1 + 1), hi, d⟩, rfl, rfl, u0.1, u1.2, ?_, ?_, ?_⟩
  · dsimp only
    have hxU : c.xm k (m0 : ℕ) ≤ hi := (hxmono _ _ (by omega)).trans u1.2
    have hl : c.xm k m0 - lo ≤ w := by
      rcases Nat.eq_zero_or_pos (m0 : ℕ) with h | h
      · rw [h, hx0]; linarith
      · have hm' : (m0 : ℕ) - 1 < 2 * c.L := by omega
        by_contra hc; push_neg at hc
        have e : c.xm k (m0 : ℕ) = c.xm k ((m0 : ℕ) - 1) + w := by
          rw [← xm_succ]; congr 1; omega
        have hmem : (⟨(m0 : ℕ) - 1, hm'⟩ : Fin (2 * c.L)) ∈ U := by
          simp only [U, usedSet, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [used_iff]
          refine ⟨by simp only; linarith, ?_⟩
          simp only; rw [show (m0 : ℕ) - 1 + 1 = m0 by omega]; exact hxU
        have := Finset.min'_le U _ hmem
        rw [Fin.le_def] at this; simp only at this; omega
    have hr : hi - c.xm k (m1 + 1) ≤ w := by
      rcases Nat.lt_or_ge ((m1 : ℕ) + 1) (2 * c.L) with h | h
      · by_contra hc; push_neg at hc
        have hmem : (⟨(m1 : ℕ) + 1, h⟩ : Fin (2 * c.L)) ∈ U := by
          simp only [U, usedSet, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [used_iff]
          refine ⟨u0.1.trans (hxmono _ _ (by simp only; omega)), ?_⟩
          simp only; rw [xm_succ]; linarith
        have := Finset.le_max' U _ hmem
        rw [Fin.le_def] at this; simp only at this; omega
      · have : (m1 : ℕ) + 1 = 2 * c.L := by have := m1.2; omega
        rw [this, hx2L]; linarith
    linarith
  · intro g s
    rw [hinp, Step.conv_split lo (c.xm k m0) hi d g s u0.1 (hxmono _ _ (by omega) |>.trans u1.2),
      Step.conv_split (c.xm k m0) (c.xm k (m1 + 1)) hi d g s (hxmono _ _ (by omega)) u1.2]
    have hmid : (⟨c.xm k m0, c.xm k (m1 + 1), d⟩ : Step).conv g s =
        ∑ m ∈ U, (c.mac a m).step.conv g s := by
      rw [Finset.sum_congr rfl fun m _ => by rw [mac_step],
        hsumU (fun m => (⟨c.xm k m, c.xm k (m + 1), d⟩ : Step).conv g s),
        Finset.sum_congr rfl fun i hi => by rw [hcellm i (Finset.mem_range.1 hi)],
        Step.conv_cells _ _ _ hw0.le, ← xm_add, hend]
    rw [hmid]; ring
  · intro y
    rw [hinp, Step.cdf_split lo (c.xm k m0) hi d y u0.1 (hxmono _ _ (by omega) |>.trans u1.2),
      Step.cdf_split (c.xm k m0) (c.xm k (m1 + 1)) hi d y (hxmono _ _ (by omega)) u1.2]
    have hmid : (⟨c.xm k m0, c.xm k (m1 + 1), d⟩ : Step).cdf y =
        ∑ m ∈ U, (c.mac a m).step.cdf y := by
      rw [Finset.sum_congr rfl fun m _ => by rw [mac_step],
        hsumU (fun m => (⟨c.xm k m, c.xm k (m + 1), d⟩ : Step).cdf y),
        Finset.sum_congr rfl fun i hi => by rw [hcellm i (Finset.mem_range.1 hi)],
        Step.cdf_cells _ _ _ hw0.le, ← xm_add, hend]
    rw [hmid]; ring

lemma sum_ch_vstep (ω : c.Ω) {k : ℕ} (a : Fin (c.nIn k)) (G : Step → ℝ) :
    ∑ x ∈ c.ch a, G (c.vstep ω x) = ∑ m ∈ c.usedSet k a, ∑ j : Fin c.t,
      ∑ α ∈ (c.mac a m).S j, G ((c.mac a m).cell c.n α (ω ((c.mac a m).e j))) := by
  rw [sum_ch]
  apply Finset.sum_congr rfl; intro m hm
  have hu : c.used k a m := (Finset.mem_filter.1 hm).2
  apply Finset.sum_congr rfl; intro j _
  simp only [dif_pos hu]
  have e : ∀ i : Fin c.n, G (c.vstep ω (⟨(a, m, j, i), hu⟩ : c.Vtx k)) =
      G ((c.mac a m).cell c.n (c.elt (c.lab k (c.slot a) m j) i) (ω (c.cidx a m j))) := by
    intro i; rw [c.vstep_eq ω (⟨(a, m, j, i), hu⟩ : c.Vtx k)]; rfl
  rw [Finset.sum_congr rfl fun i _ => e i]
  exact c.sum_elt (c.lab k (c.slot a) m j)
    (fun α => G ((c.mac a m).cell c.n α (ω (c.cidx a m j))))

lemma sum_pair (ω : c.Ω) {k l : ℕ} (a : Fin (c.nIn k)) (b : Fin (c.nIn l)) (s : ℝ) :
    ∑ x ∈ c.ch a, ∑ y ∈ c.ch b, (c.vstep ω x).conv (c.vstep ω y) s =
      ∑ m ∈ c.usedSet k a, ∑ m' ∈ c.usedSet l b, ∑ j : Fin c.t, ∑ j' : Fin c.t,
        Ysum c.n (c.mac a m) (c.mac b m') j j' ω s := by
  rw [c.sum_ch_vstep ω a (fun st => ∑ y ∈ c.ch b, st.conv (c.vstep ω y) s)]
  have hb : ∀ st : Step, ∑ y ∈ c.ch b, st.conv (c.vstep ω y) s = ∑ m' ∈ c.usedSet l b, ∑ j' : Fin c.t,
      ∑ β ∈ (c.mac b m').S j', st.conv ((c.mac b m').cell c.n β (ω ((c.mac b m').e j'))) s :=
    fun st => c.sum_ch_vstep ω b (fun st' => st.conv st' s)
  simp_rw [hb]
  unfold Ysum
  apply Finset.sum_congr rfl; intro m _
  calc _ = ∑ j : Fin c.t, ∑ m' ∈ c.usedSet l b, ∑ α ∈ (c.mac a m).S j, ∑ j' : Fin c.t,
        ∑ β ∈ (c.mac b m').S j', ((c.mac a m).cell c.n α (ω ((c.mac a m).e j))).conv
          ((c.mac b m').cell c.n β (ω ((c.mac b m').e j'))) s :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ m' ∈ c.usedSet l b, ∑ j : Fin c.t, ∑ α ∈ (c.mac a m).S j, ∑ j' : Fin c.t,
        ∑ β ∈ (c.mac b m').S j', ((c.mac a m).cell c.n α (ω ((c.mac a m).e j))).conv
          ((c.mac b m').cell c.n β (ω ((c.mac b m').e j'))) s := Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl; intro m' _
        apply Finset.sum_congr rfl; intro j _
        exact Finset.sum_comm

end Cfg
end RL
end Basis
