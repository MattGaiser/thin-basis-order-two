import Basis.Asm.AssignSpec
import Basis.Asm.LayersSpec

/-! # Assembly stage A: choice of the parameters (BLUEPRINT.md A) — helper for b2

`params1`: for any smallness demand `g`, there are parameters `p` (with `i0 = 100`) and prime
supplies `sp` satisfying `Par.FreshOK`, the `LayersSpec` fresh condition, `ReqD`, and the
smallness conditions on `ξ`. Built by a recursion on the layer index (`P1.st`). -/

namespace Basis
open Classical

namespace P1

/-! ## Grid approximation of `psiLoc` -/

lemma lip_aux {c x y : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hx : 1 ≤ x) (hy : x ≤ y) :
    |c / x - c / y| ≤ y ^ 2 - x ^ 2 := by
  have hxp : 0 < x := by linarith
  have hyp : 0 < y := by linarith
  have key : c / x - c / y = c * (y - x) / (x * y) := by
    rw [div_sub_div _ _ hxp.ne' hyp.ne']; congr 1; ring
  have h0 : 0 ≤ c * (y - x) / (x * y) :=
    div_nonneg (mul_nonneg hc0 (by linarith)) (by positivity)
  rw [key, abs_of_nonneg h0, div_le_iff₀ (by positivity)]
  have h1 : 1 ≤ x * y := by nlinarith
  have h2 : c ≤ (x + y) * (x * y) := by nlinarith
  have h3 : (y ^ 2 - x ^ 2) * (x * y) = (y - x) * ((x + y) * (x * y)) := by ring
  rw [h3, mul_comm c]
  exact mul_le_mul_of_nonneg_left h2 (by linarith)

lemma psi_lip {a z : ℝ} (ha : 1 ≤ a) (hz : a ≤ z) : |psiLoc a - psiLoc z| ≤ z - a := by
  have hc1 : Real.sqrt (2 / Real.pi) ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
  have hx : 1 ≤ √a := by rw [show (1:ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt ha
  have h := lip_aux (Real.sqrt_nonneg _) hc1 hx (Real.sqrt_le_sqrt hz)
  rwa [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)] at h

lemma psi_anti {a z : ℝ} (ha : 0 < a) (hz : a ≤ z) : psiLoc z ≤ psiLoc a := by
  simp only [psiLoc]
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.2 ha)
    (Real.sqrt_le_sqrt hz)

lemma psi_pos {a : ℝ} (ha : 0 < a) : 0 < psiLoc a := by
  simp only [psiLoc]
  exact div_pos (Real.sqrt_pos.2 (div_pos two_pos Real.pi_pos)) (Real.sqrt_pos.2 ha)

noncomputable def gridN (ξ : ℝ) : ℕ := ⌈2 / ξ⌉₊ + 1

noncomputable def grid (ξ : ℝ) : Fresh :=
  ⟨gridN ξ, fun m => ⟨1 + 2 * (m : ℝ) / gridN ξ, 1 + 2 * ((m : ℝ) + 1) / gridN ξ,
    psiLoc (1 + 2 * (m : ℝ) / gridN ξ)⟩, psiLoc 3, psiLoc 1⟩

lemma grid_aux (ξ : ℝ) (m : Fin (gridN ξ)) :
    1 ≤ 1 + 2 * (m : ℝ) / gridN ξ ∧ 1 + 2 * (m : ℝ) / gridN ξ < 1 + 2 * ((m : ℝ) + 1) / gridN ξ ∧
      1 + 2 * ((m : ℝ) + 1) / gridN ξ ≤ 3 := by
  have hn : (0 : ℝ) < gridN ξ := by unfold gridN; positivity
  have hm : (m : ℝ) + 1 ≤ gridN ξ := by exact_mod_cast m.2
  refine ⟨by have : 0 ≤ 2 * (m : ℝ) / gridN ξ := by positivity
             linarith, ?_, ?_⟩
  · have := div_lt_div_of_pos_right (show 2 * (m : ℝ) < 2 * ((m : ℝ) + 1) by linarith) hn
    linarith
  · have : 2 * ((m : ℝ) + 1) / gridN ξ ≤ 2 := by rw [div_le_iff₀ hn]; linarith
    linarith

lemma grid_fresh (ξ : ℝ) : FreshOK (grid ξ) := by
  refine ⟨psi_pos (by norm_num), fun m => ?_⟩
  obtain ⟨h1, h2, h3⟩ := grid_aux ξ m
  exact ⟨h1, h2, h3, psi_anti (by linarith) (by linarith), psi_anti one_pos h1⟩

lemma grid_err {ξ : ℝ} (hξ : 0 < ξ) (m : Fin (gridN ξ)) (z : ℝ)
    (h1 : 1 + 2 * (m : ℝ) / gridN ξ ≤ z) (h2 : z ≤ 1 + 2 * ((m : ℝ) + 1) / gridN ξ) :
    |psiLoc (1 + 2 * (m : ℝ) / gridN ξ) - psiLoc z| ≤ ξ := by
  have hn : (0 : ℝ) < gridN ξ := by unfold gridN; positivity
  have hd : 2 * ((m : ℝ) + 1) / gridN ξ - 2 * (m : ℝ) / gridN ξ = 2 / gridN ξ := by ring
  have hξn : 2 / (gridN ξ : ℝ) ≤ ξ := by
    rw [div_le_iff₀ hn, ← div_le_iff₀' hξ]
    unfold gridN; push_cast; linarith [Nat.le_ceil (2 / ξ)]
  have := psi_lip (grid_aux ξ m).1 h1
  linarith

/-! ## The recursion -/

noncomputable def cst0 (hRL : RLProp) (φ : Fresh) (ξ : ℝ) : Cst :=
  let K := φ.n; let B0 := max 1 φ.hi; let β0 := φ.lo
  let r := rlConsts hRL (100 + 5) K B0 β0 ξ
  ⟨K, B0, β0, r.1, r.2.1, r.2.2.1, r.2.2.2⟩

noncomputable def cstS (hRL : RLProp) (i : ℕ) (c : Cst) (Kc : ℕ) (φ : Fresh) (ξ : ℝ) : Cst :=
  let K := max φ.n (c.V * Kc)
  let B0 := max (max 1 φ.hi) c.H
  let β0 := min φ.lo c.η
  let r := rlConsts hRL (i + 1 + 100 + 5) K B0 β0 ξ
  ⟨K, B0, β0, r.1, r.2.1, r.2.2.1, r.2.2.2⟩

def II (i : ℕ) : ℕ := i + 100
noncomputable def nsupF (i : ℕ) (c cp : Cst) : ℕ := c.Nb + ((II (i - 1) + 2) * cp.V) ^ 2
def perF (i : ℕ) : ℕ := 100 * (II i + 2)
noncomputable def spF (L N r j : ℕ) : ℕ := Nat.nth Nat.Prime (L + r * N + j)
@[irreducible] noncomputable def smF (i L N : ℕ) : ℕ :=
  ((Finset.range (perF i)) ×ˢ (Finset.range N)).sup (fun q => spF L N q.1 q.2)
noncomputable def lbF (i : ℕ) (c : Cst) : ℕ := 10 * (II i + 2) ^ 2 * (c.V + 1)
noncomputable def KcF (i sm : ℕ) (c : Cst) : ℕ :=
  ⌈40 * (II i : ℝ) * sm * c.H ^ 2 * 3 ^ II i⌉₊ + 1
noncomputable def DCF (i sm : ℕ) (c : Cst) : ℝ :=
  100 * sm * (((II i + 3) * (c.V + 1) : ℕ) : ℝ) ^ 2 * (|c.H| + 1) * 3 ^ (II i + 1)
noncomputable def gb (g : ℕ → ℝ) (i : ℕ) : ℝ :=
  g i * ((√3)⁻¹) ^ (3 * II i) / ((II i : ℝ) + 1) ^ 4

structure St where
  ξ : ℝ
  c : Cst
  cp : Cst
  L : ℕ
  N : ℕ
  M : ℕ
  sm : ℕ
  Kc : ℕ

noncomputable def st (hRL : RLProp) (g : ℕ → ℝ) : ℕ → St
  | 0 =>
    let ξ := min 1 (gb g 0)
    let c := cst0 hRL (grid ξ) ξ
    let N := nsupF 0 c c
    let L := lbF 0 c
    let sm := smF 0 L N
    ⟨ξ, c, c, L, N, sm, sm, KcF 0 sm c⟩
  | i + 1 =>
    let s := st hRL g i
    let ξ := min (min 1 (gb g (i+1))) (g i / ((II i : ℝ) + 1) ^ 4 / (DCF i s.sm s.c + 1))
    let c := cstS hRL i s.c s.Kc (grid ξ) ξ
    let N := nsupF (i+1) c s.c
    let L := max (lbF (i+1) c) (s.M + 1)
    let sm := smF (i+1) L N
    ⟨ξ, c, s.c, L, N, max s.M sm, sm, KcF (i+1) sm c⟩

lemma DCF_nonneg (i sm : ℕ) (c : Cst) : 0 ≤ DCF i sm c := by unfold DCF; positivity

lemma gb_pos {g : ℕ → ℝ} (hg : ∀ i, 0 < g i) (i : ℕ) : 0 < gb g i := by
  unfold gb; have := hg i; positivity

lemma st_ξ_pos (hRL : RLProp) {g : ℕ → ℝ} (hg : ∀ i, 0 < g i) :
    ∀ i, 0 < (st hRL g i).ξ ∧ (st hRL g i).ξ ≤ 1 ∧ (st hRL g i).ξ ≤ gb g i
  | 0 => ⟨lt_min one_pos (gb_pos hg 0), min_le_left _ _, min_le_right _ _⟩
  | i + 1 => by
    have := hg i; have := DCF_nonneg i (st hRL g i).sm (st hRL g i).c
    refine ⟨lt_min (lt_min one_pos (gb_pos hg _)) (by positivity), ?_, ?_⟩
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)

lemma st_M_mono (hRL : RLProp) (g : ℕ → ℝ) {i j : ℕ} (h : i ≤ j) :
    (st hRL g i).M ≤ (st hRL g j).M := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_max_left _ _)

lemma st_sm_le_M (hRL : RLProp) (g : ℕ → ℝ) : ∀ i, (st hRL g i).sm ≤ (st hRL g i).M
  | 0 => le_rfl
  | _ + 1 => le_max_right _ _

/-! ## The parameters -/

noncomputable def par (hRL : RLProp) (g : ℕ → ℝ) : Par :=
  ⟨100, fun i => (st hRL g i).ξ, fun i => (st hRL g i).Kc, fun i => grid (st hRL g i).ξ⟩

noncomputable def sup (hRL : RLProp) (g : ℕ → ℝ) : ℕ → ℕ → ℕ → ℕ :=
  fun i r j => spF (st hRL g i).L (st hRL g i).N r j

lemma cst_eq (hRL : RLProp) (g : ℕ → ℝ) : ∀ i, cst hRL (par hRL g) i = (st hRL g i).c
  | 0 => rfl
  | i + 1 => by
    show cstS hRL i (cst hRL (par hRL g) i) (st hRL g i).Kc (grid (st hRL g (i+1)).ξ)
      (st hRL g (i+1)).ξ = _
    rw [cst_eq hRL g i]; rfl

lemma cp_eq (hRL : RLProp) (g : ℕ → ℝ) : ∀ i, cst hRL (par hRL g) (i - 1) = (st hRL g i).cp
  | 0 => cst_eq hRL g 0
  | i + 1 => cst_eq hRL g i

lemma nsup_eq (hRL : RLProp) (g : ℕ → ℝ) (i : ℕ) :
    Asg.nsup hRL (par hRL g) i = (st hRL g i).N := by
  have e1 : (st hRL g i).N = nsupF i (st hRL g i).c (st hRL g i).cp := by cases i <;> rfl
  rw [e1]; unfold Asg.nsup Asg.Eb nsupF
  rw [cst_eq, cp_eq]; rfl

lemma spMax_eq (hRL : RLProp) (g : ℕ → ℝ) (i : ℕ) :
    Asg.spMax hRL (par hRL g) (sup hRL g) i = (st hRL g i).sm := by
  have e1 : (st hRL g i).sm = smF i (st hRL g i).L (st hRL g i).N := by cases i <;> rfl
  rw [e1]; unfold Asg.spMax; rw [nsup_eq]; unfold smF; rfl

lemma DC_eq (hRL : RLProp) (g : ℕ → ℝ) (i : ℕ) :
    Asg.DC hRL (par hRL g) (sup hRL g) i = DCF i (st hRL g i).sm (st hRL g i).c := by
  unfold Asg.DC; rw [spMax_eq, cst_eq]; rfl

lemma idx_inj {N r j r' j' : ℕ} (hj : j < N) (hj' : j' < N) (h : r * N + j = r' * N + j') :
    r = r' ∧ j = j' := by
  rcases lt_trichotomy r r' with hr | hr | hr
  · have : (r + 1) * N ≤ r' * N := Nat.mul_le_mul_right _ hr
    nlinarith
  · subst hr; omega
  · have : (r' + 1) * N ≤ r * N := Nat.mul_le_mul_right _ hr
    nlinarith

lemma nth_ge (n : ℕ) : n ≤ Nat.nth Nat.Prime n :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le n

lemma L_le (hRL : RLProp) (g : ℕ → ℝ) (i r j : ℕ) : (st hRL g i).L ≤ sup hRL g i r j :=
  le_trans (by omega) (nth_ge _)

lemma le_sup_prod {n N r j : ℕ} (f : ℕ × ℕ → ℕ) (hr : r < n) (hj : j < N) :
    f (r, j) ≤ ((Finset.range n) ×ˢ (Finset.range N)).sup f :=
  Finset.le_sup (Finset.mem_product.2 ⟨Finset.mem_range.2 hr, Finset.mem_range.2 hj⟩)

lemma le_smF {i L N r j : ℕ} (hr : r < perF i) (hj : j < N) : spF L N r j ≤ smF i L N := by
  unfold smF; exact le_sup_prod (fun q : ℕ × ℕ => spF L N q.1 q.2) hr hj

lemma sp_le_M (hRL : RLProp) (g : ℕ → ℝ) {i r j : ℕ} (hr : r < perF i)
    (hj : j < (st hRL g i).N) : sup hRL g i r j ≤ (st hRL g i).M := by
  refine le_trans ?_ (st_sm_le_M hRL g i)
  have e1 : (st hRL g i).sm = smF i (st hRL g i).L (st hRL g i).N := by cases i <;> rfl
  rw [e1]; exact le_smF hr hj

/-- in-range primes of an earlier layer are smaller -/
lemma sp_lt (hRL : RLProp) (g : ℕ → ℝ) {i i' r j r' j' : ℕ} (hii : i < i') (hr : r < perF i)
    (hj : j < (st hRL g i).N) : sup hRL g i r j < sup hRL g i' r' j' := by
  obtain ⟨k, rfl⟩ : ∃ k, i' = k + 1 := ⟨i' - 1, by omega⟩
  have h1 := sp_le_M hRL g hr hj
  have h2 := st_M_mono hRL g (show i ≤ k by omega)
  have h3 : (st hRL g k).M + 1 ≤ (st hRL g (k+1)).L := le_max_right _ _
  have h4 := L_le hRL g (k+1) r' j'
  omega

theorem reqD (hRL : RLProp) (g : ℕ → ℝ) (γ : ℕ → ℝ) (hγ : ∀ ℓ, 0 < γ ℓ) :
    Asg.ReqD hRL (par hRL g) (sup hRL g) γ where
  prime ℓ r j _ _ := Nat.prime_nth_prime _
  inj ℓ r j ℓ' r' j' hr hj hr' hj' he := by
    rw [nsup_eq] at hj hj'
    rcases lt_trichotomy ℓ ℓ' with hl | rfl | hl
    · exact absurd he (sp_lt hRL g hl hr hj).ne
    · have := Nat.nth_injective Nat.infinite_setOfPred_prime he
      have := idx_inj (r := r) (r' := r') hj hj' (by omega)
      exact ⟨rfl, this⟩
    · exact absurd he (sp_lt hRL g hl hr' hj').ne'
  lb ℓ r j _ _ := by
    refine le_trans ?_ (L_le hRL g ℓ r j)
    show 10 * (II ℓ + 2) ^ 2 * ((cst hRL (par hRL g) ℓ).V + 1) ≤ _
    rw [cst_eq]
    cases ℓ with
    | zero => exact le_rfl
    | succ k => exact le_max_left _ _
  Kc ℓ := by
    rw [spMax_eq, cst_eq]
    have e1 : (st hRL g ℓ).Kc = KcF ℓ (st hRL g ℓ).sm (st hRL g ℓ).c := by cases ℓ <;> rfl
    show _ ≤ ((st hRL g ℓ).Kc : ℝ)
    rw [e1, KcF]; push_cast
    have := Nat.le_ceil (40 * (II ℓ : ℝ) * (st hRL g ℓ).sm * (st hRL g ℓ).c.H ^ 2 * 3 ^ II ℓ)
    exact le_trans this (by unfold II; push_cast; linarith)
  γpos := hγ

end P1

open P1 in
/-- **Parameters** (BLUEPRINT.md A). -/
theorem params1 (hRL : RLProp) (g : ℕ → ℝ) (hg : ∀ i, 0 < g i) :
    ∃ (p : Par) (sp : ℕ → ℕ → ℕ → ℕ), p.i0 = 100 ∧ p.FreshOK ∧ (∀ i, FreshOK (p.φ i)) ∧
      (∀ i, 0 < p.ξ i ∧ p.ξ i ≤ 1) ∧ (∀ i, 1 ≤ p.Kc i) ∧
      (∀ γ : ℕ → ℝ, (∀ ℓ, 0 < γ ℓ) → Asg.ReqD hRL p sp γ) ∧
      (∀ i, p.ξ i ≤ g i * ((√3)⁻¹) ^ (3 * p.I i) / ((p.I i : ℝ) + 1) ^ 4) ∧
      (∀ i, p.ξ (i+1) * (Asg.DC hRL p sp i + 1) ≤ g i / ((p.I i : ℝ) + 1) ^ 4) := by
  refine ⟨par hRL g, sup hRL g, rfl, ?_, fun i => grid_fresh _, fun i => ?_, fun i => ?_,
    fun γ hγ => reqD hRL g γ hγ, fun i => (st_ξ_pos hRL hg i).2.2, fun i => ?_⟩
  · intro i
    obtain ⟨hξ, -⟩ := st_ξ_pos hRL hg i
    refine ⟨Nat.succ_le_succ (Nat.zero_le _), psi_pos (by norm_num), fun m => ?_⟩
    obtain ⟨h1, h2, h3⟩ := grid_aux _ m
    exact ⟨rfl, rfl, psi_anti (by linarith) (by linarith), psi_anti one_pos h1,
      fun z hz1 hz2 => grid_err hξ m z hz1 hz2⟩
  · exact ⟨(st_ξ_pos hRL hg i).1, (st_ξ_pos hRL hg i).2.1⟩
  · show 1 ≤ (st hRL g i).Kc
    cases i <;> exact Nat.succ_le_succ (Nat.zero_le _)
  · rw [DC_eq]
    have hD := DCF_nonneg i (st hRL g i).sm (st hRL g i).c
    have h : (st hRL g (i+1)).ξ ≤ g i / ((II i : ℝ) + 1) ^ 4 / (DCF i (st hRL g i).sm
      (st hRL g i).c + 1) := min_le_right _ _
    show (st hRL g (i+1)).ξ * _ ≤ g i / ((II i : ℝ) + 1) ^ 4
    rwa [le_div_iff₀ (by linarith)] at h

end Basis
