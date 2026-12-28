import Basis.Arith.Kfin
import Basis.Tuning

/-! Class-dependent parameters for the arithmetic covering (all functions of the class only). -/

namespace Basis
namespace Arith
open Finset

structure Prm where
  Δ : ℕ → ℕ
  Pm : ℕ → ℝ
  κ : ℕ → ℝ
  ρ0 : ℕ → ℝ
  τ : ℕ → ℝ
  hτ : ∀ j, 0 < τ j ∧ τ j < 1

/-- dominates `f i` for `i ≤ j + 2` -/
def sN (f : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ range (j + 3), f i
noncomputable def sR (f : ℕ → ℝ) (j : ℕ) : ℝ := ∑ i ∈ range (j + 3), |f i|

lemma le_sN (f : ℕ → ℕ) {i j : ℕ} (h : i ≤ j + 2) : f i ≤ sN f j :=
  single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))

lemma le_sR (f : ℕ → ℝ) {i j : ℕ} (h : i ≤ j + 2) : f i ≤ sR f j :=
  (le_abs_self _).trans (single_le_sum (f := fun i => |f i|) (fun _ _ => abs_nonneg _)
    (mem_range.2 (by omega)))

lemma sR_nonneg (f : ℕ → ℝ) (j : ℕ) : 0 ≤ sR f j := sum_nonneg fun _ _ => abs_nonneg _

noncomputable def Tk (d : ℕ) (r : ℝ) : ℕ :=
  if h : 0 < r then Classical.choose (kron_fintype d r h) else 0

lemma Tk_spec (d : ℕ) {r : ℝ} (h : 0 < r) :
    ∀ (ι : Type) [Fintype ι], Fintype.card ι = d → ∀ (N : ℕ), 0 < N → ∀ (a : ι → ℤ),
      (∀ h : ι → ℤ, h ≠ 0 → (∀ i, |h i| ≤ (Tk d r:ℤ)) → ¬ ((N:ℤ) ∣ ∑ i, h i * a i)) →
      ∀ θ : ι → ℝ, ∃ t : ℕ, t < N ∧ ∀ i, ∃ z : ℤ, |θ i + (t:ℝ) * a i / N - z| ≤ r := by
  unfold Tk; rw [dif_pos h]; exact Classical.choose_spec (kron_fintype d r h)

namespace Prm
variable (p : Prm)

def Dm : ℕ → ℕ := sN p.Δ
noncomputable def ρ (j : ℕ) : ℝ := min (p.ρ0 (j - 1)) (min (p.ρ0 j) (p.ρ0 (j + 1))) / 2
noncomputable def T (j : ℕ) : ℕ := ∑ d ∈ range (p.Δ j + 1), Tk d (p.ρ j)
noncomputable def Tm : ℕ → ℕ := sN p.T
noncomputable def Pb : ℕ → ℝ := sR p.Pm
noncomputable def Bn (j : ℕ) : ℕ := ⌈p.Pb j⌉₊ + 1
def K (j : ℕ) : ℕ := 2 * p.Δ j + 2
/-- tuning-prime candidates of class `j` -/
noncomputable def tp (j c : ℕ) : ℕ := bf (p.Bn j) c
noncomputable def Qm (j : ℕ) : ℕ := 2 ^ (p.K j + 1) * p.Bn j
noncomputable def QB : ℕ → ℕ := sN p.Qm
noncomputable def nTb (j : ℕ) : ℕ := p.Δ j * (2 * p.Tm j + 1) ^ p.Dm j

lemma Bn_ne (j : ℕ) : p.Bn j ≠ 0 := by unfold Bn; omega

lemma tp_prime (j c : ℕ) : (p.tp j c).Prime := (bf_spec (p.Bn_ne j) c).1

lemma tp_inj (j : ℕ) : Function.Injective (p.tp j) := (bf_strictMono (p.Bn_ne j)).injective

lemma tp_gt (j c : ℕ) : p.Pb j < p.tp j c := by
  have h1 := (bf_spec (p.Bn_ne j) c).2.1
  have h2 : p.Pb j < (p.Bn j : ℝ) := by
    unfold Bn; push_cast; linarith [Nat.le_ceil (p.Pb j)]
  have h3 : (p.Bn j : ℝ) ≤ (2 ^ c * p.Bn j : ℕ) := by
    exact_mod_cast Nat.le_mul_of_pos_left _ (by positivity)
  unfold tp; exact lt_of_lt_of_le h2 (h3.trans (by exact_mod_cast h1.le))

lemma tp_le (j c : ℕ) (hc : c < p.K j) : p.tp j c ≤ p.Qm j := by
  have h1 := (bf_spec (p.Bn_ne j) c).2.2
  unfold tp Qm
  exact h1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega)))

noncomputable def Z0 (j c1 c2 : ℕ) : ℝ :=
  if h : c1 ≠ c2 then Classical.choose (tuning (p.tp j c1) (p.tp j c2) (p.tp_prime j c1)
    (p.tp_prime j c2) (fun e => h (p.tp_inj j e)) (p.τ j) (p.hτ j).1 (p.hτ j).2 (p.nTb j + 1))
  else 0

lemma Z0_spec (j c1 c2 : ℕ) (h : c1 ≠ c2) : ∀ Z : ℝ, p.Z0 j c1 c2 ≤ Z →
    ∃ u : Fin (p.nTb j + 1) → ℕ, StrictMono u ∧ ∀ c, (∃ a b : ℕ, u c = p.tp j c1 ^ a * p.tp j c2 ^ b)
      ∧ (1 - p.τ j) * Z ≤ u c ∧ (u c : ℝ) ≤ Z := by
  unfold Z0; rw [dif_pos h]
  exact Classical.choose_spec (tuning (p.tp j c1) (p.tp j c2) (p.tp_prime j c1)
    (p.tp_prime j c2) (fun e => h (p.tp_inj j e)) (p.τ j) (p.hτ j).1 (p.hτ j).2 (p.nTb j + 1))

noncomputable def Zt (j : ℕ) : ℝ := ∑ c1 ∈ range (p.K j), ∑ c2 ∈ range (p.K j), |p.Z0 j c1 c2|

lemma Z0_le_Zt {j c1 c2 : ℕ} (h1 : c1 < p.K j) (h2 : c2 < p.K j) : p.Z0 j c1 c2 ≤ p.Zt j := by
  unfold Zt
  refine (le_abs_self _).trans ?_
  refine le_trans ?_ (single_le_sum (f := fun c1 => ∑ c2 ∈ range (p.K j), |p.Z0 j c1 c2|)
    (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_range.2 h1))
  exact single_le_sum (f := fun c2 => |p.Z0 j c1 c2|) (fun _ _ => abs_nonneg _) (mem_range.2 h2)

lemma Zt_nonneg (j : ℕ) : 0 ≤ p.Zt j :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

def ball (j : ℕ) : ℕ := p.Δ j + p.Δ j * p.Dm j
noncomputable def Bl (j : ℕ) : ℕ := p.ball j + (2 * p.T j + 1) ^ p.Δ j * p.Δ j
noncomputable def lam (j : ℕ) : ℝ := 2 ^ (p.Bl j + 1) * (p.Zt j + 1)
noncomputable def Lam : ℕ → ℝ := sR p.lam
noncomputable def cc (j : ℕ) : ℝ := p.Pb j * (|p.κ j| + 1) + 1
noncomputable def SZ (j : ℕ) : ℝ := p.Pb j + p.QB j + p.Tm j + 1
noncomputable def Φ (j : ℕ) : ℝ :=
  p.lam j * p.SZ j + p.lam j * p.Lam j + p.lam j ^ (p.Δ j + 1) * p.Δ j * p.T j * p.cc j ^ p.Δ j
    + p.lam j + 1

lemma Pb_nonneg (j : ℕ) : 0 ≤ p.Pb j := sR_nonneg _ _
lemma lam_ge_one (j : ℕ) : 1 ≤ p.lam j := by
  unfold lam
  have : (1:ℝ) ≤ 2 ^ (p.Bl j + 1) := one_le_pow₀ (by norm_num)
  nlinarith [p.Zt_nonneg j]
lemma Lam_nonneg (j : ℕ) : 0 ≤ p.Lam j := sR_nonneg _ _
lemma cc_ge_one (j : ℕ) : 1 ≤ p.cc j := by
  unfold cc; nlinarith [p.Pb_nonneg j, abs_nonneg (p.κ j)]
lemma SZ_pos (j : ℕ) : 0 < p.SZ j := by
  unfold SZ; have := p.Pb_nonneg j; positivity

end Prm
end Arith
end Basis
