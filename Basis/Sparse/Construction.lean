import Basis.Sparse.Digits
import Basis.Sparse.Blocks

/-! # The sparse sets: data, positions, elements (proof.md §S "Positions", "Elements").

Positions `k < D = t·t·Np·d`, `k = n·L + π·d + c` with block `n = K·t + L'` (`K, L' < t`),
packet `π < Np`, coordinate `c < d`, `L = Np·d`.  Block `n` is *special* for the labels
`K` (positive) and `L'` (negative) when `K ≠ L'`; all other labels are *ordinary* there:
blank on packets `2i, 2i+1`, and elsewhere `C_i · (digits of the previous packet)`.
Diagonal blocks (`K = L'`) are entirely ordinary (a harmless simplification: blocks are indexed
by ordered pairs, so every unordered pair gets two special blocks). -/

namespace Basis.Sparse
open Finset

/-- all data of the construction, with the hypotheses used later -/
structure Params where
  t : ℕ
  Np : ℕ
  d : ℕ
  C : Fin t → Matrix (Fin d) (Fin d) ℤ
  p : ℕ → ℕ
  g : (k : ℕ) → ZMod (p k)
  P : ℕ
  W : ℕ
  m : ℕ
  M : ℕ
  ht : 4 ≤ t
  hd : 1 ≤ d
  hNp : 2 * t ≤ Np
  hprime : ∀ k, (p k).Prime
  hp3 : ∀ k < t * t * (Np * d), p k % 3 = 2
  hinj : ∀ k < t * t * (Np * d), ∀ k' < t * t * (Np * d), p k = p k' → k = k'
  hP1 : ∀ k < t * t * (Np * d), P ≤ p k
  hP2 : ∀ k < t * t * (Np * d), p k ≤ P + W
  hg : ∀ k < t * t * (Np * d), IsPrimitiveRoot (g k) (p k - 1)
  hW1 : 1 ≤ W
  hWP : W ≤ P
  hP13 : 13 ≤ P
  hm1 : 1 ≤ m
  hm : (d : ℤ) ^ 2 * M ^ 2 * (5 * W + 1) + W + 1 ≤ 2 * m
  hPM : 2 * d * M * ((d : ℤ) ^ 2 * M ^ 2 * (5 * W + 1)) < P
  hCdet : ∀ i, IsUnit (C i).det
  hCdiff : ∀ i j, i ≠ j → IsUnit (C i - C j).det
  hM : ∀ i a b, |C i a b| ≤ M ∧ |(C i)⁻¹ a b| ≤ M
  hM' : ∀ i j a b, |(C i - C j)⁻¹ a b| ≤ M

namespace Params
variable (S : Params)

abbrev L : ℕ := S.Np * S.d
abbrev D : ℕ := S.t * S.t * S.L

/-- radices -/
def r (k : ℕ) : ℕ := S.p k - 1

lemma r_pos (k : ℕ) : 1 ≤ S.r k := by
  have := (S.hprime k).two_le; unfold r; omega

/-- the modulus of the mixed radix part -/
def R : ℕ := rho S.r S.D

lemma R_pos : 0 < S.R := rho_pos S.r_pos _

/-- matrix entries on `ℕ` indices -/
def Cn (i c c' : ℕ) : ℤ :=
  if h : i < S.t ∧ c < S.d ∧ c' < S.d then S.C ⟨i, h.1⟩ ⟨c, h.2.1⟩ ⟨c', h.2.2⟩ else 0

/-! decoders -/
def blk (k : ℕ) : ℕ := k / S.L
def bk (k : ℕ) : ℕ := S.blk k / S.t
def bl (k : ℕ) : ℕ := S.blk k % S.t
def pk (k : ℕ) : ℕ := k % S.L / S.d
def cd (k : ℕ) : ℕ := k % S.d

/-- `i` is special at `k` -/
def spec (i k : ℕ) : Prop := S.bk k ≠ S.bl k ∧ (i = S.bk k ∨ i = S.bl k)

/-- the `p_k`-component of label `i` with digits `x` -/
def pc (i : ℕ) (x : ℕ → ℕ) (k : ℕ) : ZMod (S.p k) :=
  if S.bk k ≠ S.bl k ∧ i = S.bk k then S.g k ^ x k
  else if S.bk k ≠ S.bl k ∧ i = S.bl k then -(S.g k ^ (S.r k - 1 - x k))
  else if S.pk k = 2 * i ∨ S.pk k = 2 * i + 1 then 0
  else ∑ c' ∈ range S.d, (S.Cn i (S.cd k) c' : ZMod (S.p k)) *
    (x (S.blk k * S.L + prv S.Np (S.pk k) * S.d + c') : ZMod (S.p k))

lemma pc_pos {i : ℕ} (x : ℕ → ℕ) {k : ℕ} (h1 : S.bk k ≠ S.bl k) (h2 : i = S.bk k) :
    S.pc i x k = S.g k ^ x k := by
  simp [pc, h1, h2]

lemma pc_neg {i : ℕ} (x : ℕ → ℕ) {k : ℕ} (h1 : S.bk k ≠ S.bl k) (h2 : i = S.bl k) :
    S.pc i x k = -(S.g k ^ (S.r k - 1 - x k)) := by
  have : ¬ (S.bk k ≠ S.bl k ∧ i = S.bk k) := by rw [h2]; exact fun h => h.1 h.2.symm
  rw [pc, if_neg this, if_pos ⟨h1, h2⟩]

lemma pc_blank {i : ℕ} (x : ℕ → ℕ) {k : ℕ} (h1 : ¬ S.spec i k)
    (h2 : S.pk k = 2 * i ∨ S.pk k = 2 * i + 1) : S.pc i x k = 0 := by
  unfold spec at h1
  have a1 : ¬ (S.bk k ≠ S.bl k ∧ i = S.bk k) := fun h => h1 ⟨h.1, Or.inl h.2⟩
  have a2 : ¬ (S.bk k ≠ S.bl k ∧ i = S.bl k) := fun h => h1 ⟨h.1, Or.inr h.2⟩
  rw [pc, if_neg a1, if_neg a2, if_pos h2]

lemma pc_echo {i : ℕ} (x : ℕ → ℕ) {k : ℕ} (h1 : ¬ S.spec i k)
    (h2 : ¬ (S.pk k = 2 * i ∨ S.pk k = 2 * i + 1)) : S.pc i x k =
    ∑ c' ∈ range S.d, (S.Cn i (S.cd k) c' : ZMod (S.p k)) *
      (x (S.blk k * S.L + prv S.Np (S.pk k) * S.d + c') : ZMod (S.p k)) := by
  unfold spec at h1
  have a1 : ¬ (S.bk k ≠ S.bl k ∧ i = S.bk k) := fun h => h1 ⟨h.1, Or.inl h.2⟩
  have a2 : ¬ (S.bk k ≠ S.bl k ∧ i = S.bl k) := fun h => h1 ⟨h.1, Or.inr h.2⟩
  rw [pc, if_neg a1, if_neg a2, if_neg h2]

lemma L_pos : 0 < S.L := by
  have := S.hd; have := S.hNp; have := S.ht
  exact Nat.mul_pos (by omega) (by omega)

/-- decoding a structured position -/
lemma decode {n π c : ℕ} (hπ : π < S.Np) (hc : c < S.d) :
    S.blk (n * S.L + π * S.d + c) = n ∧ S.pk (n * S.L + π * S.d + c) = π ∧
    S.cd (n * S.L + π * S.d + c) = c := by
  have h1 : π * S.d + c < S.L := by
    show π * S.d + c < S.Np * S.d
    have : (π + 1) * S.d ≤ S.Np * S.d := Nat.mul_le_mul_right _ hπ
    rw [add_mul] at this; omega
  have e : n * S.L + π * S.d + c = (π * S.d + c) + S.L * n := by ring
  have hL : 0 < S.L := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [blk, e, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt h1, zero_add]
  · rw [pk, e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
    rw [show π * S.d + c = c + S.d * π by ring, Nat.add_mul_div_left _ _ (by have := S.hd; omega),
      Nat.div_eq_of_lt hc, zero_add]
  · rw [cd, show n * S.L + π * S.d + c = c + S.d * (π + S.Np * n) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

lemma pos_lt {n π c : ℕ} (hn : n < S.t * S.t) (hπ : π < S.Np) (hc : c < S.d) :
    n * S.L + π * S.d + c < S.D := by
  have h1 : π * S.d + c < S.L := by
    show π * S.d + c < S.Np * S.d
    have : (π + 1) * S.d ≤ S.Np * S.d := Nat.mul_le_mul_right _ hπ
    rw [add_mul] at this; omega
  have : (n + 1) * S.L ≤ S.t * S.t * S.L := Nat.mul_le_mul_right _ hn
  rw [add_mul] at this; show _ < S.t * S.t * S.L; omega

/-- every position is a structured position -/
lemma pos_eq (k : ℕ) : k = S.blk k * S.L + S.pk k * S.d + S.cd k := by
  have hd : 0 < S.d := by have := S.hd; omega
  have h1 : k % S.L = k % S.L / S.d * S.d + k % S.d := by
    have := Nat.div_add_mod (k % S.L) S.d
    rw [Nat.mod_mod_of_dvd _ (Dvd.intro_left _ rfl)] at this
    linarith
  have h2 := Nat.div_add_mod k S.L
  simp only [blk, pk, cd]
  rw [mul_comm (k / S.L)]
  omega

lemma pk_lt (k : ℕ) : S.pk k < S.Np := by
  have hd : 0 < S.d := by have := S.hd; omega
  unfold pk
  rw [Nat.div_lt_iff_lt_mul hd]
  exact Nat.mod_lt _ S.L_pos

lemma cd_lt (k : ℕ) : S.cd k < S.d := Nat.mod_lt _ (by have := S.hd; omega)

lemma blk_lt {k : ℕ} (hk : k < S.D) : S.blk k < S.t * S.t := by
  unfold blk
  rw [Nat.div_lt_iff_lt_mul S.L_pos]
  exact hk

end Params

end Basis.Sparse
