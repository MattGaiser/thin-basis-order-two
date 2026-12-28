import Basis.Interfaces

/-! # The replacement construction of layers.md (b1): definitions and deterministic facts.
See pair/RL.md. -/

open MeasureTheory

noncomputable section
namespace Basis
namespace RL
open Classical

/-- Configuration: everything except the random translations. -/
structure Cfg where
  R : ℕ
  K : ℕ
  L : ℕ
  t : ℕ
  B : ℕ
  P : ℕ
  Q : ℕ
  n : ℕ
  k1 : ℕ
  hL : 0 < L
  ht : 0 < t
  hB : 0 < B
  hP : R < P
  hQ : 0 < Q
  hn : 0 < n
  h3 : Nat.Coprime 3 Q
  S : Fin (K * (2 * L) * t * P) → Finset (ZMod Q)
  hS : ∀ i, (S i).card = n
  nIn : ℕ → ℕ
  hnIn : ∀ k, nIn k ≤ K
  hk1 : ∀ k, k1 ≤ k → nIn k = 0
  inp : (k : ℕ) → Fin (nIn k) → Step

namespace Cfg
variable (c : Cfg)

instance : NeZero c.Q := ⟨c.hQ.ne'⟩

/-- label count -/
abbrev tl : ℕ := c.K * (2 * c.L) * c.t * c.P

/-- copies: annulus `< k1`, input slot `< K`, macro `< 2L`, copy number `< t`. -/
abbrev ι : Type := Fin c.k1 × Fin c.K × Fin (2 * c.L) × Fin c.t

/-- The random translations. -/
abbrev Ω : Type := c.ι → ZMod c.Q

/-- Label of a copy. -/
def lab (k : ℕ) (a : Fin c.K) (m : Fin (2 * c.L)) (j : Fin c.t) : Fin c.tl :=
  finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (a, m), j),
    (⟨k % c.P, Nat.mod_lt _ (by have := c.hP; omega)⟩ : Fin c.P))

lemma lab_inj {k k' : ℕ} {a a' m m' j j'} (h : c.lab k a m j = c.lab k' a' m' j') :
    a = a' ∧ m = m' ∧ j = j' ∧ k % c.P = k' % c.P := by
  unfold lab at h
  have h1 := finProdFinEquiv.injective h
  simp only [Prod.mk.injEq] at h1
  obtain ⟨h2, h3⟩ := h1
  have h4 := finProdFinEquiv.injective h2
  simp only [Prod.mk.injEq] at h4
  obtain ⟨h5, h6⟩ := h4
  have h7 := finProdFinEquiv.injective h5
  simp only [Prod.mk.injEq] at h7
  exact ⟨h7.1, h7.2, h6, by simpa using congrArg Fin.val h3⟩

/-- The `j`-th element of the sparse set with label `λ`. -/
def elt (lam : Fin c.tl) (j : Fin c.n) : ZMod c.Q :=
  ((c.S lam).equivFin.symm (Fin.cast (c.hS lam).symm j) : ZMod c.Q)

lemma elt_mem (lam : Fin c.tl) (j : Fin c.n) : c.elt lam j ∈ c.S lam :=
  ((c.S lam).equivFin.symm _).2

lemma elt_inj (lam : Fin c.tl) {j j' : Fin c.n} (h : c.elt lam j = c.elt lam j') : j = j' := by
  unfold elt at h
  have := (c.S lam).equivFin.symm.injective (Subtype.ext h)
  exact Fin.cast_injective _ this

/-- Translation of a copy (0 outside the string). -/
def tr (ω : c.Ω) (k : ℕ) (a : Fin c.K) (m : Fin (2 * c.L)) (j : Fin c.t) : ZMod c.Q :=
  if h : k < c.k1 then ω (⟨k, h⟩, a, m, j) else 0

/-- inverse of 3 mod Q -/
def inv3 : ZMod c.Q := (3 : ZMod c.Q)⁻¹

lemma three_mul_inv3 : (3 : ZMod c.Q) * c.inv3 = 1 := by
  have := ZMod.coe_mul_inv_eq_one 3 c.h3
  simpa [inv3] using this

/-- cell index of an element `α` in copy with translation `b` on annulus `k`. -/
def idx (k : ℕ) (α b : ZMod c.Q) : ℕ := (c.inv3 ^ k * α + b).val

lemma idx_lt (k : ℕ) (α b : ZMod c.Q) : c.idx k α b < c.Q := ZMod.val_lt _

/-- integer coordinate (units `1/(LQ)`) of the left end of a cell. -/
def Ncoord (k : ℕ) (m : ℕ) (i : ℕ) : ℕ := 3 ^ k * (c.L * c.Q + m * c.Q + i)

lemma Ncoord_cast_mod (k m : ℕ) (α b : ZMod c.Q) :
    ((c.Ncoord k m (c.idx k α b) : ℕ) : ZMod c.Q) = α + 3 ^ k * b := by
  unfold Ncoord idx
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_self]
  have h : (3 : ZMod c.Q) ^ k * c.inv3 ^ k = 1 := by
    rw [← mul_pow, three_mul_inv3, one_pow]
  linear_combination α * h

/-- the step of a cell -/
def cell (k : ℕ) (m i : ℕ) (h : ℝ) : Step :=
  ⟨(c.Ncoord k m i : ℝ) / (c.L * c.Q), (c.Ncoord k m i : ℝ) / (c.L * c.Q) + 3 ^ k / (c.L * c.Q), h⟩

/-- macro `m` of annulus `k` is inside input `a` -/
def used (k : ℕ) (a : Fin (c.nIn k)) (m : Fin (2 * c.L)) : Prop :=
  (c.inp k a).lo ≤ 3 ^ k * (1 + (m : ℝ) / c.L) ∧ 3 ^ k * (1 + ((m : ℝ) + 1) / c.L) ≤ (c.inp k a).hi

/-- vertices of annulus `k` -/
def Vtx (k : ℕ) : Type :=
  {x : Fin (c.nIn k) × Fin (2 * c.L) × Fin c.t × Fin c.n // c.used k x.1 x.2.1}

instance (k : ℕ) : Fintype (c.Vtx k) := by unfold Vtx; infer_instance

/-- input slot as an element of `Fin K` -/
def slot {k : ℕ} (a : Fin (c.nIn k)) : Fin c.K := Fin.castLE (c.hnIn k) a

/-- the data of a vertex -/
def vlab {k : ℕ} (x : c.Vtx k) : Fin c.tl := c.lab k (c.slot x.1.1) x.1.2.1 x.1.2.2.1
def valpha {k : ℕ} (x : c.Vtx k) : ZMod c.Q := c.elt (c.vlab x) x.1.2.2.2
def vtr (ω : c.Ω) {k : ℕ} (x : c.Vtx k) : ZMod c.Q :=
  c.tr ω k (c.slot x.1.1) x.1.2.1 x.1.2.2.1
def vidx (ω : c.Ω) {k : ℕ} (x : c.Vtx k) : ℕ := c.idx k (c.valpha x) (c.vtr ω x)
def vN (ω : c.Ω) {k : ℕ} (x : c.Vtx k) : ℕ := c.Ncoord k x.1.2.1 (c.vidx ω x)
def vht {k : ℕ} (x : c.Vtx k) : ℝ := (c.inp k x.1.1).ht * c.Q / (c.n * c.t)
def vstep (ω : c.Ω) {k : ℕ} (x : c.Vtx k) : Step := c.cell k x.1.2.1 (c.vidx ω x) (c.vht x)

/-- copy identity of a vertex: (annulus, slot, macro, copy number) -/
def vcopy {k : ℕ} (x : c.Vtx k) : ℕ × Fin c.K × Fin (2 * c.L) × Fin c.t :=
  (k, c.slot x.1.1, x.1.2.1, x.1.2.2.1)

/-- global vertices -/
abbrev GV : Type := Σ k, c.Vtx k

/-- buckets: `M` slots per annulus -/
def M : ℕ := 2 * c.L * c.Q / c.B + 1

def bkt (s : ℝ) : ℕ :=
  annulus s * c.M + ⌊(s * c.L * c.Q - 3 ^ annulus s * c.L * c.Q) / (c.B * 3 ^ annulus s)⌋₊

/-- retained pairs: unique representation of the sum -/
def retained (lam lam' : Fin c.tl) (α β : ZMod c.Q) : Prop :=
  ∀ α' ∈ c.S lam, ∀ β' ∈ c.S lam', α' + β' = α + β → α' = α ∧ β' = β

/-- preliminary edges -/
def pre (ω : c.Ω) (v w : c.GV) : Prop :=
  c.vcopy v.2 ≠ c.vcopy w.2 ∧ (v.1 : ℤ) - w.1 ≤ c.R ∧ (w.1 : ℤ) - v.1 ≤ c.R ∧
  c.retained (c.vlab v.2) (c.vlab w.2) (c.valpha v.2) (c.valpha w.2) ∧
  c.bkt ((c.vstep ω v.2).lo + (c.vstep ω w.2).lo) = c.bkt ((c.vstep ω v.2).hi + (c.vstep ω w.2).hi)

def ebk (ω : c.Ω) (v w : c.GV) : ℕ := c.bkt ((c.vstep ω v.2).lo + (c.vstep ω w.2).lo)

/-- final edges: no witness -/
def adj (ω : c.Ω) (v w : c.GV) : Prop :=
  c.pre ω v w ∧ ∀ v' w', c.pre ω v w' → c.pre ω v' w → c.ebk ω v w' = c.ebk ω v' w → v' = v ∧ w' = w

end Cfg
end RL
end Basis
