import Basis.Asm.Assign2
import Basis.IntervalColoring
import Basis.PieceCount

/-! # Stage D, part 3: pieces, colourings, prescriptions, used pairs, the covering system

Prescriptions of a final vertex are described by *sources* `Src c u O ρ` (object `O`, role `ρ`):
(A1) left end of a primary edge of its own layer (first pieces), (A2) right end (residue 0),
(A3) right end of a star edge (residue 0); for a child `u` of `U = par u`:
(B1) `U` left in a primary edge (inherited colour of the piece containing `u`), (B2) `U` right
(0), (B3) two-child pair `(u,y)` (second pieces, prime of the layer-`c` bucket of `uy`),
(B4) two-child pair `(y,u)` (0), (B5) star pair (second pieces, star prime). -/

namespace Basis
open Classical MeasureTheory

namespace Asg

/-- index of a piece: (left vertex, right vertex, piece number) -/
abbrev Idx := (ℕ × ℕ) × (ℕ × ℕ) × ℕ

/-- colouring of a finite interval family (Lemma 4.1), as integers -/
noncomputable def colOf (S : Finset Idx) (lf rf : Idx → ℝ) (m : ℕ) : Idx → ℤ :=
  if hm : 0 < m then fun i => (((B2.interval_coloring lf rf m hm S).choose i : Fin m) : ℕ)
  else fun _ => 0

/-- a prescription: nothing/zero, a constant residue, or piecewise residues on the full pieces
`[a + r h, a + (r+1) h]`, `r < R` (0 elsewhere) -/
inductive Role
  | zero
  | cst (c : ℤ)
  | pcs (a h : ℝ) (R : ℕ) (col : ℕ → ℤ)

namespace Role
noncomputable def val : Role → ℝ → ℤ
  | zero, _ => 0
  | cst c, _ => c
  | pcs a h R col, z => if a < z ∧ ⌊(z - a) / h⌋₊ < R then col ⌊(z - a) / h⌋₊ else 0
noncomputable def bp : Role → Finset ℝ
  | pcs a h R _ => (Finset.range (R + 1)).image (fun r : ℕ => a + (r : ℝ) * h)
  | _ => ∅
end Role

/-- `K(J, W)` for the piece `J = [a + r h, a + (r+1) h]` and `W = [w.lo, w.hi]` -/
noncomputable def Kl (a h : ℝ) (r : ℕ) (w : Step) : ℝ := a + (r + 1) * h + w.lo
noncomputable def Kr (a h : ℝ) (r : ℕ) (w : Step) : ℝ := a + r * h + w.hi

/-- second-piece length `(1 + 1/(4I)) / (m q t_x t_y)` -/
noncomputable def h2 (I m q : ℕ) (tx ty : ℝ) : ℝ := (1 + 1 / (4 * (I : ℝ))) / (m * q * tx * ty)

namespace ACtx
variable (C : ACtx)

/-- vertices of layer `c` in the annuli `[n - I - 1, n]` -/
noncomputable def win (c n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc (n - (C.I c + 1)) n).biUnion
    (fun k => (Finset.range (C.nO c k)).image (fun a => (k, a)))

/-! ## first pieces (S1) -/

/-- prime of the bucket label `β` (layer `c`, annulus `n`) -/
noncomputable def mβ (c n β : ℕ) : ℕ := C.prm (c, n, C.bidx c n β)
noncomputable def mb (c n : ℕ) (u v : ℕ × ℕ) : ℕ := C.prm (C.bobj c n u v)
/-- target first-piece length `h_{uv}` -/
noncomputable def hh (c n : ℕ) (u v : ℕ × ℕ) : ℝ :=
  (1 + 1 / (C.I c : ℝ)) / (C.mb c n u v * ((1 + 4 / (C.I c : ℝ)) * C.d c u) *
    ((1 + 4 / (C.I c : ℝ)) * C.d c v))
/-- sub-steps per first piece -/
noncomputable def L1 (c n : ℕ) (u v : ℕ × ℕ) : ℕ := ⌈C.hh c n u v / C.gw c u⌉₊
/-- first-piece length -/
noncomputable def h1 (c n : ℕ) (u v : ℕ × ℕ) : ℝ := C.L1 c n u v * C.gw c u
/-- number of first pieces -/
noncomputable def R1 (c n : ℕ) (u v : ℕ × ℕ) : ℕ :=
  ⌊((C.st c u).hi - (C.st c u).lo) / C.h1 c n u v⌋₊

noncomputable def F1 (c n β : ℕ) : Finset Idx :=
  ((C.win c n ×ˢ C.win c n).filter (fun e => C.pe c n e.1 e.2 ∧ C.eb c e.1 e.2 = β)).biUnion
    (fun e => (Finset.range (C.R1 c n e.1 e.2)).image (fun r => (e.1, e.2, r)))
noncomputable def lf1 (c n : ℕ) (i : Idx) : ℝ :=
  Kl (C.st c i.1).lo (C.h1 c n i.1 i.2.1) i.2.2 (C.st c i.2.1)
noncomputable def rf1 (c n : ℕ) (i : Idx) : ℝ :=
  Kr (C.st c i.1).lo (C.h1 c n i.1 i.2.1) i.2.2 (C.st c i.2.1)
/-- first colouring of the bucket `β` -/
noncomputable def col1 (c n β : ℕ) : Idx → ℤ := colOf (C.F1 c n β) (C.lf1 c n) (C.rf1 c n) (C.mβ c n β)

/-- run (first piece) of a child `u` (layer `ℓ+1`) of the left end `U` of `(U,Z)` -/
noncomputable def run (ℓ n : ℕ) (U Z u : ℕ × ℕ) : ℕ := C.sig ℓ u / C.L1 ℓ n U Z
/-- inherited colour -/
noncomputable def inh (ℓ n : ℕ) (U Z u : ℕ × ℕ) : ℤ :=
  if C.run ℓ n U Z u < C.R1 ℓ n U Z then C.col1 ℓ n (C.eb ℓ U Z) (U, Z, C.run ℓ n U Z u) else 0

/-! ## second pieces: two-child case -/

noncomputable def h2t (ℓ n : ℕ) (U Z x y : ℕ × ℕ) : ℝ :=
  h2 (C.I ℓ) (C.mb ℓ n U Z) (C.mβ (ℓ+1) n (C.eb (ℓ+1) x y)) (C.tt (ℓ+1) x) (C.tt (ℓ+1) y)
noncomputable def R2t (ℓ n : ℕ) (U Z x y : ℕ × ℕ) : ℕ :=
  ⌊((C.st (ℓ+1) x).hi - (C.st (ℓ+1) x).lo) / C.h2t ℓ n U Z x y⌋₊
noncomputable def grp2 (ℓ n : ℕ) (U Z : ℕ × ℕ) (r β : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (C.win (ℓ+1) n ×ˢ C.win (ℓ+1) n).filter (fun e => C.chd ℓ U e.1 ∧ C.run ℓ n U Z e.1 = r ∧
    C.chd ℓ Z e.2 ∧ C.ad (ℓ+1) e.1 e.2 ∧ C.eb (ℓ+1) e.1 e.2 = β)
noncomputable def F2 (ℓ n : ℕ) (U Z : ℕ × ℕ) (r β : ℕ) : Finset Idx :=
  (C.grp2 ℓ n U Z r β).biUnion
    (fun e => (Finset.range (C.R2t ℓ n U Z e.1 e.2)).image (fun r' => (e.1, e.2, r')))
noncomputable def lf2 (ℓ n : ℕ) (U Z : ℕ × ℕ) (i : Idx) : ℝ :=
  Kl (C.st (ℓ+1) i.1).lo (C.h2t ℓ n U Z i.1 i.2.1) i.2.2 (C.st (ℓ+1) i.2.1)
noncomputable def rf2 (ℓ n : ℕ) (U Z : ℕ × ℕ) (i : Idx) : ℝ :=
  Kr (C.st (ℓ+1) i.1).lo (C.h2t ℓ n U Z i.1 i.2.1) i.2.2 (C.st (ℓ+1) i.2.1)
noncomputable def col2 (ℓ n : ℕ) (U Z : ℕ × ℕ) (r β : ℕ) : Idx → ℤ :=
  colOf (C.F2 ℓ n U Z r β) (C.lf2 ℓ n U Z) (C.rf2 ℓ n U Z) (C.mβ (ℓ+1) n β)

/-! ## second pieces: star case -/

noncomputable def h2s (ℓ n : ℕ) (U Z x : ℕ × ℕ) : ℝ :=
  h2 (C.I ℓ) (C.mb ℓ n U Z) (C.prm (C.sobj ℓ n U Z)) (C.tt (ℓ+1) x) (C.tt ℓ Z)
noncomputable def R2s (ℓ n : ℕ) (U Z x : ℕ × ℕ) : ℕ :=
  ⌊((C.st (ℓ+1) x).hi - (C.st (ℓ+1) x).lo) / C.h2s ℓ n U Z x⌋₊
noncomputable def grp3 (ℓ n : ℕ) (U Z : ℕ × ℕ) (r : ℕ) : Finset (ℕ × ℕ) :=
  (C.win (ℓ+1) n).filter (fun x => C.chd ℓ U x ∧ C.run ℓ n U Z x = r)
noncomputable def F3 (ℓ n : ℕ) (U Z : ℕ × ℕ) (r : ℕ) : Finset Idx :=
  (C.grp3 ℓ n U Z r).biUnion
    (fun x => (Finset.range (C.R2s ℓ n U Z x)).image (fun r' => (x, Z, r')))
noncomputable def lf3 (ℓ n : ℕ) (U Z : ℕ × ℕ) (i : Idx) : ℝ :=
  Kl (C.st (ℓ+1) i.1).lo (C.h2s ℓ n U Z i.1) i.2.2 (C.st ℓ Z)
noncomputable def rf3 (ℓ n : ℕ) (U Z : ℕ × ℕ) (i : Idx) : ℝ :=
  Kr (C.st (ℓ+1) i.1).lo (C.h2s ℓ n U Z i.1) i.2.2 (C.st ℓ Z)
noncomputable def col3 (ℓ n : ℕ) (U Z : ℕ × ℕ) (r : ℕ) : Idx → ℤ :=
  colOf (C.F3 ℓ n U Z r) (C.lf3 ℓ n U Z) (C.rf3 ℓ n U Z) (C.prm (C.sobj ℓ n U Z))

/-! ## sources of prescriptions -/

def SA1 (c : ℕ) (u : ℕ × ℕ) (O : Obj) (ρ : Role) : Prop :=
  ∃ n z, C.pe c n u z ∧ O = C.bobj c n u z ∧
    ρ = Role.pcs (C.st c u).lo (C.h1 c n u z) (C.R1 c n u z)
      (fun r => C.col1 c n (C.eb c u z) (u, z, r))
def SA2 (c : ℕ) (u : ℕ × ℕ) (O : Obj) (ρ : Role) : Prop :=
  ∃ n z, C.pe c n z u ∧ O = C.bobj c n z u ∧ ρ = Role.zero
def SA3 (c : ℕ) (u : ℕ × ℕ) (O : Obj) (ρ : Role) : Prop :=
  ∃ n z, C.pe c n z u ∧ C.inB c z.1 ∧ O = C.sobj c n z u ∧ ρ = Role.zero
def SB1 (c : ℕ) (u : ℕ × ℕ) (O : Obj) (ρ : Role) : Prop :=
  ∃ ℓ n Z, c = ℓ + 1 ∧ C.inB ℓ u.1 ∧ C.pe ℓ n (C.par ℓ u) Z ∧ O = C.bobj ℓ n (C.par ℓ u) Z ∧
    ρ = Role.cst (C.inh ℓ n (C.par ℓ u) Z u)
def SB2 (c : ℕ) (u : ℕ × ℕ) (O : Obj) (ρ : Role) : Prop :=
  ∃ ℓ n Z, c = ℓ + 1 ∧ C.inB ℓ u.1 ∧ C.pe ℓ n Z (C.par ℓ u) ∧ O = C.bobj ℓ n Z (C.par ℓ u) ∧
    ρ = Role.zero
def SB3 (c : ℕ) (u : ℕ × ℕ) (O : Obj) (ρ : Role) : Prop :=
  ∃ ℓ n y, c = ℓ + 1 ∧ C.inB ℓ u.1 ∧ C.inB ℓ y.1 ∧ C.ad c u y ∧
    C.pe ℓ n (C.par ℓ u) (C.par ℓ y) ∧
    C.run ℓ n (C.par ℓ u) (C.par ℓ y) u < C.R1 ℓ n (C.par ℓ u) (C.par ℓ y) ∧
    O = C.bobj c n u y ∧
    ρ = Role.pcs (C.st c u).lo (C.h2t ℓ n (C.par ℓ u) (C.par ℓ y) u y)
      (C.R2t ℓ n (C.par ℓ u) (C.par ℓ y) u y)
      (fun r => C.col2 ℓ n (C.par ℓ u) (C.par ℓ y) (C.run ℓ n (C.par ℓ u) (C.par ℓ y) u)
        (C.eb c u y) (u, y, r))
def SB4 (c : ℕ) (u : ℕ × ℕ) (O : Obj) (ρ : Role) : Prop :=
  ∃ ℓ n y, c = ℓ + 1 ∧ C.inB ℓ u.1 ∧ C.inB ℓ y.1 ∧ C.ad c y u ∧
    C.pe ℓ n (C.par ℓ y) (C.par ℓ u) ∧
    C.run ℓ n (C.par ℓ y) (C.par ℓ u) y < C.R1 ℓ n (C.par ℓ y) (C.par ℓ u) ∧
    O = C.bobj c n y u ∧ ρ = Role.zero
def SB5 (c : ℕ) (u : ℕ × ℕ) (O : Obj) (ρ : Role) : Prop :=
  ∃ ℓ n Z, c = ℓ + 1 ∧ C.inB ℓ u.1 ∧ C.pe ℓ n (C.par ℓ u) Z ∧ ¬ C.inB ℓ Z.1 ∧
    C.run ℓ n (C.par ℓ u) Z u < C.R1 ℓ n (C.par ℓ u) Z ∧ O = C.sobj ℓ n (C.par ℓ u) Z ∧
    ρ = Role.pcs (C.st c u).lo (C.h2s ℓ n (C.par ℓ u) Z u) (C.R2s ℓ n (C.par ℓ u) Z u)
      (fun r => C.col3 ℓ n (C.par ℓ u) Z (C.run ℓ n (C.par ℓ u) Z u) (u, Z, r))

/-- `(O, ρ)` is a prescription of the final vertex `u` of layer `c` -/
def Src (c : ℕ) (u : ℕ × ℕ) (O : Obj) (ρ : Role) : Prop :=
  C.SA1 c u O ρ ∨ C.SA2 c u O ρ ∨ C.SA3 c u O ρ ∨ C.SB1 c u O ρ ∨ C.SB2 c u O ρ ∨
    C.SB3 c u O ρ ∨ C.SB4 c u O ρ ∨ C.SB5 c u O ρ

/-- used pairs (Def 6.8) with primary layer `i` and sum annulus `n`: (a) both final in a primary
edge, (b) star, (c) two-child -/
def UsedAt (c : ℕ) (u : ℕ × ℕ) (c' : ℕ) (v : ℕ × ℕ) (i n : ℕ) : Prop :=
  (c = i ∧ c' = i ∧ C.pe i n u v ∧ ¬ C.inB i u.1) ∨
  (c = i + 1 ∧ c' = i ∧ C.vld c u ∧ C.inB i u.1 ∧ C.pe i n (C.par i u) v ∧
    ¬ C.inB i v.1 ∧ C.run i n (C.par i u) v u < C.R1 i n (C.par i u) v) ∨
  (c = i + 1 ∧ c' = i + 1 ∧ C.inB i u.1 ∧ C.inB i v.1 ∧ C.ad c u v ∧
    C.pe i n (C.par i u) (C.par i v) ∧
    C.run i n (C.par i u) (C.par i v) u < C.R1 i n (C.par i u) (C.par i v))

def Used (c : ℕ) (u : ℕ × ℕ) (c' : ℕ) (v : ℕ × ℕ) : Prop := ∃ i n, C.UsedAt c u c' v i n

/-! ## prescriptions, primes, residues, chunks of a final vertex -/

noncomputable def box (c k : ℕ) : Finset Obj :=
  ({c - 1, c, c + 1} : Finset ℕ) ×ˢ (Finset.Icc k (k + C.I c + 1)) ×ˢ
    Finset.range (nsup C.hRL C.p (c-1) + nsup C.hRL C.p c + nsup C.hRL C.p (c+1))

noncomputable def objs (c : ℕ) (u : ℕ × ℕ) : Finset Obj :=
  (C.box c u.1).filter (fun O => C.OK O ∧ ∃ ρ, C.Src c u O ρ)

noncomputable def role (c : ℕ) (u : ℕ × ℕ) (O : Obj) : Role :=
  if h : ∃ ρ, C.Src c u O ρ then h.choose else Role.zero

noncomputable def prs (c : ℕ) (u : ℕ × ℕ) : Finset ℕ := (C.objs c u).image C.prm
noncomputable def PP (c : ℕ) (u : ℕ × ℕ) : ℕ := ∏ q ∈ C.prs c u, q

/-- prescribed residue modulo the prime `q` at the point `z` -/
noncomputable def rv (c : ℕ) (u : ℕ × ℕ) (q : ℕ) (z : ℝ) : ℤ :=
  if h : ∃ O ∈ C.objs c u, C.prm O = q then (C.role c u h.choose).val z else 0

/-- chunk boundaries -/
noncomputable def bps (c : ℕ) (u : ℕ × ℕ) : Finset ℝ :=
  insert (C.st c u).lo (insert (C.st c u).hi
    (((C.objs c u).biUnion (fun O => (C.role c u O).bp)).filter
      (fun z => (C.st c u).lo < z ∧ z < (C.st c u).hi)))

noncomputable def ept (c : ℕ) (u : ℕ × ℕ) : Fin (C.bps c u).card ↪o ℝ :=
  (C.bps c u).orderEmbOfFin rfl

/-- residue of a chunk with midpoint `z` (CRT) -/
noncomputable def crt (c : ℕ) (u : ℕ × ℕ) (z : ℝ) : ℤ :=
  if h : (∀ q ∈ C.prs c u, q ≠ 0) ∧ Set.Pairwise (C.prs c u : Set ℕ) (Function.onFun Nat.Coprime id) then
    (Nat.chineseRemainderOfFinset (fun q => ((C.rv c u q z) % q).toNat) id (C.prs c u) h.1 h.2 : ℕ)
  else 0

/-- candidate neighbours -/
noncomputable def nbox (c k : ℕ) : Finset (ℕ × (ℕ × ℕ)) :=
  ({c - 1, c, c + 1} : Finset ℕ) ×ˢ ((Finset.Icc (k - (C.I c + 1)) (k + C.I c + 1)) ×ˢ
    Finset.range (Vs C.hRL C.p c))

noncomputable def nbrs (c : ℕ) (u : ℕ × ℕ) : Finset ℕ :=
  ((C.nbox c u.1).filter (fun t => C.vld t.1 t.2 ∧ ¬ C.inB t.1 t.2.1 ∧
    (C.Used c u t.1 t.2 ∨ C.Used t.1 t.2 c u))).image (fun t => enc t.1 t.2.1 t.2.2)

/-! ## decoding indices -/

def dc (x : ℕ) : ℕ := x.unpair.1
def du (x : ℕ) : ℕ × ℕ := (x.unpair.2.unpair.1, x.unpair.2.unpair.2)
def FinV (x : ℕ) : Prop := C.vld (dc x) (du x) ∧ ¬ C.inB (dc x) (du x).1

lemma dc_enc (c k a : ℕ) : dc (enc c k a) = c := by simp [dc, enc]
lemma du_enc (c k a : ℕ) : du (enc c k a) = (k, a) := by simp [du, enc]

noncomputable def nch (x : ℕ) : ℕ := if C.FinV x then (C.bps (dc x) (du x)).card - 1 else 1

lemma nch_lt (x : ℕ) (h : C.FinV x) (i : Fin (C.nch x)) :
    i.1 + 1 < (C.bps (dc x) (du x)).card := by
  have := i.2; simp only [nch, if_pos h] at this; omega

noncomputable def chlo (x : ℕ) (i : Fin (C.nch x)) : ℝ :=
  if h : C.FinV x then C.ept (dc x) (du x) ⟨i.1, by have := C.nch_lt x h i; omega⟩ else 0
noncomputable def chhi (x : ℕ) (i : Fin (C.nch x)) : ℝ :=
  if h : C.FinV x then C.ept (dc x) (du x) ⟨i.1 + 1, C.nch_lt x h i⟩ else 1

/-- **The covering system.** -/
noncomputable def S : CovSys where
  lo x := if C.FinV x then (C.st (dc x) (du x)).lo else 0
  hi x := if C.FinV x then (C.st (dc x) (du x)).hi else 1
  t x := if C.FinV x then C.tt (dc x) (du x) else C.tD
  ext x := if C.FinV x then C.γ (dc x) * 3 ^ (du x).1 else 1
  cls x := if C.FinV x then dc x else 0
  P x := if C.FinV x then C.PP (dc x) (du x) else 1
  nch := C.nch
  chlo := C.chlo
  chhi := C.chhi
  res x i := if C.FinV x then C.crt (dc x) (du x) ((C.chlo x i + C.chhi x i) / 2) else 0
  nbr x := if C.FinV x then C.nbrs (dc x) (du x) else ∅

end ACtx
end Asg
end Basis
