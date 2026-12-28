import Basis.Asm.DensityDefs
import Basis.ArithSpec

/-! # Assembly stage D: the assignments (proof.md §5, §6, §8; BLUEPRINT.md D, E1, E3, S1, S2)

Statement only (`AssignProp`); proof in `Assign*.lean`, theorem `Basis.assign`.

Layers are internal (`i`, true layer `p.I i = i + i0`). Extra parameters:
* `sp ℓ r j` — the prime supply of layer `ℓ`: residue class `r < per ℓ` of the sum annulus mod the
  period `per ℓ = 100 (I_ℓ+2)`, local index `j < nsup ℓ` (bucket indices `< Nb_ℓ`, then star
  indices of layer-`(ℓ-1)` primary edges);
* `p.Kc` — uniform cut counts (S1), `γ` — chunk extensions, `tD` — target of dummy indices.

Every requirement in `ReqD` concerns the parameters of one layer `ℓ` and is a bound in terms of
constants of layers `≤ ℓ` (`cst hRL p ℓ`, `cst hRL p (ℓ-1)`, supply `ℓ`), never of `b`; the
injectivity condition (supplies disjoint) is satisfiable by choosing supplies layer by layer.
No positional requirement on `b` is needed beyond `DensHyp`.

Final vertices: layer `c`, annulus `k`, index `a < nOut k` with `¬ inB p b c k`; encoded as
`enc c k a = Nat.pair c (Nat.pair k a)`; other indices are inert dummies. -/

namespace Basis
open Classical MeasureTheory

namespace Asg
variable (hRL : RLProp) (p : Par)

/-- period of supply reuse for layer `ℓ` -/
def per (ℓ : ℕ) : ℕ := 100 * (p.I ℓ + 2)
/-- bound on (oriented) edge indices of layer `ℓ` per sum annulus -/
noncomputable def Eb (ℓ : ℕ) : ℕ := ((p.I ℓ + 2) * (cst hRL p ℓ).V) ^ 2
/-- number of supply primes of layer `ℓ` per residue class -/
noncomputable def nsup (ℓ : ℕ) : ℕ := (cst hRL p ℓ).Nb + Eb hRL p (ℓ - 1)
/-- largest supply prime of layer `ℓ` -/
noncomputable def spMax (sp : ℕ → ℕ → ℕ → ℕ) (ℓ : ℕ) : ℕ :=
  ((Finset.range (per p ℓ)) ×ˢ (Finset.range (nsup hRL p ℓ))).sup (fun q => sp ℓ q.1 q.2)
/-- lower bound for supply primes of layer `ℓ` (Lemmas 5.2, 6.6) -/
noncomputable def primeLB (ℓ : ℕ) : ℕ := 10 * (p.I ℓ + 2) ^ 2 * ((cst hRL p ℓ).V + 1)

/-- vertex counts of neighbouring layers -/
noncomputable def Vs (j : ℕ) : ℕ :=
  (cst hRL p (j-1)).V + (cst hRL p j).V + (cst hRL p (j+1)).V
/-- local height bounds of neighbouring layers -/
noncomputable def Hs (j : ℕ) : ℝ :=
  |(cst hRL p (j-1)).H| + |(cst hRL p j).H| + |(cst hRL p (j+1)).H|
noncomputable def ηs (j : ℕ) : ℝ := min (min (cst hRL p (j-1)).η (cst hRL p j).η) (cst hRL p (j+1)).η
noncomputable def spM3 (sp : ℕ → ℕ → ℕ → ℕ) (j : ℕ) : ℕ :=
  spMax hRL p sp (j-1) + spMax hRL p sp j + spMax hRL p sp (j+1)

/-- used-graph degree bound (class `j` = last layer) -/
noncomputable def DeltaB (j : ℕ) : ℕ := 3 * (2 * p.I j + 5) * Vs hRL p j
/-- bound on the number of prescriptions of a final vertex -/
noncomputable def nprB (j : ℕ) : ℕ :=
  3 * (p.I j + 2) * (nsup hRL p (j-1) + nsup hRL p j + nsup hRL p (j+1))
/-- bound on `P x` -/
noncomputable def PmB (sp : ℕ → ℕ → ℕ → ℕ) (j : ℕ) : ℝ := (spM3 hRL p sp j : ℝ) ^ nprB hRL p j
/-- comparability constant -/
noncomputable def kapB (sp : ℕ → ℕ → ℕ → ℕ) (j : ℕ) : ℝ :=
  2 * PmB hRL p sp j * Hs hRL p j * 3 ^ p.I j / ηs hRL p j
/-- `ρ0` bound -/
noncomputable def rhoB (γ : ℕ → ℝ) (j : ℕ) : ℝ := γ j * ηs hRL p j ^ 2 / 3 ^ p.I j
/-- chunk-count bound -/
noncomputable def chiB (sp : ℕ → ℕ → ℕ → ℕ) (j : ℕ) : ℕ :=
  2 + nprB hRL p j * (p.Kc j + 2 +
    ⌈8 * (spM3 hRL p sp j : ℝ) ^ 2 * Hs hRL p j ^ 2 * 3 ^ p.I j⌉₊)

/-- Lipschitz constants (times `3^n`) of `G_n` and of the second-assignment deficit (S2) -/
noncomputable def LipGc (i : ℕ) : ℝ :=
  (((p.I i + 2) * ((cst hRL p i).V + 1) : ℕ) : ℝ) ^ 2 * (|(cst hRL p i).H| + 1) ^ 2 * 3 ^ (p.I i + 1)
noncomputable def LipDc (sp : ℕ → ℕ → ℕ → ℕ) (i : ℕ) : ℝ :=
  100 * (((p.I i + 3) * ((cst hRL p i).V + (cst hRL p (i+1)).V + 1) * (p.Kc i + 1) : ℕ) : ℝ) ^ 4 *
    spMax hRL p sp i * (|(cst hRL p i).H| + |(cst hRL p (i+1)).H| + 1) ^ 2 * 3 ^ (p.I i + 1)
/-- number of blocks per annulus: blocks have length `3^n / Λ i` -/
noncomputable def Λ (sp : ℕ → ℕ → ℕ → ℕ) (i : ℕ) : ℕ :=
  ⌈4 * (p.I i : ℝ) * (LipGc hRL p i + LipDc hRL p sp i)⌉₊ + 1
/-- integral constant of the second-assignment deficit (Lemma 6.2): `∫ ≤ DC i · ξ (i+1) · 3^n` -/
noncomputable def DC (sp : ℕ → ℕ → ℕ → ℕ) (i : ℕ) : ℝ :=
  100 * spMax hRL p sp i * (((p.I i + 3) * ((cst hRL p i).V + 1) : ℕ) : ℝ) ^ 2 *
    (|(cst hRL p i).H| + 1) * 3 ^ (p.I i + 1)
/-- bound on the number of exceptional blocks in a primary annulus of layer `i`
(`e i` = density error of Lemma 3.8). `Cnt i / Λ i = 2 I e_i + 4 I DC_i ξ_{i+1}`. -/
noncomputable def Cnt (sp : ℕ → ℕ → ℕ → ℕ) (e : ℕ → ℝ) (i : ℕ) : ℝ :=
  2 * p.I i * e i * Λ hRL p sp i + 4 * p.I i * Λ hRL p sp i * DC hRL p sp i * p.ξ (i+1)

/-- encoding of final vertices -/
def enc (c k a : ℕ) : ℕ := Nat.pair c (Nat.pair k a)

/-- Requirements on the extra parameters (all "layer-local", independent of `b`). -/
structure ReqD (sp : ℕ → ℕ → ℕ → ℕ) (γ : ℕ → ℝ) : Prop where
  prime : ∀ ℓ r j, r < per p ℓ → j < nsup hRL p ℓ → (sp ℓ r j).Prime
  inj : ∀ ℓ r j ℓ' r' j', r < per p ℓ → j < nsup hRL p ℓ → r' < per p ℓ' →
    j' < nsup hRL p ℓ' → sp ℓ r j = sp ℓ' r' j' → ℓ = ℓ' ∧ r = r' ∧ j = j'
  lb : ∀ ℓ r j, r < per p ℓ → j < nsup hRL p ℓ → primeLB hRL p ℓ ≤ sp ℓ r j
  Kc : ∀ ℓ, 40 * (p.I ℓ : ℝ) * spMax hRL p sp ℓ * (cst hRL p ℓ).H ^ 2 * 3 ^ p.I ℓ ≤ p.Kc ℓ
  γpos : ∀ ℓ, 0 < γ ℓ

/-- Description of the covering system in terms of the final vertices. -/
structure Desc (b : ℕ → ℕ) (γ : ℕ → ℝ) (tD : ℝ) (S : CovSys) : Prop where
  fin : ∀ c k a (h : a < (lay hRL p b c).o.nOut k), ¬ inB p b c k →
    S.lo (enc c k a) = ((lay hRL p b c).o.out k ⟨a, h⟩).lo ∧
    S.hi (enc c k a) = ((lay hRL p b c).o.out k ⟨a, h⟩).hi ∧
    S.t (enc c k a) = (1 + 8 / (p.I c : ℝ)) * ((lay hRL p b c).o.out k ⟨a, h⟩).ht ∧
    S.ext (enc c k a) = γ c * 3 ^ k ∧ S.cls (enc c k a) = c
  dummy : ∀ x, (¬ ∃ c k a, a < (lay hRL p b c).o.nOut k ∧ ¬ inB p b c k ∧ x = enc c k a) →
    S.nbr x = ∅ ∧ S.cls x = 0 ∧ S.P x = 1 ∧ S.t x = tD
  nch_pos : ∀ x, 0 < S.nch x
  first : ∀ x (i : Fin (S.nch x)), (i : ℕ) = 0 → S.chlo x i = S.lo x
  last : ∀ x (i : Fin (S.nch x)), (i : ℕ) + 1 = S.nch x → S.chhi x i = S.hi x
  next : ∀ x (i j : Fin (S.nch x)), (j : ℕ) = i + 1 → S.chhi x i = S.chlo x j
  lt : ∀ x (i : Fin (S.nch x)), S.chlo x i < S.chhi x i

end Asg

open Asg in
/-- **Stage D** (proof.md §5, §6, Lemmas 6.7, 6.11, 8.2; S1, S2). -/
def AssignProp : Prop :=
  ∀ (hRL : RLProp) (p : Par) (b : ℕ → ℕ) (sp : ℕ → ℕ → ℕ → ℕ) (γ : ℕ → ℝ) (tD : ℝ)
    (e : ℕ → ℝ), DensHyp hRL p b → ReqD hRL p sp γ → 0 < tD →
    (∀ i n, Prim p b i n → ∫ s in Set.Ico ((3:ℝ) ^ n) ((3:ℝ) ^ (n+1)),
      |Gd hRL p b i n s - 1| ≤ e i * 3 ^ n) →
    ∃ S : CovSys, S.Bounds (DeltaB hRL p) (PmB hRL p sp) (kapB hRL p sp) (rhoB hRL p γ) ∧
      Desc hRL p b γ tD S ∧
      (∀ x, S.nch x ≤ chiB hRL p sp (S.cls x)) ∧
      ∀ i n, Prim p b i n → ∃ bad : Finset ℕ, (bad.card : ℝ) ≤ Cnt hRL p sp e i ∧
        ∀ s : ℤ, (3:ℝ) ^ n ≤ s → (s : ℝ) < 3 ^ (n+1) →
          (∀ j ∈ bad, ¬ ((j : ℝ) * (3 ^ n / Λ hRL p sp i) ≤ s ∧
            (s : ℝ) < (j + 1) * (3 ^ n / Λ hRL p sp i))) →
          ∃ x y α β, S.Demand s x y α β

end Basis
