# A thin basis of order two at Stöhr's constant: Lean 4 formalization

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25714178.svg)](https://doi.org/10.5281/zenodo.25714178)

Paper (preprint, all versions): https://doi.org/10.5281/zenodo.25714178 (v1.1: https://doi.org/10.5281/zenodo.25720192)

## The statement

> There is a set A of positive integers such that
> (1) every sufficiently large integer n can be written as n = a + b with a, b in A (a = b allowed), and
> (2) the number A(X) of elements of A in [1, X] satisfies A(X)/√X → √(8/π) ≈ 1.5958 as X → ∞.
> By the lower bound attributed to Stöhr in Nathanson's *Cassels Bases*, every basis of order two has limsup A(X)/√X ≥ √(8/π), so this constant is optimal,
> and the basis attains it as a limit.

Since v1.1 the whole identity is formalized: Lean proves Stöhr's lower bound and
**β₂ = √(8/π)**, Nathanson's constant from *Cassels Bases* (Open Problem 1, h = 2),
with the infimum attained (`Basis/Stohr.lean`, `Basis/Beta2.lean`).

```lean
def IsBasisOrderTwo (A : Set ℕ) : Prop := ∀ n : ℕ, ∃ a ∈ A, ∃ b ∈ A, a + b = n
def limsupRatio (A : Set ℕ) : EReal :=
  limsup (fun X : ℕ =>
    ((((A ∩ Set.Icc 1 X).ncard : ℝ) / Real.sqrt X : ℝ) : EReal)) atTop
def beta2 : EReal := ⨅ (A : Set ℕ) (_ : IsBasisOrderTwo A), limsupRatio A

theorem beta2_eq : beta2 = ((Real.sqrt (8 / Real.pi) : ℝ) : EReal)
theorem beta2_attained :
    ∃ A : Set ℕ, IsBasisOrderTwo A ∧ limsupRatio A = beta2
```

The reference statement is `reference/Beta2Statement.lean`; `CheckBeta2.lean`
restates it and prints the axioms.

The type in `Basis/Main.lean` matches `reference/Statement.lean`.

```lean
theorem thin_basis_order_two :
    ∃ A : Set ℕ, 0 ∉ A ∧
      (∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ a ∈ A, ∃ b ∈ A, a + b = n) ∧
      Tendsto (fun X : ℕ => ((A ∩ Set.Icc 1 X).ncard : ℝ) / Real.sqrt X)
        atTop (𝓝 (Real.sqrt (8 / Real.pi)))
```

The finite corollary gives, for every ε > 0 and all large k, a set of at most k
non-negative integers whose pairwise sums (with repetition) cover every n ≤ (π/8 − ε)k², i.e.
n(2,k) ≥ (π/8 − o(1))k².

```lean
theorem finite_basis_order_two (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ S : Finset ℕ, S.card ≤ k ∧
      ∀ n : ℕ, (n : ℝ) ≤ (Real.pi / 8 - ε) * k ^ 2 →
        ∃ a ∈ S, ∃ b ∈ S, a + b = n
```

## Build

The first build requires [elan](https://github.com/leanprover/elan) (installs Lean `v4.33.1` from
`lean-toolchain`), git, network access for the first fetch, and several GB of free disk for the Mathlib cache.

```bash
lake exe cache get   # download prebuilt Mathlib (rev 0df444a360eaa60ab8c11dca51a86af692955474)
lake build           # compiles the 100 Basis.* modules (entry point Basis/Main.lean)
```

`lake build` also prints the axioms (Main.lean ends with `#print axioms`).

## Check the axioms and the statement

```bash
lake env lean Check.lean
```

The expected axiom lists are shown below.

```
'thin_basis_order_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'finite_basis_order_two' depends on axioms: [propext, Classical.choice, Quot.sound]
```

For v1.1, `lake env lean CheckBeta2.lean` prints the same three axioms for
`stohr_frequently`, `stohr_limsup`, `stohr_le_of_bound`, `beta2_eq`,
`beta2_attained`, `limsupRatio_eq_real` and `beta2_eq_real`.

These are Lean's three standard axioms. Neither list contains `sorryAx` or
a custom axiom. The two examples in `Check.lean` restate the reviewed types
and close them with the proved theorems.

The three commands above succeeded from a fresh copy on 28 December 2026
(8,806 jobs, including all 100 Basis modules). The library target in
`lakefile.lean` includes ``globs := #[.submodules `Basis]``.

On 27 December a combined `leanchecker` run exited with code 137. Separate
kernel replays passed for all 100 project modules. To replay the modules
individually, run this loop from the project root.

```bash
find Basis -name '*.lean' | sed 's/\.lean$//; s#/#.#g' | while IFS= read -r module
do
  lake env leanchecker "$module" || exit 1
done
```

## Comparator

On 28 December 2026 `thin_basis_order_two`, `finite_basis_order_two`,
`beta2_eq` and `beta2_attained` passed Lean FRO's
[comparator](https://github.com/leanprover/comparator) against the files in
`reference/`, in its sandbox, with both the builtin Lean kernel and the
independent [nanoda](https://github.com/ammkrn/nanoda_lib) kernel, under the
comparator release for Lean 4.33 and under upstream comparator (`865edc1`,
Lean 4.35.0). For β₂ the three definitions were compared in full, and a
tampered reference (counting from 0) was rejected as a negative control.
Configs, logs, versions and scripts are in `verification/comparator-2026-12-28/`.
The VM kernel could not restrict UDP inside landrun (Landlock ABI v8).

## Layout

| Path | Content |
|------|---------|
| `Basis/Main.lean` | the two main theorems (entry point) |
| `Basis/Reduction.lean` | coverage + asymptotic upper bound ⇒ limit (Stöhr-type lower bound argument) |
| `Basis/Patch.lean` | adds an elementary set covering the few uncovered sums |
| `Basis/Final.lean` | `construction_proved`: the main construction (layers + arithmetic covering) |
| `Basis/Interfaces.lean`, `Basis/RL*.lean` | the replacement lemma (random translations of weighted intervals) |
| `Basis/Sparse/`, `Basis/SparseAlgebra.lean` | sparse label sets used by the replacement lemma |
| `Basis/Asm/` | assembly: layers, density estimates, residue assignments, counting |
| `Basis/Arith/`, `Basis/Phase.lean`, `Basis/Kronecker.lean`, `Basis/Tuning.lean` | integer covering by arithmetic progressions (phases, Kronecker-type density, PNT-free tuning primes) |
| `Basis/Corollary.lean` | the finite corollary |
| `Check.lean` | statement + axiom check |
| `reference/` | the statements as reviewed before the proof (each ends in `sorry` and is outside the proof imports) |

The proof is 20,437 lines of Lean in 100 modules. Section 4 and Appendix A
of the accompanying paper sketch the argument. The docstring of
`ArithCoverProp` in `Basis/ArithSpec.lean` still reads "to be proved". That
statement is proved as `Basis.arithCover` in `Basis/Arith/Main.lean`.

## Scope

Completing the positive asymptotic basis by adjoining zero and a finite initial
interval preserves its counting asymptotic. Together with the classical lower
bound, this gives β₂ = √(8/π) in Nathanson's Open Problem 1. Inverting the
limit gives the maximum π/8 in Open Problem 4 for order two. Since v1.1 the
lower bound and the identity for β₂ are formalized; the Open Problem 4
deduction is not.

The paper claims no advance on α₂, the liminf constant, and gives no result
for higher orders or for an error of order O(n) in the quadratic enumeration
at π/8. The finite π/8 bound was reported earlier in public repositories.
Section 5 of the accompanying paper explains the finite comparison.

## Credits and provenance

Matt Gaiser (Calgary, Canada) coordinated the work. OpenAI Codex (“Codex
Astra”) proposed the construction on 26 December 2026, drawing on methods
credited to Cinna Davis with OpenAI Codex in `solved-conjectures`.
Anthropic Claude (Fable 5.2) partially audited the argument. OpenAI Codex
reviewed the Lean statements before the proof was written. On 27 December
two Claude Opus agents and helpers re-derived the argument and wrote the
Lean proof. The auxiliary factors use Bertrand's postulate and tuning primes.

No human has checked the informal argument. The accompanying paper has
not been peer reviewed. The Lean proof is the authoritative record of
the two formalized results.


Comments in the Lean files sometimes refer to internal working notes (for example `proof.md` or `layers.md`) and to the AI agents that wrote each file. Those notes are not included. Comments have no effect on what Lean checks.


## How to cite

Matt Gaiser, *A thin basis of order two attaining Stöhr's constant (with a Lean 4 formalization)*, preprint, Zenodo, 2026. https://doi.org/10.5281/zenodo.25714178

```bibtex
@misc{gaiser2026thinbasis,
  author    = {Gaiser, Matt},
  title     = {A thin basis of order two attaining St{\"o}hr's constant (with a {Lean} 4 formalization)},
  year      = {2026},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.25714178},
  url       = {https://doi.org/10.5281/zenodo.25714178}
}
```

## License

The accompanying paper is licensed under CC BY 4.0. The Lean code is licensed under Apache-2.0.
See `LICENSE` for the code license.
