import Basis.Sparse.Assemble
import Basis.SparseInputs

/-! # `SparseProp` from `SparseAlgebraProp` and `PrimeClusterProp` (proof.md §S).

Proof map: `Digits` (mixed radix, carries `carry`, borrows `borrow`), `Count` (conditional slice
counting), `Field` (special gadget, Jacobi-sum count, (S4) local 7/8 bound), `Lattice` (case (c)),
`Blocks` (carry propagation through a block, cases (a)/(b)/(c)), `Construction`/`Elements`
(positions, CRT, the sets, (S1)), `Recovery`/`S2` ((S2)), `Diff` ((S3)), `Shift` ((S4)),
`Assemble` (numerical bookkeeping).

Deviations from proof.md §S (all simplifications; the conclusion is the fixed `SparseProp`):
* blocks are indexed by *ordered* pairs `(K, L')` of labels (`t²` blocks); for `K ≠ L'` label `K` is
  positive and `L'` negative special, diagonal blocks are entirely ordinary;
* a packet is a single vector of `d` positions; a block has `Np ≥ 2t` packets, label `i` is blank
  on packets `2i, 2i+1` of every block where it is ordinary (`Np` also large enough that
  `(7/8)^Np ≤ ε`; `u` only controls the prime cluster);
* "good" pairs carry margins `[m, r − m)` at *every* position (this subsumes condition (b)), and
  `(x + y) mod r ≠ r − 1` on the two special blocks of the pair (carry-free form of (a));
* (S3) for `i = j` uses a single blank position; (S4) uses only the block `(i, j)`. -/

namespace Basis
open Finset

namespace Sparse

lemma exists_primroot (p : ℕ) (hp : p.Prime) : ∃ g : ZMod p, IsPrimitiveRoot g (p - 1) := by
  haveI := Fact.mk hp
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  refine ⟨g, ?_⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
  rw [IsPrimitiveRoot.coe_units_iff, ← hg]; exact IsPrimitiveRoot.orderOf g

lemma le_sum3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℕ)
    (x : α) (y : β) (z : γ) : f x y z ≤ ∑ a, ∑ b, ∑ c, f a b c :=
  calc f x y z ≤ ∑ c, f x y c := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ z)
    _ ≤ ∑ b, ∑ c, f x b c := single_le_sum (f := fun b => ∑ c, f x b c)
        (fun _ _ => Nat.zero_le _) (mem_univ y)
    _ ≤ _ := single_le_sum (f := fun a => ∑ b, ∑ c, f a b c) (fun _ _ => Nat.zero_le _) (mem_univ x)

lemma W_mul (P u : ℕ) : (2 * P / u ^ 3 + 1) * u ^ 3 ≤ 2 * P + u ^ 3 := by
  have := Nat.div_mul_le_self (2 * P) (u ^ 3); nlinarith

lemma matrix_bound {t d : ℕ} (C : Fin t → Matrix (Fin d) (Fin d) ℤ) : ∃ M : ℕ, 1 ≤ M ∧
    (∀ i a b, |C i a b| ≤ (M : ℤ) ∧ |(C i)⁻¹ a b| ≤ (M : ℤ)) ∧
    (∀ i j a b, |(C i - C j)⁻¹ a b| ≤ (M : ℤ)) := by
  let s1 : Fin t → Fin d → Fin d → ℕ := fun i a b => (C i a b).natAbs + ((C i)⁻¹ a b).natAbs
  let s2 : Fin t → Fin t → Fin d → Fin d → ℕ := fun i j a b => ((C i - C j)⁻¹ a b).natAbs
  refine ⟨1 + ∑ i, ∑ a, ∑ b, s1 i a b + ∑ i, ∑ j, ∑ a, ∑ b, s2 i j a b, by omega, ?_, ?_⟩
  · intro i a b
    have h1 := le_sum3 s1 i a b
    have e1 : (C i a b).natAbs ≤ s1 i a b := Nat.le_add_right _ _
    have e2 : ((C i)⁻¹ a b).natAbs ≤ s1 i a b := Nat.le_add_left _ _
    constructor
    · rw [← Int.natCast_natAbs]; exact_mod_cast (by omega)
    · rw [← Int.natCast_natAbs]; exact_mod_cast (by omega)
  · intro i j a b
    have h1 := le_sum3 (s2 i) j a b
    have h3 := single_le_sum (f := fun i => ∑ j, ∑ a, ∑ b, s2 i j a b) (fun _ _ => Nat.zero_le _)
      (mem_univ i)
    have h2 : s2 i j a b ≤ 1 + ∑ i, ∑ a, ∑ b, s1 i a b + ∑ i, ∑ j, ∑ a, ∑ b, s2 i j a b := by
      have : s2 i j a b ≤ ∑ i, ∑ j, ∑ a, ∑ b, s2 i j a b := le_trans h1 h3
      omega
    rw [← Int.natCast_natAbs]; exact_mod_cast h2

lemma arith_PM (K0 u P W : ℕ) (h1 : 40 * K0 ≤ u ^ 3) (h2 : 24 * K0 < P)
    (hW : W * u ^ 3 ≤ 2 * P + u ^ 3) : 2 * K0 * (5 * W + 1) < P := by
  rcases Nat.eq_zero_or_pos K0 with hK | hK
  · subst hK; omega
  have hu : 0 < u ^ 3 := by omega
  have e1 : 10 * K0 * (W * u ^ 3) ≤ 10 * K0 * (2 * P + u ^ 3) := Nat.mul_le_mul_left _ hW
  have e2 : 40 * K0 * P ≤ u ^ 3 * P := Nat.mul_le_mul_right P h1
  have e3 : 24 * K0 * u ^ 3 < P * u ^ 3 := Nat.mul_lt_mul_of_pos_right h2 hu
  have : 2 * K0 * (5 * W + 1) * u ^ 3 < P * u ^ 3 := by nlinarith
  exact lt_of_mul_lt_mul_right this (Nat.zero_le _)

lemma arith_bad (A Cm u P W : ℕ) (h1 : 32 * A * Cm ≤ u ^ 3) (h2 : 2 * (2 * A * (4 * Cm + 1) + 1) ≤ P)
    (hW : W * u ^ 3 ≤ 2 * P + u ^ 3) (hu : 0 < u) : 2 * A * (4 * (Cm * W) + 1) + 1 ≤ P := by
  have hu3 : 0 < u ^ 3 := by positivity
  have e1 : 8 * A * Cm * (W * u ^ 3) ≤ 8 * A * Cm * (2 * P + u ^ 3) := Nat.mul_le_mul_left _ hW
  have e2 : 32 * A * Cm * P ≤ u ^ 3 * P := Nat.mul_le_mul_right P h1
  have e3 : 2 * (2 * A * (4 * Cm + 1) + 1) * u ^ 3 ≤ P * u ^ 3 := Nat.mul_le_mul_right _ h2
  have : (2 * A * (4 * (Cm * W) + 1) + 1) * u ^ 3 ≤ P * u ^ 3 := by nlinarith
  exact le_of_mul_le_mul_right this hu3

lemma arith_P2 (p P u : ℕ) (hu : 0 < u) (hP : P ≤ p) (h : p * u ^ 3 ≤ P * (u ^ 3 + 2)) :
    p ≤ P + (2 * P / u ^ 3 + 1) := by
  have h2 : (p - P) * u ^ 3 ≤ 2 * P := by
    rw [Nat.sub_mul]; rw [mul_add] at h
    have : P * u ^ 3 ≤ p * u ^ 3 := Nat.mul_le_mul_right _ hP
    omega
  have h3 : p - P ≤ 2 * P / u ^ 3 := (Nat.le_div_iff_mul_le (by positivity)).2 h2
  omega

lemma arith_WP (P u : ℕ) (hu : 2 ≤ u) (hP : 2 ≤ P) : 2 * P / u ^ 3 + 1 ≤ P := by
  have h8 : 8 ≤ u ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ u ^ 3 := Nat.pow_le_pow_left hu 3
  have : 2 * P / u ^ 3 ≤ 2 * P / 8 := Nat.div_le_div_left h8 (by norm_num)
  omega

lemma real_bad (X N1 P : ℕ) (ε : ℝ) (hε : 0 < ε) (hεN : 1 ≤ ε * N1) (h : X * N1 + 1 ≤ P) :
    (X : ℝ) ≤ ε * (P - 1) := by
  have h1 : (X : ℝ) * N1 + 1 ≤ P := by exact_mod_cast h
  have h2 : (0 : ℝ) ≤ X := by positivity
  nlinarith

lemma real_P (N1 P : ℕ) (ε : ℝ) (hεN : 1 ≤ ε * N1) (hε : 0 < ε) (h : N1 ≤ P) : 1 ≤ ε * P := by
  have : (N1 : ℝ) ≤ P := by exact_mod_cast h
  nlinarith

lemma real_bad2 (D m N1 P : ℕ) (ε : ℝ) (hε : 0 < ε) (hεN : 1 ≤ ε * N1)
    (h : 2 * (D * N1) * (4 * m + 1) + 1 ≤ P) : (2 * (D : ℝ) * (4 * (m : ℝ) + 1)) ≤ ε * (P - 1) := by
  have := real_bad (2 * D * (4 * m + 1)) N1 P ε hε hεN (by nlinarith)
  push_cast at this
  exact this

end Sparse

open Sparse in
theorem sparse_of (hA : SparseAlgebraProp) (hP : PrimeClusterProp) : SparseProp := by
  intro t ht ε hε H0 Q0
  obtain ⟨d, hd, C, hCdet, hCdiff⟩ := hA t ht
  obtain ⟨M, hM1, hM, hM'⟩ := matrix_bound C
  obtain ⟨n1, hn1⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (7 / 8 : ℝ) < 1)
  obtain ⟨N1, hN1⟩ := exists_nat_ge (1 / ε)
  have hεN : 1 ≤ ε * N1 := by
    have := mul_le_mul_of_nonneg_left hN1 hε.le
    rwa [mul_one_div_cancel hε.ne'] at this
  obtain ⟨Np, hNp⟩ : ∃ Np, Np = 2 * t + n1 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = t * t * (Np * d) := ⟨_, rfl⟩
  obtain ⟨K0, hK0⟩ : ∃ K0, K0 = d ^ 3 * M ^ 3 := ⟨_, rfl⟩
  obtain ⟨Cm, hCm⟩ : ∃ Cm, Cm = 3 * d ^ 2 * M ^ 2 + 1 := ⟨_, rfl⟩
  obtain ⟨A, hA'⟩ : ∃ A, A = D * N1 := ⟨_, rfl⟩
  obtain ⟨X1, hX1⟩ : ∃ X, X = 32 * A * Cm := ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ X, X = 2 * (2 * A * (4 * Cm + 1) + 1) := ⟨_, rfl⟩
  obtain ⟨u, hu, P, hPu, F, hFc, hF⟩ := hP D (40 * K0 + X1 + X2 + 24 * K0 + 2 * D + Q0 + H0 +
    N1 + 16)
  have hu8 : u ≤ P := by
    have : u ≤ u ^ 8 := by
      calc u = u ^ 1 := (pow_one u).symm
        _ ≤ u ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hu3 : u ≤ u ^ 3 := by
    calc u = u ^ 1 := (pow_one u).symm
      _ ≤ u ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  obtain ⟨v, hv⟩ : ∃ v, v = u ^ 3 := ⟨_, rfl⟩
  rw [← hv] at hu3
  have hK1 : 40 * K0 ≤ u ^ 3 := by rw [← hv]; omega
  have hK2 : 24 * K0 < P := by omega
  have hX1' : 32 * A * Cm ≤ u ^ 3 := by rw [← hX1, ← hv]; omega
  have hX2' : 2 * (2 * A * (4 * Cm + 1) + 1) ≤ P := by rw [← hX2]; omega
  obtain ⟨W, hW⟩ : ∃ W, W = 2 * P / u ^ 3 + 1 := ⟨_, rfl⟩
  have hWu : W * u ^ 3 ≤ 2 * P + u ^ 3 := by rw [hW]; exact W_mul P u
  have hW1 : 1 ≤ W := by rw [hW]; exact Nat.le_add_left 1 _
  have hWP : W ≤ P := by rw [hW]; exact arith_WP P u (by omega) (by omega)
  have hDF : D ≤ #F := le_trans (Nat.le_mul_of_pos_right D (by omega)) hFc
  -- primes
  obtain ⟨G, hGF, hGc⟩ := exists_subset_card_eq hDF
  let f := G.orderEmbOfFin hGc
  let p : ℕ → ℕ := fun k => if hk : k < D then f ⟨k, hk⟩ else 5
  have hpG : ∀ k (hk : k < D), p k ∈ F := fun k hk => by
    simp only [p, dif_pos hk]; exact hGF (G.orderEmbOfFin_mem hGc _)
  have hprime : ∀ k, (p k).Prime := by
    intro k
    by_cases hk : k < D
    · exact (hF _ (hpG k hk)).1
    · simp only [p, dif_neg hk]; norm_num
  choose gg hgg using fun k => exists_primroot (p k) (hprime k)
  have hpinj : ∀ k < D, ∀ k' < D, p k = p k' → k = k' := by
    intro k hk k' hk' he
    have e1 : p k = f ⟨k, hk⟩ := dif_pos hk
    have e2 : p k' = f ⟨k', hk'⟩ := dif_pos hk'
    rw [e1, e2] at he
    exact congrArg Fin.val (f.injective he)
  have hP2 : ∀ k < D, p k ≤ P + W := fun k hk => by
    rw [hW]; exact arith_P2 _ _ _ (by omega) (hF _ (hpG k hk)).2.2.1 (hF _ (hpG k hk)).2.2.2
  have hPM : 2 * d * M * ((d : ℤ) ^ 2 * M ^ 2 * (5 * W + 1)) < P := by
    have key := arith_PM K0 u P W hK1 hK2 hWu
    have : (2 * d * M * ((d : ℤ) ^ 2 * M ^ 2 * (5 * W + 1)) : ℤ) =
        ((2 * K0 * (5 * W + 1) : ℕ) : ℤ) := by
      rw [hK0]; push_cast; ring
    rw [this]; exact_mod_cast key
  have hmm : (d : ℤ) ^ 2 * M ^ 2 * (5 * W + 1) + W + 1 ≤ 2 * ((Cm * W : ℕ) : ℤ) := by
    have : (1 : ℤ) ≤ W := by exact_mod_cast hW1
    have h0 : (0 : ℤ) ≤ (d : ℤ) ^ 2 * M ^ 2 := by positivity
    rw [hCm]; push_cast; nlinarith
  have hCm1 : 1 ≤ Cm := by rw [hCm]; omega
  have hm1 : 1 ≤ Cm * W := le_trans (by norm_num) (Nat.mul_le_mul hCm1 hW1)
  have hbadN := arith_bad A Cm u P W hX1' hX2' hWu (by omega)
  subst hD
  let S : Params := {
    t := t, Np := Np, d := d, C := C, p := p, g := gg, P := P, W := W, m := Cm * W, M := M
    ht := ht, hd := hd, hNp := by omega, hprime := hprime
    hp3 := fun k hk => (hF _ (hpG k hk)).2.1
    hinj := hpinj
    hP1 := fun k hk => (hF _ (hpG k hk)).2.2.1
    hP2 := hP2
    hg := fun k _ => hgg k
    hW1 := hW1, hWP := hWP, hP13 := by omega
    hm1 := hm1, hm := hmm, hPM := hPM
    hCdet := hCdet, hCdiff := hCdiff, hM := hM, hM' := hM' }
  refine S.sparse_out ε hε H0 Q0 (show Q0 ≤ P by omega) (show H0 < P by omega)
    (show 2 * (t * t * (Np * d)) ≤ P by omega) (real_P N1 P ε hεN hε (by omega)) ?_ ?_
  · rw [hA'] at hbadN
    exact real_bad2 _ _ N1 P ε hε hεN hbadN
  · show (7 / 8 : ℝ) ^ (Np * d) ≤ ε
    have : n1 ≤ Np * d := le_trans (by omega) (Nat.le_mul_of_pos_right _ hd)
    exact le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) this) hn1.le

end Basis
