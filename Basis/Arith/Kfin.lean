import Basis.Kronecker

/-! Kronecker density over an arbitrary finite index type, and a dyadic Bertrand family. -/

namespace Basis
namespace Arith
open Finset

theorem kron_fintype (d : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ T : ℕ, ∀ (ι : Type) [Fintype ι], Fintype.card ι = d → ∀ (N : ℕ), 0 < N → ∀ (a : ι → ℤ),
      (∀ h : ι → ℤ, h ≠ 0 → (∀ r, |h r| ≤ (T:ℤ)) → ¬ ((N:ℤ) ∣ ∑ r, h r * a r)) →
      ∀ θ : ι → ℝ, ∃ t : ℕ, t < N ∧ ∀ r, ∃ z : ℤ, |θ r + (t:ℝ) * a r / N - z| ≤ ρ := by
  obtain ⟨T, hT⟩ := finite_kronecker d ρ hρ
  refine ⟨T, fun ι _ hc N hN a ha θ => ?_⟩
  let e : ι ≃ Fin d := (Fintype.equivFin ι).trans (finCongr hc)
  have hrel : ∀ h : Fin d → ℤ, h ≠ 0 → (∀ r, |h r| ≤ (T:ℤ)) →
      ¬ ((N:ℤ) ∣ ∑ r, h r * a (e.symm r)) := by
    intro h hne hb hdvd
    apply ha (fun r => h (e r)) ?_ (fun r => hb _) ?_
    · intro h0; apply hne; funext r; simpa using congrFun h0 (e.symm r)
    · have : ∑ i, h (e i) * a i = ∑ r, h r * a (e.symm r) := by
        rw [← e.sum_comp]; simp
      rw [this]; exact hdvd
  obtain ⟨t, ht, h⟩ := hT N hN (fun r => a (e.symm r)) hrel (fun r => θ (e.symm r))
  refine ⟨t, ht, fun r => ?_⟩
  simpa using h (e r)

lemma bert (n k : ℕ) (hn : n ≠ 0) : ∃ p, p.Prime ∧ 2 ^ k * n < p ∧ p ≤ 2 ^ (k + 1) * n := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ k * n) (by positivity)
  exact ⟨p, hp, h1, by rw [pow_succ]; linarith⟩

/-- `bf n k`: a prime in `(2^k n, 2^(k+1) n]`. -/
noncomputable def bf (n k : ℕ) : ℕ := if h : n ≠ 0 then Classical.choose (bert n k h) else 0

lemma bf_spec {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    (bf n k).Prime ∧ 2 ^ k * n < bf n k ∧ bf n k ≤ 2 ^ (k + 1) * n := by
  unfold bf; rw [dif_pos hn]; exact Classical.choose_spec (bert n k hn)

lemma bf_strictMono {n : ℕ} (hn : n ≠ 0) : StrictMono (bf n) := by
  apply strictMono_nat_of_lt_succ
  intro k
  exact lt_of_le_of_lt (bf_spec hn k).2.2 (bf_spec hn (k+1)).2.1

end Arith
end Basis
