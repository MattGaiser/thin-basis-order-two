import Basis.Sparse.Construction

/-! # CRT, elements, the sets `S_i`, and (S1) (proof.md §S "Elements"). -/

namespace Basis.Sparse
open Finset
open scoped Function

namespace Params
variable (S : Params)

lemma p_two_le (k : ℕ) : 2 ≤ S.p k := (S.hprime k).two_le

lemma r_add_one (k : ℕ) : S.r k + 1 = S.p k := by have := S.p_two_le k; unfold r; omega

lemma not_dvd_r {h k : ℕ} (hh : h < S.D) (hk : k < S.D) : ¬ S.p h ∣ S.r k := by
  rintro ⟨c, hc⟩
  have h1 := S.hP1 h hh; have h2 := S.hP2 k hk; have h3 := S.hWP
  have h4 := S.r_add_one k; have h5 := S.hp3 k hk; have h6 := S.hp3 h hh
  have h7 := S.r_pos k
  rcases Nat.lt_or_ge c 2 with hc2 | hc2
  · interval_cases c
    · omega
    · omega
  · have : S.p h * 2 ≤ S.p h * c := Nat.mul_le_mul_left _ hc2
    omega

/-- CRT moduli: `R` and the primes -/
def a (o : Option (Fin S.D)) : ℕ := Option.elim o S.R (fun h => S.p h)

lemma hcop : Pairwise (Nat.Coprime on S.a) := by
  have hR : ∀ h : Fin S.D, Nat.Coprime S.R (S.p h) := by
    intro h
    unfold R rho
    apply Nat.Coprime.prod_left
    intro k hk
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (S.hprime h)]
    exact S.not_dvd_r h.2 (mem_range.1 hk)
  rintro (_ | h) (_ | h') hne
  · exact absurd rfl hne
  · exact hR h'
  · exact (hR h).symm
  · have : h.val ≠ h'.val := fun e => hne (by rw [Fin.ext e])
    exact (Nat.coprime_primes (S.hprime h) (S.hprime h')).2
      (fun e => this (S.hinj h h.2 h' h'.2 e))

/-- the modulus -/
def Q : ℕ := ∏ o, S.a o

lemma Q_eq : S.Q = S.R * ∏ h : Fin S.D, S.p h := Fintype.prod_option _

/-- CRT isomorphism -/
noncomputable def e : ZMod S.Q ≃+* ((o : Option (Fin S.D)) → ZMod (S.a o)) :=
  ZMod.prodEquivPi S.a S.hcop

def mkG (X : ZMod S.R) (f : (h : Fin S.D) → ZMod (S.p h)) : (o : Option (Fin S.D)) → ZMod (S.a o)
  | none => X
  | some h => f h

/-- digit vectors extended by `0` -/
def ext (x : Fin S.D → ℕ) (k : ℕ) : ℕ := if hk : k < S.D then x ⟨k, hk⟩ else 0

lemma ext_fin (x : Fin S.D → ℕ) (h : Fin S.D) : S.ext x h = x h := by simp [ext]

noncomputable def elem (i : ℕ) (x : Fin S.D → ℕ) : ZMod S.Q :=
  S.e.symm (S.mkG (low S.r (S.ext x) S.D : ℕ) (fun h => S.pc i (S.ext x) h))

lemma e_elem_none (i : ℕ) (x : Fin S.D → ℕ) :
    S.e (S.elem i x) none = ((low S.r (S.ext x) S.D : ℕ) : ZMod S.R) := by
  unfold elem; rw [RingEquiv.apply_symm_apply]; rfl

lemma e_elem_some (i : ℕ) (x : Fin S.D → ℕ) (h : Fin S.D) :
    S.e (S.elem i x) (some h) = S.pc i (S.ext x) h := by
  unfold elem; rw [RingEquiv.apply_symm_apply]; rfl

/-- digit vectors -/
def Dig : Finset (Fin S.D → ℕ) := Fintype.piFinset fun h => range (S.r h)
/-- digit pairs -/
def Om : Finset (Fin S.D → ℕ × ℕ) := Fintype.piFinset fun h => range (S.r h) ×ˢ range (S.r h)

/-- the sets `S_i` -/
noncomputable def Sset (i : ℕ) : Finset (ZMod S.Q) := S.Dig.image (S.elem i)

lemma ext_lt {x : Fin S.D → ℕ} (hx : x ∈ S.Dig) : ∀ k < S.D, S.ext x k < S.r k := by
  intro k hk
  have := Fintype.mem_piFinset.1 hx ⟨k, hk⟩
  simpa [ext, hk] using this

lemma elem_inj (i : ℕ) : Set.InjOn (S.elem i) S.Dig := by
  intro x hx y hy hxy
  have h := congrFun (congrArg S.e hxy) none
  rw [e_elem_none, e_elem_none] at h
  have := low_inj S.r_pos S.D _ _ (S.ext_lt hx) (S.ext_lt hy) h
  funext h
  have := this h h.2
  rwa [ext_fin, ext_fin] at this

lemma R_eq : S.R = ∏ h : Fin S.D, S.r h := by
  unfold R rho; rw [Fin.prod_univ_eq_prod_range]

lemma card_Dig : #S.Dig = S.R := by
  rw [Dig, Fintype.card_piFinset, R_eq]; simp

lemma card_Om : #S.Om = S.R ^ 2 := by
  rw [Om, Fintype.card_piFinset, R_eq, sq, ← prod_mul_distrib]; simp

lemma card_Sset (i : ℕ) : #(S.Sset i) = S.R := by
  rw [Sset, card_image_of_injOn (S.elem_inj i), card_Dig]

/-- Weierstrass product inequality -/
lemma one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have h1 := ih (fun i hi => hx i (mem_insert_of_mem hi))
    have h2 := hx a (mem_insert_self _ _)
    have h3 : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i hi => (hx i (mem_insert_of_mem hi)).1
    have h4 : 0 ≤ 1 - x a := by linarith
    nlinarith

/-- **(S1)**: `Q ≤ 2 n²` with `n = R`, provided `2D ≤ P`. -/
lemma Q_le (hDP : 2 * S.D ≤ S.P) : S.Q ≤ 2 * S.R ^ 2 := by
  rw [Q_eq, sq, R_eq]
  have hP : (0 : ℝ) < S.P := by have := S.hP13; positivity
  have key : (∏ h : Fin S.D, (S.p h : ℝ)) ≤ 2 * ∏ h : Fin S.D, (S.r h : ℝ) := by
    have e1 : ∀ h : Fin S.D, (S.r h : ℝ) = S.p h * (1 - 1 / S.p h) := by
      intro h
      have := S.r_add_one h
      have hp : (S.p h : ℝ) ≠ 0 := by have := S.p_two_le h; positivity
      field_simp
      have : (S.r h : ℝ) + 1 = S.p h := by exact_mod_cast this
      linarith
    simp_rw [e1]
    rw [prod_mul_distrib]
    have h1 := one_sub_sum_le_prod univ (fun h : Fin S.D => 1 / (S.p h : ℝ)) (fun h _ => by
      have := S.p_two_le h
      constructor
      · positivity
      · rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ S.p h))
    have h2 : ∑ h : Fin S.D, 1 / (S.p h : ℝ) ≤ 1 / 2 := by
      calc ∑ h : Fin S.D, 1 / (S.p h : ℝ) ≤ ∑ _h : Fin S.D, 1 / (S.P : ℝ) := by
            apply sum_le_sum; intro h _
            apply one_div_le_one_div_of_le hP
            exact_mod_cast S.hP1 h h.2
        _ = S.D / S.P := by simp [div_eq_mul_inv]
        _ ≤ 1 / 2 := by
            rw [div_le_iff₀ hP]
            have : (2 * S.D : ℝ) ≤ S.P := by exact_mod_cast hDP
            linarith
    have h3 : 0 ≤ ∏ h : Fin S.D, (S.p h : ℝ) := by positivity
    nlinarith
  have : ((S.R * ∏ h : Fin S.D, S.p h : ℕ) : ℝ) ≤ ((2 * (S.R * S.R) : ℕ) : ℝ) := by
    push_cast
    rw [R_eq]; push_cast
    have h0 : 0 ≤ ∏ h : Fin S.D, (S.r h : ℝ) := by positivity
    nlinarith
  rw [R_eq] at this
  exact_mod_cast this

lemma coprime_three : Nat.Coprime 3 S.Q := by
  unfold Q
  apply Nat.Coprime.prod_right
  rintro (_ | h) _
  · show Nat.Coprime 3 (rho S.r S.D)
    unfold rho
    apply Nat.Coprime.prod_right
    intro k hk
    have := S.hp3 k (mem_range.1 hk); have := S.r_add_one k
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    omega
  · show Nat.Coprime 3 (S.p h)
    have := S.hp3 h h.2
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    omega

lemma Q_pos : 0 < S.Q := by
  rw [Q_eq]; exact Nat.mul_pos S.R_pos (prod_pos fun h _ => by have := S.p_two_le h; omega)

end Params

end Basis.Sparse
