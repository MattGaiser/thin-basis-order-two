import Basis.Sparse.Shift
import Basis.Interfaces

/-! # From the construction to the `SparseProp` conclusion, given numerical conditions. -/

namespace Basis.Sparse
open Finset
open scoped Pointwise

namespace Params
variable (S : Params)

def pair (x y : Fin S.D → ℕ) : Fin S.D → ℕ × ℕ := fun h => (x h, y h)

lemma pair_mem {x y : Fin S.D → ℕ} (hx : x ∈ S.Dig) (hy : y ∈ S.Dig) : S.pair x y ∈ S.Om := by
  simp only [Om, Fintype.mem_piFinset, mem_product, pair]
  exact fun h => ⟨Fintype.mem_piFinset.1 hx h, Fintype.mem_piFinset.1 hy h⟩

@[simp] lemma fx_pair (x y : Fin S.D → ℕ) : S.fx (S.pair x y) = x := rfl
@[simp] lemma fy_pair (x y : Fin S.D → ℕ) : S.fy (S.pair x y) = y := rfl

lemma fx_mem {ω : Fin S.D → ℕ × ℕ} (hω : ω ∈ S.Om) : S.fx ω ∈ S.Dig := by
  simp only [Dig, Fintype.mem_piFinset, fx]
  intro h; exact (mem_product.1 (Fintype.mem_piFinset.1 hω h)).1
lemma fy_mem {ω : Fin S.D → ℕ × ℕ} (hω : ω ∈ S.Om) : S.fy ω ∈ S.Dig := by
  simp only [Dig, Fintype.mem_piFinset, fy]
  intro h; exact (mem_product.1 (Fintype.mem_piFinset.1 hω h)).2

lemma Om_eq_pair {ω : Fin S.D → ℕ × ℕ} : S.pair (S.fx ω) (S.fy ω) = ω := rfl

theorem sparse_out (ε : ℝ) (hε : 0 < ε) (H0 Q0 : ℕ) (hQ0 : Q0 ≤ S.P) (hH0 : H0 < S.P)
    (hDP : 2 * S.D ≤ S.P) (hεP : 1 ≤ ε * S.P)
    (hbad : (2 * S.D * (4 * S.m + 1) : ℝ) ≤ ε * (S.P - 1)) (hL : (7 / 8 : ℝ) ^ S.L ≤ ε) :
    ∃ (Q n : ℕ) (_ : NeZero Q), Q0 ≤ Q ∧ Nat.Coprime 3 Q ∧ Q ≤ 2 * n ^ 2 ∧
    ∃ Sf : Fin S.t → Finset (ZMod Q),
      (∀ i, (Sf i).card = n) ∧
      (∀ i j, i ≠ j → ((((Sf i) ×ˢ (Sf j)).filter (fun p => ∃ q ∈ (Sf i) ×ˢ (Sf j),
          q ≠ p ∧ q.1 + q.2 = p.1 + p.2)).card : ℝ) ≤ ε * n ^ 2) ∧
      (∀ i j, (((Sf i) - (Sf j)).card : ℝ) ≤ ε * Q) ∧
      (∀ i j, i ≠ j → ∀ (u : (ZMod Q)ˣ) (h : ℤ), 0 < |h| → |h| ≤ H0 →
        ((((Sf i) ×ˢ (Sf j)).filter (fun p => p.1 - p.2 + (u : ZMod Q) * h ∈ (Sf i) - (Sf j))).card
          : ℝ) ≤ ε * n ^ 2) := by
  classical
  have hP0 : (0 : ℝ) < S.P := by have := S.hP13; positivity
  have hP1 : (1 : ℝ) ≤ S.P - 1 := by have : (13 : ℝ) ≤ S.P := by exact_mod_cast S.hP13
                                     linarith
  have hD0 : 0 < S.D := Nat.mul_pos (by have := S.ht; positivity) S.L_pos
  have hOm : (#S.Om : ℝ) = (S.R : ℝ) ^ 2 := by rw [card_Om]; push_cast; ring
  refine ⟨S.Q, S.R, ⟨S.Q_pos.ne'⟩, ?_, S.coprime_three, S.Q_le hDP, fun i => S.Sset i, ?_, ?_, ?_,
    ?_⟩
  · -- Q0 ≤ Q
    have h0 : (0 : ℕ) < S.D := hD0
    have : S.p 0 ∣ S.Q := by
      rw [Q_eq]; exact Dvd.dvd.mul_left (dvd_prod_of_mem (fun h : Fin S.D => S.p h)
        (mem_univ (⟨0, h0⟩ : Fin S.D))) _
    have := Nat.le_of_dvd S.Q_pos this
    have := S.hP1 0 h0
    omega
  · intro i; exact S.card_Sset i
  · -- (S2)
    intro i j hij
    have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
    set Cs := {ω ∈ S.Om | ∃ ω' ∈ S.Om, ω' ≠ ω ∧
      S.elem i (S.fx ω') + S.elem j (S.fy ω') = S.elem i (S.fx ω) + S.elem j (S.fy ω)} with hCs
    have hsub : ((S.Sset i) ×ˢ (S.Sset j)).filter (fun p => ∃ q ∈ (S.Sset i) ×ˢ (S.Sset j),
        q ≠ p ∧ q.1 + q.2 = p.1 + p.2) ⊆
        Cs.image (fun ω => (S.elem i (S.fx ω), S.elem j (S.fy ω))) := by
      intro p hp
      obtain ⟨hp1, q, hq, hqp, hsum⟩ := Finset.mem_filter.1 hp
      obtain ⟨x, hx, hx'⟩ := mem_image.1 (mem_product.1 hp1).1
      obtain ⟨y, hy, hy'⟩ := mem_image.1 (mem_product.1 hp1).2
      obtain ⟨x', hx2, hx2'⟩ := mem_image.1 (mem_product.1 hq).1
      obtain ⟨y', hy2, hy2'⟩ := mem_image.1 (mem_product.1 hq).2
      refine mem_image.2 ⟨S.pair x y, Finset.mem_filter.2 ⟨S.pair_mem hx hy, S.pair x' y',
        S.pair_mem hx2 hy2, fun he => hqp ?_, ?_⟩, ?_⟩
      · have e1 : x' = x := by rw [← S.fx_pair x' y', he, fx_pair]
        have e2 : y' = y := by rw [← S.fy_pair x' y', he, fy_pair]
        rw [Prod.ext_iff, ← hx2', ← hy2', ← hx', ← hy', e1, e2]; exact ⟨rfl, rfl⟩
      · simp only [fx_pair, fy_pair]; rw [hx2', hy2', hx', hy']; exact hsum
      · simp only [fx_pair, fy_pair]; rw [hx', hy']
    have h1 := (card_le_card hsub).trans card_image_le
    have h2 := S.collide_le i.2 j.2 hij'
    have h3 := S.bad_le i j
    have h4 : (#Cs : ℝ) ≤ 2 * #{ω ∈ S.Om | ¬ S.good i j ω} := by
      have : #Cs ≤ 2 * #{ω ∈ S.Om | ¬ S.good i j ω} := by convert h2
      exact_mod_cast this
    have h5 : (#{ω ∈ S.Om | ¬ S.good i j ω} : ℝ) * (S.P - 1) ≤ S.D * ((4 * S.m + 1) * #S.Om) := by
      have := h3
      have hP' : ((S.P - 1 : ℕ) : ℝ) = (S.P : ℝ) - 1 := by
        rw [Nat.cast_sub (by have := S.hP13; omega)]; simp
      rw [← hP']; exact_mod_cast this
    have h6 : (#Cs : ℝ) * (S.P - 1) ≤ ε * (S.P - 1) * #S.Om := by
      have : (0 : ℝ) ≤ #S.Om := by positivity
      nlinarith
    have h7 : (#Cs : ℝ) ≤ ε * #S.Om := by
      exact le_of_mul_le_mul_right (by linarith : (#Cs : ℝ) * (S.P - 1) ≤ ε * #S.Om * (S.P - 1))
        (by linarith)
    rw [hOm] at h7
    calc _ ≤ (#Cs : ℝ) := by exact_mod_cast h1
      _ ≤ _ := h7
  · -- (S3)
    intro i j
    by_cases hij : i = j
    · subst hij
      set h0 : Fin S.D := ⟨(i.val * S.t + i.val) * S.L + 2 * i.val * S.d + 0, by
        apply S.pos_lt
        · have : (i.val + 1) * S.t ≤ S.t * S.t := Nat.mul_le_mul_right _ i.2
          rw [add_mul] at this; omega
        · have := S.hNp; omega
        · exact S.hd⟩ with hh0
      have hdec := S.decode (n := i.val * S.t + i.val) (π := 2 * i.val) (c := 0)
        (by have := S.hNp; omega) S.hd
      have hb : ¬ S.spec i h0 := by
        intro hs
        have hbk : S.bk h0 = i.val := by
          simp only [bk, hh0, hdec.1]
          rw [show i.val * S.t + i.val = i.val + S.t * i.val by ring,
            Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt i.2, zero_add]
        have hbl : S.bl h0 = i.val := by
          simp only [bl, hh0, hdec.1]
          rw [show i.val * S.t + i.val = i.val + S.t * i.val by ring, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt i.2]
        exact hs.1 (by rw [hbk, hbl])
      have h1 := S.diff_eq i.2 hb hdec.2.1
      have h2 : (S.P : ℝ) ≤ S.p h0 := by exact_mod_cast S.hP1 h0 h0.2
      have h3 : ((#(S.Sset i - S.Sset i) : ℕ) : ℝ) * S.p h0 ≤ S.Q := by exact_mod_cast h1
      have h4 : (0 : ℝ) ≤ #(S.Sset i - S.Sset i) := by positivity
      have hQ : (0 : ℝ) ≤ S.Q := by positivity
      nlinarith
    · have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have h1 := S.diff_ne i.2 j.2 hij'
      have h3 : ((#(S.Sset i - S.Sset j) : ℕ) : ℝ) * (2 : ℝ) ^ S.L ≤ S.Q := by exact_mod_cast h1
      have h4 : (1 / 2 : ℝ) ^ S.L ≤ ε := le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _) hL
      have h5 : (0 : ℝ) < 2 ^ S.L := by positivity
      have h6 : (2 : ℝ) ^ S.L * (1 / 2) ^ S.L = 1 := by rw [← mul_pow]; norm_num
      have h7 : (0 : ℝ) ≤ #(S.Sset i - S.Sset j) := by positivity
      have hQ : (0 : ℝ) ≤ S.Q := by positivity
      calc ((#(S.Sset i - S.Sset j) : ℕ) : ℝ) = (#(S.Sset i - S.Sset j) * 2 ^ S.L) * (1 / 2) ^ S.L := by
            rw [mul_assoc, h6, mul_one]
        _ ≤ S.Q * ε := mul_le_mul h3 h4 (by positivity) hQ
        _ = ε * S.Q := mul_comm _ _
  · -- (S4)
    intro i j hij u h hh1 hh2
    have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
    set q : ZMod S.Q := (u : ZMod S.Q) * h with hq
    have hq0 : ∀ h' : Fin S.D, S.blk h' = i.val * S.t + j.val → S.e q (some h') ≠ 0 := by
      intro h' _
      haveI : Fact (S.p h').Prime := ⟨S.hprime h'⟩
      rw [hq, map_mul, map_intCast, Pi.mul_apply]
      have hu : IsUnit (S.e (u : ZMod S.Q) (some h')) :=
        IsUnit.map (Pi.evalMonoidHom (fun o => ZMod (S.a o)) (some h')) (IsUnit.map S.e u.isUnit)
      intro h0
      have hz : ((h : ℤ) : ZMod (S.p h')) = 0 := (hu.mul_right_eq_zero).1 h0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
      have := Int.le_of_dvd (abs_pos.1 hh1 |> fun hne => by positivity) ((dvd_abs _ _).2 hz)
      have := S.hP1 h' h'.2
      have : (H0 : ℤ) < S.p h' := by exact_mod_cast (show H0 < S.p h' by omega)
      linarith
    have hsub : ((S.Sset i) ×ˢ (S.Sset j)).filter (fun p => p.1 - p.2 + (u : ZMod S.Q) * h ∈
        (S.Sset i) - (S.Sset j)) ⊆
        ({ω ∈ S.Om | ∃ ω' ∈ S.Om, S.elem i (S.fx ω) - S.elem j (S.fy ω) + q =
          S.elem i (S.fx ω') - S.elem j (S.fy ω')}).image
          (fun ω => (S.elem i (S.fx ω), S.elem j (S.fy ω))) := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      obtain ⟨x, hx, hx'⟩ := mem_image.1 (mem_product.1 hp1).1
      obtain ⟨y, hy, hy'⟩ := mem_image.1 (mem_product.1 hp1).2
      obtain ⟨a, ha, b, hb, hab⟩ := mem_sub.1 hp2
      obtain ⟨x', hx2, rfl⟩ := mem_image.1 ha
      obtain ⟨y', hy2, rfl⟩ := mem_image.1 hb
      refine mem_image.2 ⟨S.pair x y, Finset.mem_filter.2 ⟨S.pair_mem hx hy, S.pair x' y',
        S.pair_mem hx2 hy2, ?_⟩, ?_⟩
      · simp only [fx_pair, fy_pair]; rw [hx', hy', hab]
      · simp only [fx_pair, fy_pair]; rw [hx', hy']
    have h1 := (card_le_card hsub).trans card_image_le
    have h2 := S.shift_bound i.2 j.2 hij' q hq0
    have h3 : ((#({ω ∈ S.Om | ∃ ω' ∈ S.Om, S.elem i (S.fx ω) - S.elem j (S.fy ω) + q =
          S.elem i (S.fx ω') - S.elem j (S.fy ω')}) : ℕ) : ℝ) * 8 ^ S.L ≤ 7 ^ S.L * #S.Om := by
      exact_mod_cast (by convert h2)
    have h4 : (7 : ℝ) ^ S.L = (7 / 8) ^ S.L * 8 ^ S.L := by rw [← mul_pow]; norm_num
    have h5 : (0 : ℝ) < 8 ^ S.L := by positivity
    have h6 : ((#({ω ∈ S.Om | ∃ ω' ∈ S.Om, S.elem i (S.fx ω) - S.elem j (S.fy ω) + q =
          S.elem i (S.fx ω') - S.elem j (S.fy ω')}) : ℕ) : ℝ) ≤ (7 / 8) ^ S.L * #S.Om := by
      rw [h4] at h3
      have : (7 / 8 : ℝ) ^ S.L * 8 ^ S.L * #S.Om = (7 / 8) ^ S.L * #S.Om * 8 ^ S.L := by ring
      rw [this] at h3
      exact le_of_mul_le_mul_right h3 h5
    have h7 : (7 / 8 : ℝ) ^ S.L * #S.Om ≤ ε * #S.Om :=
      mul_le_mul_of_nonneg_right hL (by positivity)
    rw [hOm] at h6 h7
    calc _ ≤ _ := by exact_mod_cast h1
      _ ≤ _ := h6
      _ ≤ _ := h7

end Params

end Basis.Sparse
