import Basis.Arith.Prm
import Basis.ArithSpec

/-! Context, choices, and the greedy predicate for the auxiliary factors (GAP.md G2). -/

namespace Basis
namespace Arith
open Finset

structure Ctx where
  p : Prm
  S : CovSys
  hB : S.Bounds p.Δ p.Pm p.κ p.ρ0
  hΦ : ∀ x, p.Φ (S.cls x) ≤ 1 / (S.t x * S.P x)

/-- choice at a vertex: tuning primes `q1 q2`, Bertrand prime `l`, tuning number `u`. -/
structure Ch where
  q1 : ℕ
  q2 : ℕ
  l : ℕ
  u : ℕ

instance : Inhabited Ch := ⟨⟨0, 0, 0, 0⟩⟩

def trunc (n : ℕ) (g : ℕ → Ch) (y : ℕ) : Ch := if y ≤ n then g y else default

@[simp] lemma trunc_of_le {n y : ℕ} (g : ℕ → Ch) (h : y ≤ n) : trunc n g y = g y := if_pos h

def N (g : ℕ → Ch) (x : ℕ) : ℕ := (g x).l * (g x).u

namespace Ctx
variable (C : Ctx)

noncomputable def Y (x : ℕ) : ℝ := 1 / (C.S.t x * C.S.P x)
noncomputable def L (x : ℕ) : ℝ := C.Y x / C.p.lam (C.S.cls x)
def D (g : ℕ → Ch) (z y : ℕ) : ℕ := (C.S.P y / C.S.M z y) * N g y
def LeftMode (z y : ℕ) : Prop := ∀ j, C.S.res y j ≡ 0 [ZMOD (C.S.M z y)]
noncomputable def sg (z y : ℕ) : ℤ := by classical exact if C.LeftMode z y then -1 else 1
abbrev ι (z : ℕ) := {y // y ∈ C.S.nbr z}
noncomputable def Rel (ℓ : ℕ) (g : ℕ → Ch) (z : ℕ) (h : C.ι z → ℤ) : ZMod ℓ :=
  ∑ y, (h y : ZMod ℓ) * (C.sg z y : ZMod ℓ) * ((C.D g z y : ZMod ℓ))⁻¹
def RelNZ (ℓ : ℕ) (g : ℕ → Ch) (z : ℕ) (h : C.ι z → ℤ) : Prop := C.Rel ℓ g z h ≠ 0
noncomputable def supp (z : ℕ) (h : C.ι z → ℤ) : Finset (C.ι z) := univ.filter (fun y => h y ≠ 0)
noncomputable def Num (g : ℕ → Ch) (z : ℕ) (h : C.ι z → ℤ) : ℤ :=
  ∑ y ∈ C.supp z h, h y * C.sg z y * ∏ y' ∈ (C.supp z h).erase y, (C.D g z y' : ℤ)
noncomputable def Hs (z : ℕ) : Finset (C.ι z → ℤ) :=
  Fintype.piFinset fun _ => Icc (-(C.p.T (C.S.cls z) : ℤ)) (C.p.T (C.S.cls z))
def ball2 (x : ℕ) : Finset ℕ := C.S.nbr x ∪ (C.S.nbr x).biUnion C.S.nbr

/-- per-vertex conditions on the choice `c` at `x` -/
structure VOK (x : ℕ) (c : Ch) : Prop where
  tq : ∃ c1 c2, c1 < C.p.K (C.S.cls x) ∧ c2 < C.p.K (C.S.cls x) ∧ c1 ≠ c2 ∧
    c.q1 = C.p.tp (C.S.cls x) c1 ∧ c.q2 = C.p.tp (C.S.cls x) c2
  su : ∃ a b : ℕ, c.u = c.q1 ^ a * c.q2 ^ b
  lp : c.l.Prime
  lL : C.L x < c.l
  rlo : (1 - C.p.τ (C.S.cls x)) * C.Y x ≤ ((c.l * c.u : ℕ) : ℝ)
  rhi : ((c.l * c.u : ℕ) : ℝ) ≤ C.Y x

/-- the greedy conditions imposed at step `n` (on a function truncated at `n`) -/
structure Good (n : ℕ) (g : ℕ → Ch) : Prop where
  v : C.VOK n (g n)
  dq : ∀ w ∈ C.S.nbr n, w < n → (g n).q1 ≠ (g w).q1 ∧ (g n).q1 ≠ (g w).q2 ∧
    (g n).q2 ≠ (g w).q1 ∧ (g n).q2 ≠ (g w).q2
  dl : ∀ w ∈ C.ball2 n, w < n → (g n).l ≠ (g w).l
  ta : ∀ h ∈ C.Hs n, h ≠ 0 → (∀ y, h y ≠ 0 → y.1 < n) → C.RelNZ (g n).l g n h
  tb : ∀ z ∈ C.S.nbr n, z < n → ∀ h ∈ C.Hs z, (∃ y, y.1 = n ∧ h y ≠ 0) →
    (∀ y, h y ≠ 0 → y.1 ≤ n) → C.RelNZ (g z).l g z h

/-! ### basic facts -/

lemma Y_pos (x : ℕ) : 0 < C.Y x := by
  have := C.hB.t_pos x; have := C.hB.P_pos x
  unfold Y; positivity

lemma Phi_le (x : ℕ) : C.p.Φ (C.S.cls x) ≤ C.Y x := C.hΦ x

lemma lam_pos (j : ℕ) : 0 < C.p.lam j := lt_of_lt_of_le one_pos (C.p.lam_ge_one j)

lemma Y_ge (x : ℕ) : C.p.lam (C.S.cls x) * C.p.SZ (C.S.cls x) + C.p.lam (C.S.cls x) * C.p.Lam (C.S.cls x)
    + C.p.lam (C.S.cls x) ^ (C.p.Δ (C.S.cls x) + 1) * C.p.Δ (C.S.cls x) * C.p.T (C.S.cls x) *
      C.p.cc (C.S.cls x) ^ C.p.Δ (C.S.cls x) + C.p.lam (C.S.cls x) + 1 ≤ C.Y x := C.Phi_le x

lemma L_gt_SZ (x : ℕ) : C.p.SZ (C.S.cls x) < C.L x := by
  have h := C.Y_ge x
  have h1 := C.lam_pos (C.S.cls x)
  have h2 := C.p.Lam_nonneg (C.S.cls x)
  have h3 : 0 ≤ C.p.lam (C.S.cls x) ^ (C.p.Δ (C.S.cls x) + 1) * C.p.Δ (C.S.cls x) *
      C.p.T (C.S.cls x) * C.p.cc (C.S.cls x) ^ C.p.Δ (C.S.cls x) := by
    have := C.p.cc_ge_one (C.S.cls x); positivity
  unfold L; rw [lt_div_iff₀ h1]; nlinarith

lemma L_ge_one (x : ℕ) : 1 ≤ C.L x := by
  have := C.L_gt_SZ x; unfold Prm.SZ at this
  have := C.p.Pb_nonneg (C.S.cls x); linarith [Nat.cast_nonneg (α := ℝ) (C.p.QB (C.S.cls x)),
    Nat.cast_nonneg (α := ℝ) (C.p.Tm (C.S.cls x))]

lemma L_ge_Lam (x : ℕ) : C.p.Lam (C.S.cls x) ≤ C.L x := by
  have h := C.Y_ge x
  have h1 := C.lam_pos (C.S.cls x)
  have h2 := C.p.SZ_pos (C.S.cls x)
  have h3 : 0 ≤ C.p.lam (C.S.cls x) ^ (C.p.Δ (C.S.cls x) + 1) * C.p.Δ (C.S.cls x) *
      C.p.T (C.S.cls x) * C.p.cc (C.S.cls x) ^ C.p.Δ (C.S.cls x) := by
    have := C.p.cc_ge_one (C.S.cls x); positivity
  unfold L; rw [le_div_iff₀ h1]; nlinarith

lemma Y_gt_num (x : ℕ) : C.p.lam (C.S.cls x) ^ (C.p.Δ (C.S.cls x) + 1) * C.p.Δ (C.S.cls x) *
    C.p.T (C.S.cls x) * C.p.cc (C.S.cls x) ^ C.p.Δ (C.S.cls x) < C.Y x := by
  have h := C.Y_ge x
  have h1 := C.lam_pos (C.S.cls x)
  have h2 := C.p.SZ_pos (C.S.cls x)
  have h4 := C.p.Lam_nonneg (C.S.cls x)
  nlinarith

/-! class relations -/

lemma cls_nbr {x y : ℕ} (h : y ∈ C.S.nbr x) : C.S.cls y ≤ C.S.cls x + 1 ∧ C.S.cls x ≤ C.S.cls y + 1 :=
  C.hB.cls_nbr x y h

lemma mem_ball2_symm {x y : ℕ} (h : y ∈ C.ball2 x) : x ∈ C.ball2 y := by
  unfold ball2 at *
  rcases mem_union.1 h with h | h
  · exact mem_union_left _ (C.hB.symm _ _ h)
  · obtain ⟨z, hz, hyz⟩ := mem_biUnion.1 h
    exact mem_union_right _ (mem_biUnion.2 ⟨z, C.hB.symm _ _ hyz, C.hB.symm _ _ hz⟩)

lemma cls_ball2 {x y : ℕ} (h : y ∈ C.ball2 x) : C.S.cls y ≤ C.S.cls x + 2 := by
  unfold ball2 at h
  rcases mem_union.1 h with h | h
  · have := (C.cls_nbr h).1; omega
  · obtain ⟨z, hz, hyz⟩ := mem_biUnion.1 h
    have := (C.cls_nbr hz).1; have := (C.cls_nbr hyz).1; omega

lemma nbr_ball2 {x y : ℕ} (h : y ∈ C.S.nbr x) : y ∈ C.ball2 x := mem_union_left _ h

lemma nbr2_ball2 {x y z : ℕ} (h : y ∈ C.S.nbr x) (h' : z ∈ C.S.nbr y) : z ∈ C.ball2 x :=
  mem_union_right _ (mem_biUnion.2 ⟨y, h, h'⟩)

/-! sizes -/

lemma VOK.l_gt_SZ {x : ℕ} {c : Ch} (h : C.VOK x c) : C.p.SZ (C.S.cls x) < c.l :=
  lt_trans (C.L_gt_SZ x) h.lL

lemma VOK.l_gt_Pm {x : ℕ} {c : Ch} (h : C.VOK x c) {i : ℕ} (hi : i ≤ C.S.cls x + 2) :
    C.p.Pm i < c.l := by
  have := h.l_gt_SZ; unfold Prm.SZ at this
  have := le_sR C.p.Pm hi
  have : (0:ℝ) ≤ C.p.QB (C.S.cls x) := Nat.cast_nonneg _
  have : (0:ℝ) ≤ C.p.Tm (C.S.cls x) := Nat.cast_nonneg _
  unfold Prm.Pb at *; linarith

lemma VOK.l_gt_Qm {x : ℕ} {c : Ch} (h : C.VOK x c) {i : ℕ} (hi : i ≤ C.S.cls x + 2) :
    C.p.Qm i < c.l := by
  have h1 := h.l_gt_SZ; unfold Prm.SZ at h1
  have h2 : C.p.Qm i ≤ C.p.QB (C.S.cls x) := le_sN C.p.Qm hi
  have h3 : ((C.p.Qm i : ℕ) : ℝ) ≤ C.p.QB (C.S.cls x) := by exact_mod_cast h2
  have := C.p.Pb_nonneg (C.S.cls x)
  have : (0:ℝ) ≤ C.p.Tm (C.S.cls x) := Nat.cast_nonneg _
  exact_mod_cast (show ((C.p.Qm i : ℕ) : ℝ) < c.l by linarith)

lemma VOK.l_gt_T {x : ℕ} {c : Ch} (h : C.VOK x c) {i : ℕ} (hi : i ≤ C.S.cls x + 2) :
    C.p.T i < c.l := by
  have h1 := h.l_gt_SZ; unfold Prm.SZ at h1
  have h2 : C.p.T i ≤ C.p.Tm (C.S.cls x) := le_sN C.p.T hi
  have h3 : ((C.p.T i : ℕ) : ℝ) ≤ C.p.Tm (C.S.cls x) := by exact_mod_cast h2
  have := C.p.Pb_nonneg (C.S.cls x)
  have : (0:ℝ) ≤ C.p.QB (C.S.cls x) := Nat.cast_nonneg _
  exact_mod_cast (show ((C.p.T i : ℕ) : ℝ) < c.l by linarith)

lemma VOK.q_prop {x : ℕ} {c : Ch} (h : C.VOK x c) {q : ℕ} (hq : q = c.q1 ∨ q = c.q2) :
    q.Prime ∧ C.p.Pb (C.S.cls x) < q ∧ q ≤ C.p.Qm (C.S.cls x) := by
  obtain ⟨c1, c2, h1, h2, -, e1, e2⟩ := h.tq
  rcases hq with rfl | rfl
  · rw [e1]; exact ⟨C.p.tp_prime _ _, C.p.tp_gt _ _, C.p.tp_le _ _ h1⟩
  · rw [e2]; exact ⟨C.p.tp_prime _ _, C.p.tp_gt _ _, C.p.tp_le _ _ h2⟩

lemma P_le_Pb {x y : ℕ} (h : C.S.cls y ≤ C.S.cls x + 2) : (C.S.P y : ℝ) ≤ C.p.Pb (C.S.cls x) :=
  (C.hB.P_le y).trans (le_sR C.p.Pm h)

/-- prime divisors of `(P x / m) * N g x` -/
lemma pdvd {g : ℕ → Ch} {x m p : ℕ} (hv : C.VOK x (g x)) (hp : p.Prime) (hm : m ∣ C.S.P x)
    (hd : p ∣ (C.S.P x / m) * N g x) :
    p ∣ C.S.P x ∨ p = (g x).l ∨ p = (g x).q1 ∨ p = (g x).q2 := by
  unfold N at hd
  obtain ⟨a, b, hu⟩ := hv.su
  have hq1 := (VOK.q_prop C hv (Or.inl rfl)).1
  have hq2 := (VOK.q_prop C hv (Or.inr rfl)).1
  rw [hu] at hd
  rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
  · exact Or.inl (h.trans (Nat.div_dvd_of_dvd hm))
  · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp hv.lp).1 h))
    · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
      · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq1).1 (hp.dvd_of_dvd_pow h))))
      · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp hq2).1 (hp.dvd_of_dvd_pow h))))

end Ctx
end Arith
end Basis
