import Basis.Arith.Step3

namespace Basis
namespace Arith
open Finset

namespace Ctx
variable (C : Ctx)

lemma stepE (n : ℕ) (g : ℕ → Ch) :
    ∃ c : Ch, C.HG n g → C.Good n (trunc n (Function.update g n c)) := by
  by_cases h : C.HG n g
  · obtain ⟨c, hc⟩ := step n g h; exact ⟨c, fun _ => hc⟩
  · exact ⟨default, fun h' => absurd h' h⟩

/-- the greedy choice function -/
noncomputable def build : ℕ → Ch
  | n => Classical.choose (C.stepE n (fun w => if h : w < n then build w else default))
decreasing_by all_goals assumption

lemma build_eq (n : ℕ) : C.build n =
    Classical.choose (C.stepE n (fun w => if h : w < n then C.build w else default)) := by
  rw [build.eq_1]

lemma good_all : ∀ n, C.Good n (trunc n C.build) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    set pre : ℕ → Ch := fun w => if h : w < n then C.build w else default with hpre
    have hHG : C.HG n pre := by
      intro w hw
      have : trunc w pre = trunc w C.build := by
        funext y; unfold trunc; split_ifs with hy
        · simp only [hpre]; rw [dif_pos (lt_of_le_of_lt hy hw)]
        · rfl
      rw [this]; exact ih w hw
    have hs := Classical.choose_spec (C.stepE n pre) hHG
    rw [← C.build_eq n] at hs
    have : trunc n (Function.update pre n (C.build n)) = trunc n C.build := by
      funext y; unfold trunc; split_ifs with hy
      · rcases eq_or_lt_of_le hy with rfl | hlt
        · rw [Function.update_self]
        · rw [Function.update_of_ne hlt.ne]; simp only [hpre]; rw [dif_pos hlt]
      · rfl
    rwa [this] at hs

lemma HG_all (n : ℕ) : C.HG n C.build := fun w _ => C.good_all w

/-! ### global consequences -/

lemma vok_all (x : ℕ) : C.VOK x (C.build x) := (C.HG_all (x + 1)).vok (Nat.lt_succ_self x)

lemma dl_all {w w' : ℕ} (hb : w ∈ C.ball2 w') (hne : w ≠ w') : (C.build w).l ≠ (C.build w').l :=
  (C.HG_all (max w w' + 1)).dl (by omega) (by omega) hb hne

lemma dq_all {w w' : ℕ} (hb : w ∈ C.S.nbr w') {q : ℕ} (hq : q = (C.build w).q1 ∨ q = (C.build w).q2)
    (hq' : q = (C.build w').q1 ∨ q = (C.build w').q2) : False :=
  (C.HG_all (max w w' + 1)).dq (by omega) (by omega) hb hq hq'

lemma ndvd_all {w y : ℕ} (z : ℕ) (hb : w ∈ C.ball2 y) (hne : w ≠ y) :
    ¬ (C.build w).l ∣ C.D C.build z y :=
  (C.HG_all (max w y + 1)).ndvd z (by omega) (by omega) hb hne

lemma rel_all (z : ℕ) (h : C.ι z → ℤ) (hh : h ∈ C.Hs z) (h0 : h ≠ 0) :
    C.RelNZ (C.build z).l C.build z h := by
  classical
  obtain ⟨y0, hy0⟩ := exists_ne_zero h0
  obtain ⟨ys, hys, hmax⟩ := exists_max_image (C.supp z h) (fun y => y.1) ⟨y0, mem_supp.2 hy0⟩
  by_cases hv : ys.1 < z
  · have hlt : ∀ y, h y ≠ 0 → y.1 < z := fun y hy => lt_of_le_of_lt (hmax y (mem_supp.2 hy)) hv
    have := (C.good_all z).ta h hh h0 hlt
    rw [trunc_of_le _ le_rfl] at this
    unfold RelNZ at this ⊢
    rwa [C.Rel_congr (g' := C.build) fun y hy => trunc_of_le _ (hlt y hy).le] at this
  · have hne : ys.1 ≠ z := fun e => C.hB.irrefl z (by have := ys.2; rw [e] at this; exact this)
    have hzv : z < ys.1 := by omega
    have hle : ∀ y, h y ≠ 0 → y.1 ≤ ys.1 := fun y hy => hmax y (mem_supp.2 hy)
    have := (C.good_all ys.1).tb z (C.hB.symm _ _ ys.2) hzv h hh ⟨ys, rfl, mem_supp.1 hys⟩ hle
    rw [trunc_of_le _ hzv.le] at this
    unfold RelNZ at this ⊢
    rwa [C.Rel_congr (g' := C.build) fun y hy => trunc_of_le _ (hle y hy)] at this

lemma pdvdN {g : ℕ → Ch} {x p : ℕ} (hv : C.VOK x (g x)) (hp : p.Prime) (hd : p ∣ N g x) :
    p = (g x).l ∨ p = (g x).q1 ∨ p = (g x).q2 := by
  unfold N at hd
  obtain ⟨a, b, hu⟩ := hv.su
  rw [hu] at hd
  have hq1 := (VOK.q_prop C hv (Or.inl rfl)).1
  have hq2 := (VOK.q_prop C hv (Or.inr rfl)).1
  rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hv.lp).1 h)
  · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq1).1 (hp.dvd_of_dvd_pow h)))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp hq2).1 (hp.dvd_of_dvd_pow h)))

/-- `l`'s and tuning primes of `x` exceed `P y` for `y` within distance 2 -/
lemma big_of_N {x y p : ℕ} (hc : C.S.cls y ≤ C.S.cls x + 2)
    (hp : p = (C.build x).l ∨ p = (C.build x).q1 ∨ p = (C.build x).q2) : C.S.P y < p := by
  have hv := C.vok_all x
  have hP := C.P_le_Pb hc
  have hPy : (C.S.P y : ℝ) ≤ C.p.Pm (C.S.cls y) := C.hB.P_le y
  rcases hp with rfl | hq
  · have := VOK.l_gt_Pm C hv hc
    exact_mod_cast (show (C.S.P y : ℝ) < (C.build x).l by linarith)
  · have := (VOK.q_prop C hv hq).2.1
    exact_mod_cast (show (C.S.P y : ℝ) < p by linarith)

lemma no_common {x y p : ℕ} (hy : y ∈ C.S.nbr x) (hp : p.Prime)
    (h1 : p ∣ (C.S.P x / C.S.M x y) * N C.build x) (h2 : p ∣ (C.S.P y / C.S.M x y) * N C.build y) :
    False := by
  have hM := C.M_pos x y
  have hcop : Nat.Coprime (C.S.P x / C.S.M x y) (C.S.P y / C.S.M x y) :=
    Nat.coprime_div_gcd_div_gcd hM
  have hxy := C.cls_nbr hy
  have hPx : ∀ {q}, q ∣ C.S.P x / C.S.M x y → q ≤ C.S.P x := fun h =>
    Nat.le_of_dvd (C.hB.P_pos x) (h.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)))
  have hPy : ∀ {q}, q ∣ C.S.P y / C.S.M x y → q ≤ C.S.P y := fun h =>
    Nat.le_of_dvd (C.hB.P_pos y) (h.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)))
  rcases (Nat.Prime.dvd_mul hp).1 h1 with a | a <;> rcases (Nat.Prime.dvd_mul hp).1 h2 with b | b
  · exact hp.ne_one (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd a b))
  · have := C.big_of_N (x := y) (y := x) (by omega) (C.pdvdN (C.vok_all y) hp b)
    have := hPx a; omega
  · have := C.big_of_N (x := x) (y := y) (by omega) (C.pdvdN (C.vok_all x) hp a)
    have := hPy b; omega
  · have hvx := C.vok_all x
    have hvy := C.vok_all y
    have hb : x ∈ C.ball2 y := C.nbr_ball2 (C.hB.symm _ _ hy)
    have hne : x ≠ y := fun e => C.hB.irrefl x (by rw [← e] at hy; exact hy)
    rcases C.pdvdN hvx hp a with ha | ha <;> rcases C.pdvdN hvy hp b with hb' | hb'
    · exact C.dl_all hb hne (ha.symm.trans hb')
    · have := VOK.l_gt_Qm C hvx (i := C.S.cls y) (by omega)
      have := (VOK.q_prop C hvy (q := p) hb').2.2; omega
    · have := VOK.l_gt_Qm C hvy (i := C.S.cls x) (by omega)
      have := (VOK.q_prop C hvx (q := p) ha).2.2; omega
    · exact C.dq_all (C.hB.symm _ _ hy) ha hb'

end Ctx
end Arith
end Basis
