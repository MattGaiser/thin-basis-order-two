import Basis.Arith.Step1

namespace Basis
namespace Arith
open Finset

namespace Ctx
variable (C : Ctx)

/-- Bertrand candidates for `l` at vertex `n` -/
noncomputable def cands (n : ℕ) : Finset ℕ :=
  (range (C.p.Bl (C.S.cls n) + 1)).image (bf ⌊C.L n⌋₊)

lemma n0_ne (n : ℕ) : ⌊C.L n⌋₊ ≠ 0 := (Nat.floor_pos.2 (C.L_ge_one n)).ne'

lemma card_cands (n : ℕ) : (C.cands n).card = C.p.Bl (C.S.cls n) + 1 := by
  unfold cands; rw [card_image_of_injective _ (bf_strictMono (C.n0_ne n)).injective, card_range]

lemma mem_cands {n p : ℕ} (hp : p ∈ C.cands n) :
    p.Prime ∧ C.L n < p ∧ (p : ℝ) ≤ 2 ^ (C.p.Bl (C.S.cls n) + 1) * C.L n := by
  unfold cands at hp
  obtain ⟨k, hk, rfl⟩ := mem_image.1 hp
  rw [mem_range] at hk
  obtain ⟨h1, h2, h3⟩ := bf_spec (C.n0_ne n) k
  have hL0 : 0 ≤ C.L n := le_trans zero_le_one (C.L_ge_one n)
  refine ⟨h1, ?_, ?_⟩
  · have a1 := Nat.lt_floor_add_one (C.L n)
    have a2 : ⌊C.L n⌋₊ + 1 ≤ bf ⌊C.L n⌋₊ k := by
      have : ⌊C.L n⌋₊ ≤ 2 ^ k * ⌊C.L n⌋₊ := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    have a3 : ((⌊C.L n⌋₊ + 1 : ℕ) : ℝ) ≤ bf ⌊C.L n⌋₊ k := by exact_mod_cast a2
    push_cast at a3; linarith
  · have a1 : bf ⌊C.L n⌋₊ k ≤ 2 ^ (C.p.Bl (C.S.cls n) + 1) * ⌊C.L n⌋₊ :=
      h3.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have a2 : ((bf ⌊C.L n⌋₊ k : ℕ) : ℝ) ≤ ((2 ^ (C.p.Bl (C.S.cls n) + 1) * ⌊C.L n⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast a1
    push_cast at a2
    exact a2.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hL0) (by positivity))

variable {C}

lemma exists_ne_zero {z : ℕ} {h : C.ι z → ℤ} (h0 : h ≠ 0) : ∃ y, h y ≠ 0 := by
  by_contra hc; push Not at hc; exact h0 (funext hc)

lemma mem_supp {z : ℕ} {h : C.ι z → ℤ} {y : C.ι z} : y ∈ C.supp z h ↔ h y ≠ 0 := by
  simp [supp]

lemma num_ne {n : ℕ} {g : ℕ → Ch} (hg : C.HG n g) {h : C.ι n → ℤ} (hh : h ∈ C.Hs n) (h0 : h ≠ 0)
    (hlt : ∀ y, h y ≠ 0 → y.1 < n) : C.Num g n h ≠ 0 := by
  classical
  obtain ⟨y0, hy0⟩ := exists_ne_zero h0
  have hy0s : y0 ∈ C.supp n h := mem_supp.2 hy0
  have hv0 := hg.vok (hlt y0 hy0)
  have hpr : Prime ((g y0.1).l : ℤ) := Nat.prime_iff_prime_int.1 hv0.lp
  intro hN
  have hdvd : ((g y0.1).l : ℤ) ∣ C.Num g n h := hN ▸ dvd_zero _
  unfold Num at hdvd
  rw [← add_sum_erase _ _ hy0s] at hdvd
  have hrest : ((g y0.1).l : ℤ) ∣ ∑ y ∈ (C.supp n h).erase y0,
      h y * C.sg n y * ∏ y' ∈ (C.supp n h).erase y, (C.D g n y' : ℤ) := by
    apply dvd_sum; intro y hy
    have hy0' : y0 ∈ (C.supp n h).erase y := mem_erase.2 ⟨(ne_of_mem_erase hy).symm, hy0s⟩
    apply Dvd.dvd.mul_left
    apply dvd_trans _ (dvd_prod_of_mem _ hy0')
    have : (g y0.1).l ∣ C.D g n y0 := by
      unfold D N; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    exact_mod_cast this
  have hterm := (dvd_add_left hrest).1 hdvd
  have hcls := (C.cls_nbr y0.2).2
  rcases hpr.dvd_mul.1 hterm with h1 | h1
  · rcases hpr.dvd_mul.1 h1 with h2 | h2
    · apply hy0; apply Int.eq_zero_of_abs_lt_dvd h2
      have := (C.mem_Hs.1 hh) y0
      have := VOK.l_gt_T C hv0 (i := C.S.cls n) (by omega)
      omega
    · apply hpr.not_isUnit
      unfold sg at h2; split_ifs at h2
      · exact isUnit_of_dvd_unit h2 (by simp)
      · exact isUnit_of_dvd_unit h2 (by simp)
  · obtain ⟨y', hy', hd⟩ := (Prime.dvd_finsetProd_iff hpr _).1 h1
    have hd' : (g y0.1).l ∣ C.D g n y' := by exact_mod_cast hd
    have hy'0 : y' ≠ y0 := ne_of_mem_erase hy'
    have hy'n : h y' ≠ 0 := mem_supp.1 (mem_of_mem_erase hy')
    refine hg.ndvd n (hlt y0 hy0) (hlt y' hy'n) ?_ ?_ hd'
    · exact C.nbr2_ball2 (C.hB.symm _ _ y'.2) y0.2
    · exact fun e => hy'0 (Subtype.ext e.symm)

lemma D_le {n : ℕ} {g : ℕ → Ch} (hg : C.HG n g) {y : ℕ} (hy : y ∈ C.S.nbr n) (hyn : y < n) :
    (C.D g n y : ℝ) ≤ C.p.cc (C.S.cls n) * C.Y n := by
  have hv := hg.vok hyn
  have hN : ((N g y : ℕ) : ℝ) ≤ C.Y y := hv.rhi
  have hPM : ((C.S.P y / C.S.M n y : ℕ) : ℝ) ≤ C.S.P y := by exact_mod_cast Nat.div_le_self _ _
  have hcomp : C.Y y ≤ C.p.κ (C.S.cls n) * C.Y n := C.hB.comp n y hy
  have hPb : (C.S.P y : ℝ) ≤ C.p.Pb (C.S.cls n) := C.P_le_Pb (by have := (C.cls_nbr hy).1; omega)
  have hY := C.Y_pos n
  have hP0 : (0:ℝ) ≤ C.S.P y := Nat.cast_nonneg _
  have hN0 : (0:ℝ) ≤ (N g y : ℕ) := Nat.cast_nonneg _
  have hk : C.p.κ (C.S.cls n) ≤ |C.p.κ (C.S.cls n)| + 1 := by linarith [le_abs_self (C.p.κ (C.S.cls n))]
  unfold D; push_cast
  calc ((C.S.P y / C.S.M n y : ℕ) : ℝ) * (N g y : ℕ) ≤ C.S.P y * C.Y y :=
        mul_le_mul hPM hN (by positivity) hP0
    _ ≤ C.S.P y * (C.p.κ (C.S.cls n) * C.Y n) := mul_le_mul_of_nonneg_left hcomp hP0
    _ ≤ C.p.Pb (C.S.cls n) * ((|C.p.κ (C.S.cls n)| + 1) * C.Y n) := by
        apply mul_le_mul hPb (mul_le_mul_of_nonneg_right hk hY.le) _ (C.p.Pb_nonneg _)
        have := C.Y_pos y; nlinarith
    _ ≤ C.p.cc (C.S.cls n) * C.Y n := by unfold Prm.cc; nlinarith

lemma num_abs_le {n : ℕ} {g : ℕ → Ch} (hg : C.HG n g) {h : C.ι n → ℤ} (hh : h ∈ C.Hs n)
    (hlt : ∀ y, h y ≠ 0 → y.1 < n) :
    |(C.Num g n h : ℝ)| ≤ C.p.Δ (C.S.cls n) * C.p.T (C.S.cls n) *
      (C.p.cc (C.S.cls n) * C.Y n) ^ C.p.Δ (C.S.cls n) := by
  classical
  set B := C.p.cc (C.S.cls n) * C.Y n with hBdef
  have hB1 : 1 ≤ B := by
    have := C.p.cc_ge_one (C.S.cls n)
    have : 1 ≤ C.Y n := by
      have := C.Y_ge n; have := C.lam_pos (C.S.cls n); have := C.p.SZ_pos (C.S.cls n)
      have := C.p.Lam_nonneg (C.S.cls n)
      have : 0 ≤ C.p.lam (C.S.cls n) ^ (C.p.Δ (C.S.cls n) + 1) * C.p.Δ (C.S.cls n) *
        C.p.T (C.S.cls n) * C.p.cc (C.S.cls n) ^ C.p.Δ (C.S.cls n) := by positivity
      nlinarith
    nlinarith
  have hcard : (C.supp n h).card ≤ C.p.Δ (C.S.cls n) := by
    refine (card_le_univ _).trans ?_
    rw [Fintype.card_coe]; exact C.hB.deg n
  unfold Num; push_cast
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ y ∈ C.supp n h, |(h y : ℝ) * (C.sg n y : ℝ) *
      ∏ y' ∈ (C.supp n h).erase y, ((C.D g n y' : ℕ) : ℝ)| ≤
      C.p.T (C.S.cls n) * B ^ C.p.Δ (C.S.cls n) := by
    intro y hy
    rw [abs_mul, abs_mul]
    have h1 : |(h y : ℝ)| ≤ C.p.T (C.S.cls n) := by
      have := (C.mem_Hs.1 hh) y; exact_mod_cast this
    have h2 : |(C.sg n y : ℝ)| = 1 := by unfold sg; split_ifs <;> simp
    have h3 : |∏ y' ∈ (C.supp n h).erase y, ((C.D g n y' : ℕ) : ℝ)| ≤ B ^ C.p.Δ (C.S.cls n) := by
      rw [abs_of_nonneg (prod_nonneg fun _ _ => Nat.cast_nonneg _)]
      refine (prod_le_prod (fun _ _ => Nat.cast_nonneg _) (g := fun _ => B) fun y' hy' => ?_).trans ?_
      · exact D_le hg y'.2 (hlt y' (mem_supp.1 (mem_of_mem_erase hy')))
      · rw [prod_const]; exact pow_le_pow_right₀ hB1 ((card_erase_le).trans hcard)
    rw [h2, mul_one]
    exact mul_le_mul h1 h3 (abs_nonneg _) (Nat.cast_nonneg _)
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

lemma num_count {n : ℕ} {g : ℕ → Ch} (hg : C.HG n g) {h : C.ι n → ℤ} (hh : h ∈ C.Hs n)
    (h0 : h ≠ 0) (hlt : ∀ y, h y ≠ 0 → y.1 < n) :
    ((C.cands n).filter (fun p : ℕ => (p : ℤ) ∣ C.Num g n h)).card ≤ C.p.Δ (C.S.cls n) := by
  classical
  by_contra hc; push Not at hc
  set s := (C.cands n).filter (fun p : ℕ => (p : ℤ) ∣ C.Num g n h) with hs
  have hprod : ∏ p ∈ s, p ∣ (C.Num g n h).natAbs :=
    Finset.prod_primes_dvd _ (fun a ha => (C.mem_cands (mem_filter.1 ha).1).1.prime)
      (fun a ha => Int.natCast_dvd.1 (mem_filter.1 ha).2)
  have hle := Nat.le_of_dvd (Int.natAbs_pos.2 (num_ne hg hh h0 hlt)) hprod
  have hle' : ((∏ p ∈ s, p : ℕ) : ℝ) ≤ |(C.Num g n h : ℝ)| := by
    have : ((∏ p ∈ s, p : ℕ) : ℝ) ≤ ((C.Num g n h).natAbs : ℝ) := by exact_mod_cast hle
    rwa [Nat.cast_natAbs, Int.cast_abs] at this
  have hL1 := C.L_ge_one n
  have hpow : C.L n ^ s.card ≤ ∏ p ∈ s, (p : ℝ) := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => by linarith) fun p hp => (C.mem_cands (mem_filter.1 hp).1).2.1.le
  push_cast at hle'
  have h1 : C.L n ^ (C.p.Δ (C.S.cls n) + 1) ≤ C.p.Δ (C.S.cls n) * C.p.T (C.S.cls n) *
      (C.p.cc (C.S.cls n) * C.Y n) ^ C.p.Δ (C.S.cls n) :=
    ((pow_le_pow_right₀ hL1 hc).trans hpow).trans (hle'.trans (num_abs_le hg hh hlt))
  have hlam := C.lam_pos (C.S.cls n)
  have hY := C.Y_pos n
  have e1 : C.L n ^ (C.p.Δ (C.S.cls n) + 1) * C.p.lam (C.S.cls n) ^ (C.p.Δ (C.S.cls n) + 1) =
      C.Y n ^ (C.p.Δ (C.S.cls n) + 1) := by
    rw [← mul_pow]; unfold L; rw [div_mul_cancel₀ _ hlam.ne']
  have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hlam.le (C.p.Δ (C.S.cls n) + 1))
  rw [e1, mul_pow] at h2
  have h3 := mul_lt_mul_of_pos_right (C.Y_gt_num n) (pow_pos hY (C.p.Δ (C.S.cls n)))
  rw [← pow_succ'] at h3
  nlinarith

end Ctx
end Arith
end Basis
