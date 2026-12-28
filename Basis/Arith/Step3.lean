import Basis.Arith.Step2

namespace Basis
namespace Arith
open Finset

namespace Ctx
variable {C : Ctx}

lemma card_ball2 (n : ℕ) : (C.ball2 n).card ≤ C.p.ball (C.S.cls n) := by
  classical
  unfold ball2 Prm.ball
  refine (card_union_le _ _).trans ?_
  have h1 : (C.S.nbr n).card ≤ C.p.Δ (C.S.cls n) := C.hB.deg n
  have h2 : ((C.S.nbr n).biUnion C.S.nbr).card ≤ (C.S.nbr n).card * C.p.Dm (C.S.cls n) :=
    card_biUnion_le_card_mul _ _ _ fun y hy =>
      (C.hB.deg y).trans (le_sN C.p.Δ (by have := (C.cls_nbr hy).1; omega))
  have h3 := Nat.mul_le_mul_right (C.p.Dm (C.S.cls n)) h1
  omega

lemma card_Hs_le {n z : ℕ} (hz : z ∈ C.S.nbr n) :
    (C.Hs z).card ≤ (2 * C.p.Tm (C.S.cls n) + 1) ^ C.p.Dm (C.S.cls n) := by
  refine (C.card_Hs z).trans ?_
  have hc := (C.cls_nbr hz).1
  have h1 : C.p.T (C.S.cls z) ≤ C.p.Tm (C.S.cls n) := le_sN C.p.T (by omega)
  have h2 : C.p.Δ (C.S.cls z) ≤ C.p.Dm (C.S.cls n) := le_sN C.p.Δ (by omega)
  calc (2 * C.p.T (C.S.cls z) + 1) ^ C.p.Δ (C.S.cls z)
      ≤ (2 * C.p.Tm (C.S.cls n) + 1) ^ C.p.Δ (C.S.cls z) := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := Nat.pow_le_pow_right (by omega) h2

theorem step (n : ℕ) (g : ℕ → Ch) (hg : C.HG n g) :
    ∃ c : Ch, C.Good n (trunc n (Function.update g n c)) := by
  classical
  -- 1. tuning pair
  obtain ⟨c1, c2, hc1, hc2, hc12, hq⟩ := choose_q (C := C) (n := n) g
  -- 2. the Bertrand prime
  set E1 : Finset ℕ := ((C.ball2 n).filter (· < n)).image (fun w => (g w).l) with hE1
  set Ta := (C.Hs n).filter (fun h => h ≠ 0 ∧ ∀ y, h y ≠ 0 → y.1 < n) with hTa
  set E2 : Finset ℕ := Ta.biUnion
    (fun h => (C.cands n).filter (fun p : ℕ => (p : ℤ) ∣ C.Num g n h)) with hE2
  have hE1c : E1.card ≤ C.p.ball (C.S.cls n) :=
    card_image_le.trans ((card_filter_le _ _).trans (card_ball2 n))
  have hE2c : E2.card ≤ (2 * C.p.T (C.S.cls n) + 1) ^ C.p.Δ (C.S.cls n) * C.p.Δ (C.S.cls n) := by
    refine (card_biUnion_le_card_mul _ _ (C.p.Δ (C.S.cls n)) fun h hh => ?_).trans ?_
    · obtain ⟨hh1, hh2, hh3⟩ := mem_filter.1 hh
      exact num_count hg hh1 hh2 hh3
    · exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (C.card_Hs n))
  have hlt : (E1 ∪ E2).card < (C.cands n).card := by
    rw [card_cands]
    have := card_union_le E1 E2
    unfold Prm.Bl; omega
  obtain ⟨l, hl, hlE⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hlp, hlL, hlU⟩ := C.mem_cands hl
  have hlE1 : ∀ w ∈ C.ball2 n, w < n → l ≠ (g w).l := by
    intro w hw hwn e; apply hlE; apply mem_union_left
    rw [hE1, mem_image]; exact ⟨w, mem_filter.2 ⟨hw, hwn⟩, e.symm⟩
  -- 3. the tuning number
  have hY := C.Y_pos n
  have hlam := C.lam_pos (C.S.cls n)
  have hL0 : 0 < C.L n := lt_of_lt_of_le one_pos (C.L_ge_one n)
  have hl0 : (0:ℝ) < l := lt_trans hL0 hlL
  set Z := C.Y n / l with hZdef
  have hZ : C.p.Z0 (C.S.cls n) c1 c2 ≤ Z := by
    refine (C.p.Z0_le_Zt hc1 hc2).trans ?_
    rw [hZdef, le_div_iff₀ hl0]
    have e : C.p.lam (C.S.cls n) * C.L n = C.Y n := by
      unfold L; field_simp
    have e2 : C.p.lam (C.S.cls n) = 2 ^ (C.p.Bl (C.S.cls n) + 1) * (C.p.Zt (C.S.cls n) + 1) := rfl
    have hZt := C.p.Zt_nonneg (C.S.cls n)
    have : C.p.Zt (C.S.cls n) * l ≤ (C.p.Zt (C.S.cls n) + 1) * l := by nlinarith
    refine this.trans ?_
    calc (C.p.Zt (C.S.cls n) + 1) * l
        ≤ (C.p.Zt (C.S.cls n) + 1) * (2 ^ (C.p.Bl (C.S.cls n) + 1) * C.L n) :=
          mul_le_mul_of_nonneg_left hlU (by linarith)
      _ = C.Y n := by rw [← e, e2]; ring
  obtain ⟨w, hwm, hw⟩ := C.p.Z0_spec _ c1 c2 hc12 Z hZ
  have hwlt : ∀ i z, z ∈ C.S.nbr n → z < n → (w i : ℝ) < (g z).l := by
    intro i z hz hzn
    have h1 : (w i : ℝ) ≤ Z := (hw i).2.2
    have h2 : Z < C.p.lam (C.S.cls n) := by
      rw [hZdef, div_lt_iff₀ hl0]
      have : C.Y n = C.p.lam (C.S.cls n) * C.L n := by unfold L; field_simp
      rw [this]; exact mul_lt_mul_of_pos_left hlL hlam
    have hz' := C.hB.symm _ _ hz
    have h3 : C.p.lam (C.S.cls n) ≤ C.p.Lam (C.S.cls z) :=
      le_sR C.p.lam (by have := (C.cls_nbr hz').1; omega)
    have h4 := C.L_ge_Lam z
    have h5 := (hg.vok hzn).lL
    linarith
  set c0 : Ch := ⟨C.p.tp (C.S.cls n) c1, C.p.tp (C.S.cls n) c2, l, 0⟩ with hc0
  let g' : Fin (C.p.nTb (C.S.cls n) + 1) → ℕ → Ch :=
    fun i => trunc n (Function.update g n ⟨c0.q1, c0.q2, l, w i⟩)
  have hg'n : ∀ i, g' i n = ⟨c0.q1, c0.q2, l, w i⟩ := fun i => by
    simp only [g', trunc_of_le _ le_rfl, Function.update_self]
  have hg'w : ∀ i y, y < n → g' i y = g y := fun i y hy => by
    simp only [g', trunc_of_le _ hy.le, Function.update_of_ne hy.ne]
  have hg'ne : ∀ i i' y, y ≠ n → g' i y = g' i' y := fun i i' y hy => by
    simp only [g', trunc, Function.update_of_ne hy]
  set tests := ((C.S.nbr n).filter (· < n)).sigma (fun z => C.Hs z) with htests
  let Bad : (Σ z : ℕ, C.ι z → ℤ) → Finset (Fin (C.p.nTb (C.S.cls n) + 1)) := fun τ =>
    univ.filter (fun i => (∃ y, y.1 = n ∧ τ.2 y ≠ 0) ∧ ¬ C.RelNZ (g' i τ.1).l (g' i) τ.1 τ.2)
  have hBad : ∀ τ ∈ tests, (Bad τ).card ≤ 1 := by
    rintro ⟨z, h⟩ hτ
    rw [htests, mem_sigma, mem_filter] at hτ
    obtain ⟨⟨hz, hzn⟩, hh⟩ := hτ
    have hvz := hg.vok hzn
    have : Fact (g z).l.Prime := ⟨hvz.lp⟩
    rw [card_le_one]
    intro a ha b hb
    simp only [Bad, mem_filter, mem_univ, true_and, RelNZ, not_not] at ha hb
    obtain ⟨⟨⟨y0, hy0m⟩, hy0n, hy0h⟩, hRa⟩ := ha
    obtain ⟨-, hRb⟩ := hb
    simp only at hy0n; subst y0
    rw [hg'w a z hzn] at hRa; rw [hg'w b z hzn] at hRb
    have hs := Rel_sub (C := C) (ℓ := (g z).l) h ⟨n, hy0m⟩ rfl (hg'ne a b)
    rw [hRa, hRb, sub_self] at hs
    have hcz := (C.cls_nbr hz).2
    have hu : (h ⟨n, hy0m⟩ : ZMod (g z).l) ≠ 0 :=
      C.h_unit hh (VOK.l_gt_T C hvz (i := C.S.cls z) (Nat.le_add_right _ _)) hy0h
    have hinv := sub_eq_zero.1 (((mul_eq_zero.1 hs.symm).resolve_left
      (mul_ne_zero hu (C.sg_ne z n))))
    have hD := inv_inj.1 hinv
    unfold D N at hD
    rw [hg'n a, hg'n b] at hD
    push_cast at hD
    have hK : ((C.S.P n / C.S.M z n : ℕ) : ZMod (g z).l) * (l : ZMod (g z).l) ≠ 0 := by
      refine mul_ne_zero ?_ ?_
      · rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hd
        have hMd : C.S.M z n ∣ C.S.P n := Nat.gcd_dvd_right _ _
        have hpos : 0 < C.S.P n / C.S.M z n :=
          Nat.div_pos (Nat.le_of_dvd (C.hB.P_pos n) hMd) (C.M_pos z n)
        have h1 := (Nat.le_of_dvd hpos hd).trans (Nat.div_le_self _ _)
        have h2 : ((g z).l : ℝ) ≤ C.S.P n := by exact_mod_cast h1
        have h3 := C.hB.P_le n
        have h4 := VOK.l_gt_Pm C hvz (i := C.S.cls n) (by have := (C.cls_nbr hz).1; omega)
        linarith
      · rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hd
        have := (Nat.prime_dvd_prime_iff_eq hvz.lp hlp).1 hd
        exact hlE1 z (C.nbr_ball2 hz) hzn this.symm
    have hw' : ((w a : ℕ) : ZMod (g z).l) = ((w b : ℕ) : ZMod (g z).l) := by
      rw [← mul_assoc, ← mul_assoc] at hD; exact mul_left_cancel₀ hK hD
    rw [ZMod.natCast_eq_natCast_iff] at hw'
    have ha' : w a < (g z).l := by exact_mod_cast hwlt a z hz hzn
    have hb' : w b < (g z).l := by exact_mod_cast hwlt b z hz hzn
    unfold Nat.ModEq at hw'
    rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hw'
    exact hwm.injective hw'
  have hcardT : tests.card ≤ C.p.nTb (C.S.cls n) := by
    rw [htests, card_sigma]
    calc ∑ z ∈ (C.S.nbr n).filter (· < n), (C.Hs z).card
        ≤ ∑ _z ∈ (C.S.nbr n).filter (· < n),
            (2 * C.p.Tm (C.S.cls n) + 1) ^ C.p.Dm (C.S.cls n) :=
          sum_le_sum fun z hz => card_Hs_le (mem_filter.1 hz).1
      _ ≤ _ := by
          rw [sum_const, smul_eq_mul]; unfold Prm.nTb
          exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (C.hB.deg n))
  have hlt2 : (tests.biUnion Bad).card < (univ : Finset (Fin (C.p.nTb (C.S.cls n) + 1))).card := by
    rw [card_univ, Fintype.card_fin]
    refine lt_of_le_of_lt (card_biUnion_le.trans ?_) (Nat.lt_succ_of_le hcardT)
    calc ∑ τ ∈ tests, (Bad τ).card ≤ ∑ _τ ∈ tests, 1 := sum_le_sum hBad
      _ = tests.card := by simp
  obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card hlt2
  -- 4. verification
  set c : Ch := ⟨c0.q1, c0.q2, l, w i⟩ with hc
  refine ⟨c, ?_⟩
  set G := trunc n (Function.update g n c) with hG
  have hGn : G n = c := by simp only [hG, trunc_of_le _ le_rfl, Function.update_self]
  have hGw : ∀ y, y < n → G y = g y := fun y hy => by
    simp only [hG, trunc_of_le _ hy.le, Function.update_of_ne hy.ne]
  have hvc : C.VOK n c := by
    obtain ⟨⟨a, b, hab⟩, h1, h2⟩ := hw i
    refine ⟨⟨c1, c2, hc1, hc2, hc12, rfl, rfl⟩, ⟨a, b, hab⟩, hlp, hlL, ?_, ?_⟩
    · push_cast
      have : (1 - C.p.τ (C.S.cls n)) * C.Y n = ((1 - C.p.τ (C.S.cls n)) * Z) * l := by
        rw [hZdef]; field_simp
      rw [this, mul_comm (l : ℝ)]; exact mul_le_mul_of_nonneg_right h1 hl0.le
    · push_cast
      have : C.Y n = Z * l := by rw [hZdef]; field_simp
      rw [this, mul_comm (l : ℝ)]; exact mul_le_mul_of_nonneg_right h2 hl0.le
  refine ⟨by rw [hGn]; exact hvc, ?_, ?_, ?_, ?_⟩
  · intro y hy hyn
    rw [hGn, hGw y hyn]
    have h1 := hq y hy c1 (by simp)
    have h2 := hq y hy c2 (by simp)
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  · intro y hy hyn
    rw [hGn, hGw y hyn]; exact hlE1 y hy hyn
  · intro h hh h0 hlt'
    unfold RelNZ
    rw [hGn]
    show C.Rel l G n h ≠ 0
    rw [C.Rel_congr (g' := g) fun y hy => hGw y.1 (hlt' y hy)]
    have : Fact l.Prime := ⟨hlp⟩
    intro hR
    have hDne : ∀ y ∈ C.supp n h, (C.D g n y : ZMod l) ≠ 0 := by
      intro y hy
      have hyn := hlt' y (mem_supp.1 hy)
      have hc := (C.cls_nbr y.2).1
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact C.ndvdD n (hg.vok hyn) hlp (VOK.l_gt_Pm C hvc (by omega))
        (VOK.l_gt_Qm C hvc (by omega)) (hlE1 y (C.nbr_ball2 y.2) hyn)
    have hN := C.Num_cast (g := g) (p := l) h hDne
    rw [hR, zero_mul, ZMod.intCast_zmod_eq_zero_iff_dvd] at hN
    apply hlE; apply mem_union_right
    rw [hE2, mem_biUnion]
    exact ⟨h, mem_filter.2 ⟨hh, h0, hlt'⟩, mem_filter.2 ⟨hl, hN⟩⟩
  · intro z hz hzn h hh hex hle
    have hmem : (⟨z, h⟩ : Σ z : ℕ, C.ι z → ℤ) ∈ tests := by
      rw [htests, mem_sigma, mem_filter]; exact ⟨⟨hz, hzn⟩, hh⟩
    have := fun hb => hi (mem_biUnion.2 ⟨_, hmem, hb⟩)
    simp only [Bad, mem_filter, mem_univ, true_and] at this
    exact by_contra fun hn => this ⟨hex, hn⟩
end Ctx
end Arith
end Basis
