import Basis.Asm.Assign10

/-! # Stage D, part 11: `Bounds` and `Desc` of the covering system -/

namespace Basis
open Classical MeasureTheory

namespace Asg
namespace ACtx
variable (C : ACtx)

lemma finV_iff (x : ℕ) : C.FinV x ↔ ∃ c k a, a < C.nO c k ∧ ¬ C.inB c k ∧ x = enc c k a := by
  constructor
  · intro h; exact ⟨dc x, (du x).1, (du x).2, h.1, h.2, by simp [enc, dc, du, Nat.pair_unpair]⟩
  · rintro ⟨c, k, a, h1, h2, rfl⟩
    simp only [FinV, dc_enc, du_enc]; exact ⟨h1, h2⟩

lemma fin_dec {x : ℕ} (h : C.FinV x) : x = enc (dc x) (du x).1 (du x).2 := by
  simp [enc, dc, du, Nat.pair_unpair]

/-! ## chunks of a final vertex -/

lemma cover_aux (H : C.Hyp) {c : ℕ} {u : ℕ × ℕ} (hu : C.vld c u) {z : ℝ} (h1 : (C.st c u).lo ≤ z)
    (h2 : z ≤ (C.st c u).hi) : ∃ a : ℕ, ∃ ha : a + 1 < (C.bps c u).card,
      C.ept c u ⟨a, by omega⟩ ≤ z ∧ z ≤ C.ept c u ⟨a + 1, ha⟩ := by
  have hN := C.bps_card H hu
  have hQ : ∃ a, ∃ ha : a + 1 < (C.bps c u).card, z ≤ C.ept c u ⟨a + 1, ha⟩ :=
    ⟨(C.bps c u).card - 2, by omega, by rw [C.ept_last H hu _ (by simp; omega)]; exact h2⟩
  let a := Nat.find hQ
  obtain ⟨ha, hz⟩ := Nat.find_spec hQ
  refine ⟨a, ha, ?_, hz⟩
  rcases Nat.eq_zero_or_pos a with h0 | hpos
  · rw [C.ept_zero H hu _ (by simp [h0])]; exact h1
  · have hn := Nat.find_min hQ (show a - 1 < a by omega)
    push Not at hn
    have := hn (by omega)
    have e : (⟨a - 1 + 1, by omega⟩ : Fin (C.bps c u).card) = ⟨a, by omega⟩ := Fin.ext (by simp; omega)
    rw [e] at this; exact this.le

/-! ## bounds on prescriptions -/

lemma card_box (c k : ℕ) : (C.box c k).card ≤ nprB C.hRL C.p c := by
  unfold box nprB
  rw [Finset.card_product, Finset.card_product, Nat.card_Icc, Finset.card_range]
  have : ({c - 1, c, c + 1} : Finset ℕ).card ≤ 3 := Finset.card_le_three
  have e : k + C.I c + 1 + 1 - k = C.p.I c + 2 := by simp only [ACtx.I]; omega
  rw [e]
  calc _ ≤ 3 * ((C.p.I c + 2) * (nsup C.hRL C.p (c - 1) + nsup C.hRL C.p c +
        nsup C.hRL C.p (c + 1))) := Nat.mul_le_mul_right _ this
    _ = _ := by ring

lemma prs_le (H : C.Hyp) {c : ℕ} {u : ℕ × ℕ} {q : ℕ} (hq : q ∈ C.prs c u) :
    q ≤ spM3 C.hRL C.p C.sp c := by
  obtain ⟨O, hO, rfl⟩ := Finset.mem_image.1 hq
  obtain ⟨hb, hk, -⟩ := C.mem_objs.1 hO
  have := C.prm_le H hk
  simp only [box, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hb
  unfold spM3
  rcases hb.1 with h | h | h <;> rw [h] at this <;> omega

lemma Nb_pos (H : C.Hyp) (ℓ : ℕ) : 1 ≤ (C.cs ℓ).Nb := by
  obtain ⟨B, h1, h2⟩ := (C.spec H ℓ).bkt_count 0
  have hm := h2 1 one_pos (annulus_eq (by norm_num) (by norm_num))
  exact le_trans (Finset.card_pos.2 ⟨_, hm⟩) h1

lemma spMax_two (H : C.Hyp) (ℓ : ℕ) : 2 ≤ spMax C.hRL C.p C.sp ℓ := by
  have hOK : C.OK (ℓ, 0, 0) := by
    unfold OK nsup; have := C.Nb_pos H ℓ; dsimp only [ACtx.cs] at *; omega
  exact le_trans (C.prm_prime H hOK).two_le (C.prm_le H hOK)

lemma spM3_pos (H : C.Hyp) (c : ℕ) : 1 ≤ spM3 C.hRL C.p C.sp c := by
  have := C.spMax_two H c; unfold spM3; omega

lemma PP_pos (H : C.Hyp) (c : ℕ) (u : ℕ × ℕ) : 0 < C.PP c u :=
  Finset.prod_pos (fun q hq => (C.prs_prime H hq).pos)

lemma PP_le (H : C.Hyp) (c : ℕ) (u : ℕ × ℕ) : (C.PP c u : ℝ) ≤ PmB C.hRL C.p C.sp c := by
  unfold PP PmB
  have h1 : (C.prs c u).card ≤ nprB C.hRL C.p c :=
    (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans (C.card_box c u.1)
  push_cast
  calc ∏ q ∈ C.prs c u, (q : ℝ) ≤ ∏ _q ∈ C.prs c u, (spM3 C.hRL C.p C.sp c : ℝ) :=
        Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
          (fun q hq => by exact_mod_cast C.prs_le H hq)
    _ = (spM3 C.hRL C.p C.sp c : ℝ) ^ (C.prs c u).card := Finset.prod_const _
    _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast C.spM3_pos H c) h1


/-! ## neighbours -/

lemma mem_nbr {x y : ℕ} (h : y ∈ C.S.nbr x) : C.FinV x ∧ ∃ c' v, C.vld c' v ∧ ¬ C.inB c' v.1 ∧
    y = enc c' v.1 v.2 ∧ (C.Used (dc x) (du x) c' v ∨ C.Used c' v (dc x) (du x)) := by
  by_cases hF : C.FinV x
  · refine ⟨hF, ?_⟩
    simp only [S, if_pos hF, nbrs, Finset.mem_image, Finset.mem_filter] at h
    obtain ⟨t, ⟨-, h1, h2, h3⟩, rfl⟩ := h
    exact ⟨t.1, t.2, h1, h2, rfl, h3⟩
  · simp only [S, if_neg hF] at h; exact absurd h (Finset.notMem_empty _)

lemma tt_le (H : C.Hyp) {c : ℕ} {u : ℕ × ℕ} (hu : C.vld c u) : C.tt c u ≤ 2 * C.d c u := by
  unfold tt; have := C.d_pos H hu
  have hI : (100:ℝ) ≤ C.I c := by exact_mod_cast C.I_ge H c
  have : 8 / (C.I c : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  nlinarith

lemma H_le_Hs {c c' : ℕ} (h : c' + 1 = c ∨ c' = c ∨ c' = c + 1) :
    (C.cs c').H ≤ Hs C.hRL C.p c := by
  unfold Hs
  have hA := le_abs_self (cst C.hRL C.p c').H
  have := abs_nonneg (cst C.hRL C.p (c-1)).H
  have := abs_nonneg (cst C.hRL C.p c).H
  have := abs_nonneg (cst C.hRL C.p (c+1)).H
  rcases h with rfl | rfl | rfl
  · simp only [Nat.add_sub_cancel] at *; dsimp only [ACtx.cs]; linarith
  · dsimp only [ACtx.cs]; linarith
  · dsimp only [ACtx.cs]; linarith

lemma ηs_le {c c' : ℕ} (h : c' + 1 = c ∨ c' = c ∨ c' = c + 1) :
    ηs C.hRL C.p c ≤ (C.cs c').η := by
  unfold ηs
  rcases h with rfl | rfl | rfl
  · simp only [Nat.add_sub_cancel]
    exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact min_le_right _ _

lemma ηs_pos (H : C.Hyp) (c : ℕ) : 0 < ηs C.hRL C.p c := by
  unfold ηs
  exact lt_min (lt_min (C.η_pos H _) (C.η_pos H _)) (C.η_pos H _)

/-- data of a used neighbour, oriented either way -/
lemma used_near {c c' : ℕ} {u v : ℕ × ℕ} (h : C.Used c u c' v ∨ C.Used c' v c u) :
    (c' + 1 = c ∨ c' = c ∨ c' = c + 1) ∧ v.1 ≤ u.1 + C.I c ∧ u.1 ≤ v.1 + C.I c ∧
      u.1 ≤ v.1 + C.I c' + 1 ∧ v.1 ≤ u.1 + C.I c' + 1 := by
  rcases h with ⟨i, n, h⟩ | ⟨i, n, h⟩ <;> obtain ⟨g1, g2, g3, g4⟩ := C.usedAt_near h <;>
    simp only [ACtx.I, Par.I] at * <;> omega

lemma tt_lo (H : C.Hyp) {c c' : ℕ} {v : ℕ × ℕ} (hv : C.vld c' v)
    (g1 : c' + 1 = c ∨ c' = c ∨ c' = c + 1) : ηs C.hRL C.p c / √3 ^ v.1 ≤ C.tt c' v := by
  have h1 := C.d_ge H hv; have h2 := C.tt_ge H hv
  have h3 : (0:ℝ) ≤ 4 / C.I c' * C.d c' v := by have := C.d_pos H hv; positivity
  have h5 : ηs C.hRL C.p c / √3 ^ v.1 ≤ (C.cs c').η / √3 ^ v.1 :=
    div_le_div_of_nonneg_right (C.ηs_le g1) (by positivity)
  have h6 : C.d c' v ≤ (1 + 4 / C.I c') * C.d c' v := by linarith
  linarith

lemma comp_aux (H : C.Hyp) {c c' : ℕ} {u v : ℕ × ℕ} (hu : C.vld c u) (hv : C.vld c' v)
    (g1 : c' + 1 = c ∨ c' = c ∨ c' = c + 1) (g2 : v.1 ≤ u.1 + C.I c) :
    1 / (C.tt c' v * C.PP c' v) ≤ kapB C.hRL C.p C.sp c * (1 / (C.tt c u * C.PP c u)) := by
  have htx := C.tt_pos H hu; have hty := C.tt_pos H hv
  have hPx' : (0:ℝ) < C.PP c u := by exact_mod_cast C.PP_pos H c u
  have hPy' : (1:ℝ) ≤ C.PP c' v := by exact_mod_cast C.PP_pos H c' v
  have hη := C.ηs_pos H c
  have hPm := C.PP_le H c u
  have s1 : (0:ℝ) < √3 ^ u.1 := by positivity
  have s2 : (0:ℝ) < √3 ^ v.1 := by positivity
  have hr := sqrt3_ratio g2
  have hHs : (C.cs c).H ≤ Hs C.hRL C.p c := C.H_le_Hs (Or.inr (Or.inl rfl))
  have hHs0 : 0 ≤ Hs C.hRL C.p c := by unfold Hs; positivity
  have hPm0 : 0 ≤ PmB C.hRL C.p C.sp c := le_trans hPx'.le hPm
  have hx1 : C.tt c u ≤ 2 * Hs C.hRL C.p c / √3 ^ u.1 := by
    have h1 := C.tt_le H hu; have h2 := C.d_le H hu
    have : C.d c u ≤ Hs C.hRL C.p c / √3 ^ u.1 :=
      h2.trans (div_le_div_of_nonneg_right hHs s1.le)
    calc C.tt c u ≤ 2 * C.d c u := h1
      _ ≤ 2 * (Hs C.hRL C.p c / √3 ^ u.1) := by linarith
      _ = _ := by ring
  have hy1 := C.tt_lo H hv g1
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  unfold kapB
  set K := 2 * PmB C.hRL C.p C.sp c * Hs C.hRL C.p c * 3 ^ C.p.I c / ηs C.hRL C.p c
  have hK : 0 ≤ K := by positivity
  have step1 : C.tt c u * C.PP c u ≤ 2 * Hs C.hRL C.p c / √3 ^ u.1 * PmB C.hRL C.p C.sp c :=
    mul_le_mul hx1 hPm hPx'.le (by positivity)
  have step2 : 2 * Hs C.hRL C.p c / √3 ^ u.1 * PmB C.hRL C.p C.sp c ≤
      K * (ηs C.hRL C.p c / √3 ^ v.1) := by
    have e : K * (ηs C.hRL C.p c / √3 ^ v.1) =
        2 * PmB C.hRL C.p C.sp c * Hs C.hRL C.p c * 3 ^ C.p.I c / √3 ^ v.1 := by
      simp only [K]; field_simp
    rw [e, div_mul_eq_mul_div, div_le_div_iff₀ s1 s2]
    have := mul_le_mul_of_nonneg_left hr (show (0:ℝ) ≤ 2 * Hs C.hRL C.p c *
      PmB C.hRL C.p C.sp c by positivity)
    have e2 : (3:ℝ) ^ C.I c = 3 ^ C.p.I c := rfl
    rw [e2] at this
    linarith
  have step3 : K * (ηs C.hRL C.p c / √3 ^ v.1) ≤ K * (C.tt c' v * C.PP c' v) := by
    apply mul_le_mul_of_nonneg_left _ hK
    calc ηs C.hRL C.p c / √3 ^ v.1 ≤ C.tt c' v := hy1
      _ ≤ C.tt c' v * C.PP c' v := le_mul_of_one_le_right hty.le hPy'
  linarith

lemma rho_aux (H : C.Hyp) {c c' : ℕ} {u v : ℕ × ℕ} (hu : C.vld c u) (hv : C.vld c' v)
    (g1 : c' + 1 = c ∨ c' = c ∨ c' = c + 1) (g2 : v.1 ≤ u.1 + C.I c) {M : ℝ} (hM : 1 ≤ M) :
    rhoB C.hRL C.p C.γ c ≤ C.γ c * 3 ^ u.1 * M * C.tt c u * C.tt c' v := by
  have hη := C.ηs_pos H c
  have hγ := H.rq.γpos c
  have s1 : (0:ℝ) < √3 ^ u.1 := by positivity
  have s2 : (0:ℝ) < √3 ^ v.1 := by positivity
  have hr := sqrt3_ratio g2
  have hx := C.tt_lo H hu (Or.inr (Or.inl rfl))
  have hy := C.tt_lo H hv g1
  unfold rhoB
  have e3 : (3:ℝ) ^ u.1 = √3 ^ u.1 * √3 ^ u.1 := (sqrt3_sq _).symm
  have step1 : C.γ c * ηs C.hRL C.p c ^ 2 / 3 ^ C.p.I c ≤
      C.γ c * 3 ^ u.1 * 1 * (ηs C.hRL C.p c / √3 ^ u.1) * (ηs C.hRL C.p c / √3 ^ v.1) := by
    have e : C.γ c * 3 ^ u.1 * 1 * (ηs C.hRL C.p c / √3 ^ u.1) * (ηs C.hRL C.p c / √3 ^ v.1) =
        C.γ c * ηs C.hRL C.p c ^ 2 * √3 ^ u.1 / √3 ^ v.1 := by
      rw [e3]; field_simp
    rw [e, div_le_div_iff₀ (by positivity) s2]
    have := mul_le_mul_of_nonneg_left hr (show (0:ℝ) ≤ C.γ c * ηs C.hRL C.p c ^ 2 by positivity)
    have e2 : (3:ℝ) ^ C.I c = 3 ^ C.p.I c := rfl
    rw [e2] at this
    linarith
  have step2 : C.γ c * 3 ^ u.1 * 1 * (ηs C.hRL C.p c / √3 ^ u.1) * (ηs C.hRL C.p c / √3 ^ v.1) ≤
      C.γ c * 3 ^ u.1 * M * C.tt c u * C.tt c' v := by
    have htx := C.tt_pos H hu
    have hM0 : (0:ℝ) < M := by linarith
    apply mul_le_mul _ hy (by positivity)
      (mul_pos (mul_pos (mul_pos hγ (by positivity)) hM0) htx).le
    apply mul_le_mul _ hx (by positivity) (mul_pos (mul_pos hγ (by positivity)) hM0).le
    exact mul_le_mul_of_nonneg_left hM (by positivity)
  linarith

/-! ## the bounds -/

lemma bounds (H : C.Hyp) :
    C.S.Bounds (DeltaB C.hRL C.p) (PmB C.hRL C.p C.sp) (kapB C.hRL C.p C.sp) (rhoB C.hRL C.p C.γ) where
  t_pos x := by
    by_cases hF : C.FinV x
    · simp only [S, if_pos hF]; exact C.tt_pos H hF.1
    · simp only [S, if_neg hF]; exact H.tD
  ext_pos x := by
    by_cases hF : C.FinV x
    · simp only [S, if_pos hF]; have := H.rq.γpos (dc x); positivity
    · simp only [S, if_neg hF]; norm_num
  lo_hi x := by
    by_cases hF : C.FinV x
    · simp only [S, if_pos hF]; exact (C.st_good H hF.1).2.1
    · simp only [S, if_neg hF]; norm_num
  P_pos x := by
    by_cases hF : C.FinV x
    · simp only [S, if_pos hF]; exact C.PP_pos H _ _
    · simp only [S, if_neg hF]; norm_num
  P_sqfree x := by
    by_cases hF : C.FinV x
    · simp only [S, if_pos hF, PP]
      refine Finset.squarefree_prod_of_pairwise_isCoprime (fun a ha b hb hab => ?_)
        (fun q hq => (C.prs_prime H hq).prime.squarefree)
      exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (C.prs_prime H ha)
        (C.prs_prime H hb)).2 hab)
    · simp only [S, if_neg hF]; exact squarefree_one
  P_le x := by
    by_cases hF : C.FinV x
    · simp only [S, if_pos hF]; exact C.PP_le H _ _
    · simp only [S, if_neg hF]; push_cast
      unfold PmB; exact one_le_pow₀ (by exact_mod_cast C.spM3_pos H 0)
  cover x z h1 h2 := by
    by_cases hF : C.FinV x
    · simp only [S, if_pos hF] at h1 h2
      obtain ⟨a, ha, k1, k2⟩ := C.cover_aux H hF.1 h1 h2
      have hn : a < C.nch x := by simp only [nch, if_pos hF]; omega
      refine ⟨⟨a, hn⟩, ?_, ?_⟩ <;> simp only [S, chlo, chhi, dif_pos hF] <;> assumption
    · simp only [S, if_neg hF] at h1 h2
      have hn : 0 < C.nch x := by simp only [nch, if_neg hF]; omega
      refine ⟨⟨0, hn⟩, ?_, ?_⟩ <;> simp only [S, chlo, chhi, dif_neg hF] <;> assumption
  symm x y h := by
    obtain ⟨hF, c', v, hv, hfv, rfl, hU⟩ := C.mem_nbr h
    rw [C.S_nbr hv hfv]
    obtain ⟨g1, g2, g3, g4, g5⟩ := C.used_near hU
    refine Finset.mem_image.2 ⟨(dc x, du x), Finset.mem_filter.2 ⟨?_, hF.1, hF.2, hU.symm⟩,
      (C.fin_dec hF).symm⟩
    simp only [nbox, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc,
      Finset.mem_range]
    have hcc : dc x + 1 = c' ∨ dc x = c' ∨ dc x = c' + 1 := by omega
    refine ⟨by omega, ⟨by omega, by omega⟩, ?_⟩
    exact lt_of_lt_of_le (lt_of_lt_of_le hF.1 (C.nO_le H _ _)) (C.Vle H hcc)
  irrefl x h := by
    obtain ⟨hF, c', v, hv, hfv, he, hU⟩ := C.mem_nbr h
    have e := C.fin_dec hF
    rw [e] at he
    simp only [enc] at he
    have h1 := Nat.pair_eq_pair.1 he
    have h2 := Nat.pair_eq_pair.1 h1.2
    have hv' : v = du x := Prod.ext h2.1.symm h2.2.symm
    subst hv'
    rcases hU with ⟨i, n, hU⟩ | ⟨i, n, hU⟩
    · exact C.usedAt_ne H hU ⟨h1.1, rfl⟩
    · exact C.usedAt_ne H hU ⟨h1.1.symm, rfl⟩
  deg x := by
    by_cases hF : C.FinV x
    · simp only [S, if_pos hF, nbrs]
      refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
      unfold nbox DeltaB
      rw [Finset.card_product, Finset.card_product, Nat.card_Icc, Finset.card_range]
      have : ({dc x - 1, dc x, dc x + 1} : Finset ℕ).card ≤ 3 := Finset.card_le_three
      have e : (du x).1 + C.I (dc x) + 1 + 1 - ((du x).1 - (C.I (dc x) + 1)) ≤
          2 * C.p.I (dc x) + 5 := by simp only [ACtx.I]; omega
      calc _ ≤ 3 * ((2 * C.p.I (dc x) + 5) * Vs C.hRL C.p (dc x)) :=
            Nat.mul_le_mul this (Nat.mul_le_mul_right _ e)
        _ = _ := by ring
    · rw [show C.S.nbr x = ∅ by simp only [S, if_neg hF]]; simp
  cls_nbr x y h := by
    obtain ⟨hF, c', v, hv, hfv, rfl, hU⟩ := C.mem_nbr h
    rw [C.S_cls hv hfv]; simp only [S, if_pos hF]
    obtain ⟨g1, -⟩ := C.used_near hU; omega
  comp x y h := by
    obtain ⟨hF, c', v, hv, hfv, rfl, hU⟩ := C.mem_nbr h
    rw [C.S_t hv hfv, C.S_P hv hfv]; simp only [S, if_pos hF]
    obtain ⟨g1, g2, -⟩ := C.used_near hU
    exact C.comp_aux H hF.1 hv g1 g2
  rho x y h := by
    obtain ⟨hF, c', v, hv, hfv, rfl, hU⟩ := C.mem_nbr h
    rw [C.S_t hv hfv]; simp only [S, if_pos hF]
    obtain ⟨g1, g2, -⟩ := C.used_near hU
    have hM : (1:ℝ) ≤ C.S.M x (enc c' v.1 v.2) := by
      simp only [CovSys.M, C.S_P hv hfv]
      simp only [S, if_pos hF]
      exact_mod_cast Nat.gcd_pos_of_pos_left _ (C.PP_pos H _ _)
    exact C.rho_aux H hF.1 hv g1 g2 hM
  rho_pos j := by
    unfold rhoB; have := H.rq.γpos j; have := C.ηs_pos H j; positivity

end ACtx
end Asg
end Basis
