import Basis.Asm.Assign11

/-! # Stage D, part 12: `Desc` and the chunk-count bound -/

namespace Basis
open Classical MeasureTheory

namespace Asg
namespace ACtx
variable (C : ACtx)

lemma desc (H : C.Hyp) : Desc C.hRL C.p C.b C.γ C.tD C.S where
  fin c k a h hB := by
    have hu : C.vld c (k, a) := h
    have hF : C.FinV (enc c k a) := C.finV_enc (u := (k, a)) hu hB
    have hs : C.st c (k, a) = (C.L c).o.out k ⟨a, h⟩ := C.st_eq h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [C.S_lo (u := (k, a)) hu hB]; exact congrArg Step.lo hs
    · rw [C.S_hi (u := (k, a)) hu hB]; exact congrArg Step.hi hs
    · rw [C.S_t (u := (k, a)) hu hB]; simp only [tt, d, hs]
    · simp only [S, if_pos hF, dc_enc, du_enc]
    · simp only [S, if_pos hF, dc_enc]
  dummy x hx := by
    have hF : ¬ C.FinV x := fun h => hx ((C.finV_iff x).1 h)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [S, if_neg hF]
  nch_pos x := by
    show 0 < C.nch x
    by_cases hF : C.FinV x
    · simp only [nch, if_pos hF]; have := C.bps_card H hF.1; omega
    · simp only [nch, if_neg hF]; omega
  first x i hi := by
    by_cases hF : C.FinV x
    · simp only [S, chlo, dif_pos hF, if_pos hF]
      exact C.ept_zero H hF.1 _ hi
    · simp only [S, chlo, dif_neg hF, if_neg hF]
  last x i hi := by
    by_cases hF : C.FinV x
    · simp only [S, chhi, dif_pos hF, if_pos hF]
      simp only [S, nch, if_pos hF] at hi
      have := C.bps_card H hF.1
      exact C.ept_last H hF.1 _ (by simp only; omega)
    · simp only [S, chhi, dif_neg hF, if_neg hF]
  next x i j hj := by
    by_cases hF : C.FinV x
    · simp only [S, chhi, chlo, dif_pos hF]
      congr 1; exact Fin.ext (by simp only; omega)
    · have := j.2; simp only [S, nch, if_neg hF] at this; omega
  lt x i := by
    by_cases hF : C.FinV x
    · simp only [S, chhi, chlo, dif_pos hF]
      exact C.ept_lt _ _ (by rw [Fin.lt_def]; simp)
    · simp only [S, chhi, chlo, dif_neg hF]; norm_num

/-! ## chunk counts -/

lemma R1_le_Kc (H : C.Hyp) {c n : ℕ} {u v : ℕ × ℕ} (h : C.el c n u v) : C.R1 c n u v ≤ C.p.Kc c := by
  have hu := (C.ad_vld h.1).1
  have hg := C.gw_pos H hu
  have hL1 : (1:ℝ) ≤ C.L1 c n u v := by
    have : 0 < C.L1 c n u v := Nat.ceil_pos.2 (div_pos (C.hh_pos H h) hg)
    exact_mod_cast this
  have hh1 : C.gw c u ≤ C.h1 c n u v := by unfold h1; nlinarith
  have hm := C.gw_mul H c u
  have hle : ((C.st c u).hi - (C.st c u).lo) / C.h1 c n u v ≤ C.p.Kc c := by
    rw [div_le_iff₀ (lt_of_lt_of_le hg hh1)]
    have hK : (0:ℝ) ≤ C.p.Kc c := Nat.cast_nonneg _
    nlinarith
  unfold R1
  exact (Nat.floor_le_floor hle).trans (by rw [Nat.floor_natCast])

lemma lenTT (H : C.Hyp) {c c' : ℕ} {x y : ℕ × ℕ} (hx : C.vld c x) (hy : C.vld c' y)
    (g : c' + 1 = c ∨ c' = c) (hk : x.1 ≤ y.1 + C.I c) :
    ((C.st c x).hi - (C.st c x).lo) * C.tt c x * C.tt c' y ≤
      8 * Hs C.hRL C.p c ^ 2 * 3 ^ C.I c := by
  obtain ⟨a1, a2, a3, -, -⟩ := C.st_good H hx
  have tx := C.tt_le H hx; have ty := C.tt_le H hy
  have dx := C.d_le H hx; have dy := C.d_le H hy
  have px := C.d_pos H hx; have py := C.d_pos H hy
  have hHx : (C.cs c).H ≤ Hs C.hRL C.p c := C.H_le_Hs (Or.inr (Or.inl rfl))
  have hHy : (C.cs c').H ≤ Hs C.hRL C.p c := C.H_le_Hs (by omega)
  have s1 : (0:ℝ) < √3 ^ x.1 := by positivity
  have s2 : (0:ℝ) < √3 ^ y.1 := by positivity
  have hr := sqrt3_ratio hk
  have hL : (C.st c x).hi - (C.st c x).lo ≤ 2 * (√3 ^ x.1 * √3 ^ x.1) := by
    rw [sqrt3_sq]; rw [pow_succ] at a3; linarith
  have hHs0 : 0 ≤ Hs C.hRL C.p c := by unfold Hs; positivity
  have e1 : C.tt c x ≤ 2 * (Hs C.hRL C.p c / √3 ^ x.1) :=
    tx.trans (by linarith [dx.trans (div_le_div_of_nonneg_right hHx s1.le)])
  have e2 : C.tt c' y ≤ 2 * (Hs C.hRL C.p c / √3 ^ y.1) :=
    ty.trans (by linarith [dy.trans (div_le_div_of_nonneg_right hHy s2.le)])
  have htx := C.tt_pos H hx; have hty := C.tt_pos H hy
  calc ((C.st c x).hi - (C.st c x).lo) * C.tt c x * C.tt c' y
      ≤ (2 * (√3 ^ x.1 * √3 ^ x.1)) * (2 * (Hs C.hRL C.p c / √3 ^ x.1)) *
          (2 * (Hs C.hRL C.p c / √3 ^ y.1)) :=
        mul_le_mul (mul_le_mul hL e1 htx.le (by positivity)) e2 hty.le (by positivity)
    _ = 8 * Hs C.hRL C.p c ^ 2 * (√3 ^ x.1 / √3 ^ y.1) := by field_simp; ring
    _ ≤ 8 * Hs C.hRL C.p c ^ 2 * 3 ^ C.I c := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_iff₀ s2]; linarith

lemma R2_le {I m q : ℕ} {lo hi tx ty : ℝ} (B : ℝ) (hI : 0 < I) (hm : 0 < m) (hq : 0 < q)
    (htx : 0 < tx) (hty : 0 < ty) (hlh : lo ≤ hi) (hB : m * q * ((hi - lo) * tx * ty) ≤ B) :
    ⌊(hi - lo) / h2 I m q tx ty⌋₊ ≤ ⌈B⌉₊ := by
  have hh := h2_pos (I := I) hm hq htx hty
  have hle : (hi - lo) / h2 I m q tx ty ≤ B := by
    unfold h2
    rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    have : (0:ℝ) ≤ 1 / (4 * (I : ℝ)) := by positivity
    have h0 : 0 ≤ (hi - lo) * tx * ty := by have := sub_nonneg.2 hlh; positivity
    have e : (hi - lo) * (m * q * tx * ty) = m * q * ((hi - lo) * tx * ty) := by ring
    have hB0 : 0 ≤ B := le_trans (by positivity) hB
    rw [e]
    exact hB.trans (le_mul_of_one_le_right hB0 (by linarith))
  exact (Nat.floor_le_floor hle).trans (Nat.floor_le_ceil _)

lemma bp_card (H : C.Hyp) {c : ℕ} {u : ℕ × ℕ} (hu : C.vld c u) (hf : ¬ C.inB c u.1) {O : Obj}
    (hO : O ∈ C.objs c u) : (C.role c u O).bp.card ≤ C.p.Kc c + 2 +
      ⌈8 * (spM3 C.hRL C.p C.sp c : ℝ) ^ 2 * Hs C.hRL C.p c ^ 2 * 3 ^ C.p.I c⌉₊ := by
  obtain ⟨-, -, ρ, hs⟩ := C.mem_objs.1 hO
  rw [C.role_eq H hf hs]
  have hpc : ∀ {a h : ℝ} {R : ℕ} {col : ℕ → ℤ}, (Role.pcs a h R col).bp.card ≤ R + 1 := by
    intro a h R col
    exact Finset.card_image_le.trans (by rw [Finset.card_range])
  set B := 8 * (spM3 C.hRL C.p C.sp c : ℝ) ^ 2 * Hs C.hRL C.p c ^ 2 * 3 ^ C.p.I c
  have hSp : ∀ {O' : Obj}, C.OK O' → (O'.1 + 1 = c ∨ O'.1 = c) →
      (C.prm O' : ℝ) ≤ spM3 C.hRL C.p C.sp c := by
    intro O' hk h
    have := C.prm_le H hk
    unfold spM3
    rcases h with h | h
    · have e : O'.1 = c - 1 := by omega
      rw [e] at this; exact_mod_cast (by omega : C.prm O' ≤ _)
    · rw [h] at this; exact_mod_cast (by omega : C.prm O' ≤ _)
  rcases hs with ⟨n, z, hp, rfl, rfl⟩ | ⟨n, z, hp, rfl, rfl⟩ | ⟨n, z, hp, -, rfl, rfl⟩ |
    ⟨ℓ, n, Z, rfl, hB, hp, rfl, rfl⟩ | ⟨ℓ, n, Z, rfl, hB, hp, rfl, rfl⟩ |
    ⟨ℓ, n, y, rfl, hB, hBy, ha, hp, -, rfl, rfl⟩ | ⟨ℓ, n, y, rfl, hB, hBy, ha, hp, -, rfl, rfl⟩ |
    ⟨ℓ, n, Z, rfl, hB, hp, hZ, -, rfl, rfl⟩
  · exact hpc.trans (by have := C.R1_le_Kc H hp.2.1; omega)
  · simp [Role.bp]
  · simp [Role.bp]
  · simp [Role.bp]
  · simp [Role.bp]
  · refine hpc.trans ?_
    have hy := (C.ad_vld ha).2
    have hm := C.mb_pos H hp.2.1
    have hOK := C.bobj_OK' H ha (C.tc_ann H hB hBy ha hp.2.1)
    have hq := (C.prm_prime H hOK).pos
    have hR := R2_le (I := C.I ℓ) (m := C.mb ℓ n (C.par ℓ u) (C.par ℓ y))
      (q := C.mβ (ℓ+1) n (C.eb (ℓ+1) u y)) B (by have := C.I_ge H ℓ; omega) hm hq
      (C.tt_pos H hu) (C.tt_pos H hy) (C.st_good H hu).2.1.le (by
        have hk : u.1 ≤ y.1 + C.I (ℓ+1) := by
          have := hp.2.1.2.2.2.1; simp only [par_fst] at this
          rw [C.I_succ]; omega
        have hL := C.lenTT H hu hy (Or.inr rfl) hk
        have h1 : (C.mb ℓ n (C.par ℓ u) (C.par ℓ y) : ℝ) ≤ spM3 C.hRL C.p C.sp (ℓ+1) :=
          hSp (C.bobj_OK H hp.2.1) (Or.inl (by simp [bobj]))
        have h2 : (C.mβ (ℓ+1) n (C.eb (ℓ+1) u y) : ℝ) ≤ spM3 C.hRL C.p C.sp (ℓ+1) :=
          hSp hOK (Or.inr (by simp [bobj]))
        have h0 : 0 ≤ ((C.st (ℓ+1) u).hi - (C.st (ℓ+1) u).lo) * C.tt (ℓ+1) u * C.tt (ℓ+1) y := by
          have := (C.st_good H hu).2.1; have := C.tt_pos H hu; have := C.tt_pos H hy
          have : 0 ≤ (C.st (ℓ+1) u).hi - (C.st (ℓ+1) u).lo := by linarith
          positivity
        have hm0 : (0:ℝ) ≤ C.mb ℓ n (C.par ℓ u) (C.par ℓ y) := Nat.cast_nonneg _
        have hq0 : (0:ℝ) ≤ C.mβ (ℓ+1) n (C.eb (ℓ+1) u y) := Nat.cast_nonneg _
        simp only [B, ACtx.I] at hL ⊢
        calc _ ≤ (spM3 C.hRL C.p C.sp (ℓ+1) : ℝ) * spM3 C.hRL C.p C.sp (ℓ+1) *
              (8 * Hs C.hRL C.p (ℓ+1) ^ 2 * 3 ^ C.p.I (ℓ+1)) :=
              mul_le_mul (mul_le_mul h1 h2 hq0 (by positivity)) hL h0 (by positivity)
          _ = _ := by ring)
    unfold R2t h2t
    omega
  · simp [Role.bp]
  · refine hpc.trans ?_
    have hZ' := (C.ad_vld hp.2.1.1).2
    have hm := C.mb_pos H hp.2.1
    have hOK := C.sobj_OK H hp.2.1
    have hq := (C.prm_prime H hOK).pos
    have hR := R2_le (I := C.I ℓ) (m := C.mb ℓ n (C.par ℓ u) Z) (q := C.prm (C.sobj ℓ n (C.par ℓ u) Z))
      B (by have := C.I_ge H ℓ; omega) hm hq
      (C.tt_pos H hu) (C.tt_pos H hZ') (C.st_good H hu).2.1.le (by
        have hk : u.1 ≤ Z.1 + C.I (ℓ+1) := by
          have := hp.2.1.2.2.2.1; simp only [par_fst] at this
          rw [C.I_succ]; omega
        have hL := C.lenTT H hu hZ' (Or.inl rfl) hk
        have h1 : (C.mb ℓ n (C.par ℓ u) Z : ℝ) ≤ spM3 C.hRL C.p C.sp (ℓ+1) :=
          hSp (C.bobj_OK H hp.2.1) (Or.inl (by simp [bobj]))
        have h2 : (C.prm (C.sobj ℓ n (C.par ℓ u) Z) : ℝ) ≤ spM3 C.hRL C.p C.sp (ℓ+1) :=
          hSp hOK (Or.inr (by simp [sobj]))
        have h0 : 0 ≤ ((C.st (ℓ+1) u).hi - (C.st (ℓ+1) u).lo) * C.tt (ℓ+1) u * C.tt ℓ Z := by
          have := (C.st_good H hu).2.1; have := C.tt_pos H hu; have := C.tt_pos H hZ'
          have : 0 ≤ (C.st (ℓ+1) u).hi - (C.st (ℓ+1) u).lo := by linarith
          positivity
        have hm0 : (0:ℝ) ≤ C.mb ℓ n (C.par ℓ u) Z := Nat.cast_nonneg _
        have hq0 : (0:ℝ) ≤ C.prm (C.sobj ℓ n (C.par ℓ u) Z) := Nat.cast_nonneg _
        simp only [B, ACtx.I] at hL ⊢
        calc _ ≤ (spM3 C.hRL C.p C.sp (ℓ+1) : ℝ) * spM3 C.hRL C.p C.sp (ℓ+1) *
              (8 * Hs C.hRL C.p (ℓ+1) ^ 2 * 3 ^ C.p.I (ℓ+1)) :=
              mul_le_mul (mul_le_mul h1 h2 hq0 (by positivity)) hL h0 (by positivity)
          _ = _ := by ring)
    unfold R2s h2s
    omega

lemma nch_le (H : C.Hyp) (x : ℕ) : C.S.nch x ≤ chiB C.hRL C.p C.sp (C.S.cls x) := by
  show C.nch x ≤ _
  by_cases hF : C.FinV x
  · simp only [nch, if_pos hF, S]
    unfold chiB
    set c := dc x; set u := du x
    have h1 : (C.bps c u).card ≤ 2 + ∑ O ∈ C.objs c u, (C.role c u O).bp.card := by
      unfold bps
      refine (Finset.card_insert_le _ _).trans ?_
      refine (Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans ?_
      have := (Finset.card_filter_le ((C.objs c u).biUnion (fun O => (C.role c u O).bp))
        (fun z => (C.st c u).lo < z ∧ z < (C.st c u).hi)).trans Finset.card_biUnion_le
      omega
    have h2 : ∑ O ∈ C.objs c u, (C.role c u O).bp.card ≤ (C.objs c u).card * (C.p.Kc c + 2 +
        ⌈8 * (spM3 C.hRL C.p C.sp c : ℝ) ^ 2 * Hs C.hRL C.p c ^ 2 * 3 ^ C.p.I c⌉₊) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun O hO => C.bp_card H hF.1 hF.2 hO)
    have h3 : (C.objs c u).card ≤ nprB C.hRL C.p c :=
      (Finset.card_filter_le _ _).trans (C.card_box c u.1)
    have h4 := Nat.mul_le_mul_right (C.p.Kc c + 2 +
        ⌈8 * (spM3 C.hRL C.p C.sp c : ℝ) ^ 2 * Hs C.hRL C.p c ^ 2 * 3 ^ C.p.I c⌉₊) h3
    omega
  · simp only [nch, if_neg hF, S]; unfold chiB; omega

end ACtx
end Asg
end Basis
