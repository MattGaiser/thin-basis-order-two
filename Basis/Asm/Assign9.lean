import Basis.Asm.Assign8

/-! # Stage D, part 9: first selection (Lemmas 5.2, 5.5; S1 cut bound) -/

namespace Basis
open Classical MeasureTheory

namespace Asg

lemma sqrt3_sq (k : ℕ) : √3 ^ k * √3 ^ k = (3:ℝ) ^ k := by
  rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]

lemma sqrt3_ratio {a b I : ℕ} (h : a ≤ b + I) : √3 ^ a ≤ √3 ^ b * 3 ^ I := by
  have h1 : (1:ℝ) ≤ √3 := by rw [Real.one_le_sqrt]; norm_num
  calc √3 ^ a ≤ √3 ^ (b + I) := pow_le_pow_right₀ h1 h
    _ = √3 ^ b * √3 ^ I := pow_add _ _ _
    _ ≤ √3 ^ b * 3 ^ I := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num) _

namespace ACtx
variable (C : ACtx)

/-- geometry: `|I_u| d_u d_v ≤ 2 H² 3^I` for an eligible pair -/
lemma len_dd (H : C.Hyp) {i n : ℕ} {u v : ℕ × ℕ} (h : C.el i n u v) :
    ((C.st i u).hi - (C.st i u).lo) * C.d i u * C.d i v ≤ 2 * (C.cs i).H ^ 2 * 3 ^ C.I i := by
  obtain ⟨hu, hv⟩ := C.ad_vld h.1
  obtain ⟨a1, a2, a3, -, -⟩ := C.st_good H hu
  have du := C.d_le H hu; have dv := C.d_le H hv
  have pu := C.d_pos H hu; have pv := C.d_pos H hv
  have hH := C.H_pos H hu
  have s1 : (0:ℝ) < √3 ^ u.1 := by positivity
  have s2 : (0:ℝ) < √3 ^ v.1 := by positivity
  have hk : u.1 ≤ v.1 + C.I i := by have := h.2.2.2.1; omega
  have hr := sqrt3_ratio hk
  have hL : (C.st i u).hi - (C.st i u).lo ≤ 2 * (√3 ^ u.1 * √3 ^ u.1) := by
    rw [sqrt3_sq]; rw [pow_succ] at a3; linarith
  calc ((C.st i u).hi - (C.st i u).lo) * C.d i u * C.d i v
      ≤ (2 * (√3 ^ u.1 * √3 ^ u.1)) * ((C.cs i).H / √3 ^ u.1) * ((C.cs i).H / √3 ^ v.1) := by
        apply mul_le_mul (mul_le_mul hL du pu.le (by positivity)) dv pv.le (by positivity)
    _ = 2 * (C.cs i).H ^ 2 * (√3 ^ u.1 / √3 ^ v.1) := by field_simp
    _ ≤ 2 * (C.cs i).H ^ 2 * 3 ^ C.I i := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_iff₀ s2]; linarith

/-- S1: the sub-step width is at most `h / (10 I)` -/
lemma gw_le (H : C.Hyp) {i n : ℕ} {u v : ℕ × ℕ} (h : C.el i n u v) :
    10 * (C.I i : ℝ) * C.gw i u ≤ C.hh i n u v := by
  obtain ⟨hu, hv⟩ := C.ad_vld h.1
  have pu := C.d_pos H hu; have pv := C.d_pos H hv
  have hH := C.H_pos H hu
  have hI : (100:ℝ) ≤ C.I i := by exact_mod_cast C.I_ge H i
  have hm : (0:ℝ) < C.mb i n u v := by exact_mod_cast C.mb_pos H h
  have hmle : (C.mb i n u v : ℝ) ≤ spMax C.hRL C.p C.sp i := by
    exact_mod_cast C.prm_le H (C.bobj_OK H h)
  have hK := H.rq.Kc i
  have hKpos : (0:ℝ) < C.p.Kc i := by exact_mod_cast C.Kc_pos H i
  have hLD := C.len_dd H h
  have hL : 0 < (C.st i u).hi - (C.st i u).lo := by linarith [(C.st_good H hu).2.1]
  have h3 : (0:ℝ) < 3 ^ C.I i := by positivity
  -- hh ≥ 1/(2 m d_u d_v)
  have hhh : 1 / (2 * C.mb i n u v * (C.d i u * C.d i v)) ≤ C.hh i n u v := by
    unfold hh
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e1 : (1 + 4 / (C.I i : ℝ)) ^ 2 ≤ 2 := by
      have : 4 / (C.I i : ℝ) ≤ 1 / 25 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      nlinarith [show 0 ≤ 4 / (C.I i : ℝ) by positivity]
    have e2 : (0:ℝ) ≤ 1 / (C.I i : ℝ) := by positivity
    nlinarith [mul_pos hm (mul_pos pu pv)]
  unfold gw
  refine le_trans ?_ hhh
  rw [mul_div_assoc', div_le_div_iff₀ hKpos (by positivity)]
  have h5 : 40 * (C.I i : ℝ) * C.mb i n u v * ((C.cs i).H ^ 2 * 3 ^ C.I i) ≤
      40 * (C.I i : ℝ) * spMax C.hRL C.p C.sp i * ((C.cs i).H ^ 2 * 3 ^ C.I i) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmle (by positivity)) (by positivity)
  have hK' : 40 * (C.I i : ℝ) * C.mb i n u v * (C.cs i).H ^ 2 * 3 ^ C.I i ≤ C.p.Kc i := by
    have e : 40 * (C.I i : ℝ) * spMax C.hRL C.p C.sp i * ((C.cs i).H ^ 2 * 3 ^ C.I i) =
      40 * (C.p.I i : ℝ) * spMax C.hRL C.p C.sp i * (cst C.hRL C.p i).H ^ 2 * 3 ^ C.p.I i := by
      simp only [ACtx.I, ACtx.cs]; ring
    linarith
  have hDp : 0 < C.d i u * C.d i v := mul_pos pu pv
  nlinarith [mul_le_mul_of_nonneg_left hLD (show (0:ℝ) ≤ 20 * C.I i * C.mb i n u v by positivity)]

lemma h1_le (H : C.Hyp) {i n : ℕ} {u v : ℕ × ℕ} (h : C.el i n u v) :
    C.h1 i n u v ≤ C.hh i n u v * (1 + 1 / (10 * (C.I i : ℝ))) := by
  have hg := C.gw_pos H (C.ad_vld h.1).1
  have hgl := C.gw_le H h
  have hI : (100:ℝ) ≤ C.I i := by exact_mod_cast C.I_ge H i
  unfold h1 L1
  have := Nat.ceil_lt_add_one (div_nonneg (C.hh_pos H h).le hg.le)
  have e : (⌈C.hh i n u v / C.gw i u⌉₊ : ℝ) * C.gw i u ≤ C.hh i n u v + C.gw i u := by
    have := mul_le_mul_of_nonneg_right this.le hg.le
    rw [add_mul, div_mul_cancel₀ _ hg.ne', one_mul] at this; exact this
  have : C.gw i u ≤ C.hh i n u v / (10 * C.I i) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  calc _ ≤ C.hh i n u v + C.gw i u := e
    _ ≤ C.hh i n u v + C.hh i n u v / (10 * C.I i) := by linarith
    _ = _ := by ring

/-- edges of a bucket are at most `(I+2) V` (matching) -/
lemma card_Ebk (H : C.Hyp) (i n β : ℕ) :
    (C.Ebk i n β).card ≤ (C.I i + 2) * (C.cs i).V := by
  have hinj : Set.InjOn (fun e : (ℕ × ℕ) × (ℕ × ℕ) => e.1) (C.Ebk i n β : Set _) := by
    intro e he e' he' h
    simp only [Ebk, Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at he he'
    simp only at h
    have hw := C.matching H (h ▸ he.2.1.2.1.1) he'.2.1.2.1.1 (by rw [h] at he; rw [he.2.2, he'.2.2])
    exact Prod.ext h hw
  rw [← Finset.card_image_of_injOn hinj]
  refine le_trans (Finset.card_le_card (t := C.win i n) ?_) ?_
  · intro u hu
    simp only [Finset.mem_image, Ebk, Finset.mem_filter, Finset.mem_product] at hu
    obtain ⟨e, ⟨⟨h1, -⟩, -⟩, rfl⟩ := hu; exact h1
  · unfold win
    calc _ ≤ ∑ k ∈ Finset.Icc (n - (C.I i + 1)) n,
          ((Finset.range (C.nO i k)).image (fun a => (k, a))).card := Finset.card_biUnion_le
      _ ≤ ∑ k ∈ Finset.Icc (n - (C.I i + 1)) n, (C.cs i).V :=
          Finset.sum_le_sum (fun k _ => Finset.card_image_le.trans (by simpa using C.nO_le H i k))
      _ = (Finset.Icc (n - (C.I i + 1)) n).card * (C.cs i).V := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (C.I i + 2) * (C.cs i).V := Nat.mul_le_mul_right _ (by rw [Nat.card_Icc]; omega)

/-- **Lemmas 5.2 + 5.5 (first selection)**: at every integer `s ∈ D_n` with
`G_n(s) ≥ 1 - 1/I`, some piece of a primary edge of the bucket of `s` has colour `≡ s`. -/
lemma first_sel (H : C.Hyp) {i n : ℕ} (hP : C.Prim i n) (s : ℤ) (hs1 : (3:ℝ) ^ n ≤ s)
    (hs2 : (s : ℝ) < 3 ^ (n+1)) (hG : 1 - 1 / (C.I i : ℝ) ≤ Gd C.hRL C.p C.b i n s) :
    ∃ U W r, C.pe i n U W ∧ r < C.R1 i n U W ∧
      Kl (C.st i U).lo (C.h1 i n U W) r (C.st i W) ≤ s ∧
      (s : ℝ) ≤ Kr (C.st i U).lo (C.h1 i n U W) r (C.st i W) ∧
      C.col1 i n (C.eb i U W) (U, W, r) ≡ s [ZMOD C.mb i n U W] := by
  set β := C.bk i s
  have hspos : (0:ℝ) < s := lt_of_lt_of_le (by positivity) hs1
  have hβ : β ∈ C.bset i n := (C.bset_spec H i n).2 _ hspos (annulus_eq hs1 hs2)
  have hOK : C.OK (i, n, C.bidx i n β) := by
    unfold OK nsup; simp only; have := C.bidx_lt H hβ; dsimp only [ACtx.cs] at *; omega
  set m := C.mβ i n β
  have hm : 0 < m := (C.prm_prime H hOK).pos
  have hmlb : (primeLB C.hRL C.p i : ℝ) ≤ m := by exact_mod_cast C.prm_lb H hOK
  have hI : (100:ℝ) ≤ C.I i := by exact_mod_cast C.I_ge H i
  -- the count
  have hcount : (m : ℝ) ≤ (B2.act (C.lf1 i n) (C.rf1 i n) (C.F1 i n β) s).card := by
    have hc := count_ge (C.Ebk i n β) (fun u _ => (C.st i u).lo) (fun u _ => (C.st i u).hi)
      (C.h1 i n) (fun _ w => (C.st i w).lo) (fun _ w => (C.st i w).hi)
      (fun e he => C.h1_pos H (Finset.mem_filter.1 he).2.1.2.1) s
    have e1 : (fun i' : Idx => Kl (C.st i i'.1).lo (C.h1 i n i'.1 i'.2.1) i'.2.2
        ⟨(C.st i i'.2.1).lo, 0, 0⟩) = C.lf1 i n := by funext; simp [lf1, Kl]
    have e2 : (fun i' : Idx => Kr (C.st i i'.1).lo (C.h1 i n i'.1 i'.2.1) i'.2.2
        ⟨0, (C.st i i'.2.1).hi, 0⟩) = C.rf1 i n := by funext; simp [rf1, Kr]
    rw [e1, e2] at hc
    refine le_trans ?_ hc
    -- per-edge lower bound
    have hper : ∀ e ∈ C.Ebk i n β, (m : ℝ) * ((1 + 1 / (C.I i : ℝ)) / (1 - 1 / (C.I i : ℝ))) *
        (C.st i e.1).conv (C.st i e.2) s ≤
        max 0 (min (C.st i e.1).hi (s - (C.st i e.2).lo) - max (C.st i e.1).lo
          (s - (C.st i e.2).hi)) / C.h1 i n e.1 e.2 := by
      intro e he
      have hp := (Finset.mem_filter.1 he).2
      obtain ⟨hu, hv⟩ := C.ad_vld hp.1.2.1.1
      have pu := C.d_pos H hu; have pv := C.d_pos H hv
      have hmb : C.mb i n e.1 e.2 = m := by
        simp only [mb, bobj, m, mβ, hp.2]
      have hh1 := C.h1_le H hp.1.2.1
      have hhp := C.h1_pos H hp.1.2.1
      set X := max 0 (min (C.st i e.1).hi (s - (C.st i e.2).lo) - max (C.st i e.1).lo
          (s - (C.st i e.2).hi))
      have hX : 0 ≤ X := le_max_left _ _
      have hconv : (C.st i e.1).conv (C.st i e.2) s = C.d i e.1 * C.d i e.2 * X := rfl
      rw [hconv, le_div_iff₀ hhp]
      have hm' : (0:ℝ) < m := by exact_mod_cast hm
      set I' : ℝ := (C.I i : ℝ) with hI'
      have hI0 : 0 < I' := by linarith
      set K := (m : ℝ) * (C.d i e.1 * C.d i e.2) * (1 + 4 / I') ^ 2
      have hK0 : 0 < K := by positivity
      have hhh : C.hh i n e.1 e.2 = (1 + 1 / I') / K := by
        simp only [hh, hmb, K]; ring
      have hA : C.h1 i n e.1 e.2 * K ≤ (1 + 1 / I') * (1 + 1 / (10 * I')) := by
        calc C.h1 i n e.1 e.2 * K ≤ C.hh i n e.1 e.2 * (1 + 1 / (10 * I')) * K :=
              mul_le_mul_of_nonneg_right hh1 hK0.le
          _ = (1 + 1 / I') * (1 + 1 / (10 * I')) := by rw [hhh]; field_simp
      have hB : (m : ℝ) * (C.d i e.1 * C.d i e.2) * C.h1 i n e.1 e.2 ≤
          (1 + 1 / I') * (1 + 1 / (10 * I')) / (1 + 4 / I') ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have : C.h1 i n e.1 e.2 * K = (m : ℝ) * (C.d i e.1 * C.d i e.2) * C.h1 i n e.1 e.2 *
          (1 + 4 / I') ^ 2 := by simp only [K]; ring
        linarith
      set u := 1 / I' with hu
      have hu0 : 0 < u := by positivity
      have hu1 : u ≤ 1 / 100 := by
        rw [hu, div_le_div_iff₀ hI0 (by norm_num)]; linarith
      have e10 : 1 / (10 * I') = u / 10 := by rw [hu]; ring
      have e4 : 4 / I' = 4 * u := by rw [hu]; ring
      rw [e10, e4] at hB
      have hpoly : (1 + u) * ((1 + u) * (1 + u / 10)) ≤ (1 + 4 * u) ^ 2 * (1 - u) := by
        nlinarith [mul_pos hu0 hu0, mul_pos (mul_pos hu0 hu0) hu0]
      have h1u : 0 < 1 - u := by linarith
      have hC : (1 + u) / (1 - u) * ((1 + u) * (1 + u / 10) / (1 + 4 * u) ^ 2) ≤ 1 := by
        rw [div_mul_div_comm, div_le_one (by positivity)]; linarith
      have hD : 0 ≤ (1 + u) / (1 - u) := by positivity
      calc (m : ℝ) * ((1 + u) / (1 - u)) * (C.d i e.1 * C.d i e.2 * X) * C.h1 i n e.1 e.2
          = X * ((1 + u) / (1 - u)) * ((m : ℝ) * (C.d i e.1 * C.d i e.2) * C.h1 i n e.1 e.2) := by
            ring
        _ ≤ X * ((1 + u) / (1 - u)) * ((1 + u) * (1 + u / 10) / (1 + 4 * u) ^ 2) :=
            mul_le_mul_of_nonneg_left hB (mul_nonneg hX hD)
        _ ≤ X * 1 := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hC hX
        _ = X := mul_one X
    -- sum
    have hsum := Finset.sum_le_sum (fun e he => sub_le_sub_right (hper e he) 2)
    refine le_trans ?_ hsum
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hGd := le_trans hG (C.Gd_le H hP s)
    have hcard : ((C.Ebk i n β).card : ℝ) ≤ (C.I i + 2) * (C.cs i).V := by
      exact_mod_cast C.card_Ebk H i n β
    simp only [Finset.sum_const, nsmul_eq_mul]
    set u' := 1 / (C.I i : ℝ)
    have hu0 : 0 < u' := by positivity
    have hu1 : u' ≤ 1 / 100 := by
      simp only [u']; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h1u : 0 < 1 - u' := by linarith
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have hA : (m : ℝ) * (1 + u') ≤ m * ((1 + u') / (1 - u')) *
        ∑ e ∈ C.Ebk i n β, (C.st i e.1).conv (C.st i e.2) s := by
      have : (1 + u') = ((1 + u') / (1 - u')) * (1 - u') := by field_simp
      calc (m : ℝ) * (1 + u') = m * ((1 + u') / (1 - u')) * (1 - u') := by rw [mul_assoc, ← this]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          simpa [u'] using hGd
    have hB : 2 * ((C.I i : ℝ) + 2) * (C.cs i).V ≤ m * u' := by
      have hlb : (primeLB C.hRL C.p i : ℝ) = 10 * ((C.I i : ℝ) + 2) ^ 2 * ((C.cs i).V + 1) := by
        simp only [primeLB]; push_cast; ring
      rw [hlb] at hmlb
      have hV : (0:ℝ) ≤ (C.cs i).V := Nat.cast_nonneg _
      have : (m : ℝ) * u' = m / C.I i := by simp only [u']; ring
      rw [this, le_div_iff₀ (by positivity)]
      nlinarith
    nlinarith
  -- colouring
  have hcolp := (B2.interval_coloring (C.lf1 i n) (C.rf1 i n) m hm (C.F1 i n β)).choose_spec
  have hsm : (s % m).toNat < m := by
    have h0 : (0:ℤ) ≤ s % m := Int.emod_nonneg _ (by exact_mod_cast hm.ne')
    have h1 : s % m < m := Int.emod_lt_of_pos _ (by exact_mod_cast hm)
    omega
  obtain ⟨a, ha, hca⟩ := hcolp s (by exact_mod_cast hcount) ⟨(s % m).toNat, hsm⟩
  simp only [B2.act, Finset.mem_filter] at ha
  obtain ⟨ha1, ha2, ha3⟩ := ha
  simp only [F1, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
    Finset.mem_range] at ha1
  obtain ⟨e, ⟨-, hpe, heb⟩, r, hr, rfl⟩ := ha1
  refine ⟨e.1, e.2, r, hpe, hr, ha2, ha3, ?_⟩
  have hmb : C.mb i n e.1 e.2 = m := by simp only [mb, bobj, m, mβ, heb]
  rw [hmb, heb]
  exact colOf_modEq hm (by rw [hca])

end ACtx
end Asg
end Basis
