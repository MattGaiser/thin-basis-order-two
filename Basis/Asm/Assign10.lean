import Basis.Asm.Assign9

/-! # Stage D, part 10: second selection (Lemmas 6.3, 6.6) and the pointwise demand (6.7) -/

namespace Basis
open Classical MeasureTheory

namespace Asg

/-- overlap length `|[a.lo, a.hi] ∩ (s - [b.lo, b.hi])|` -/
noncomputable def ovl (a b : Step) (s : ℝ) : ℝ := max 0 (min a.hi (s - b.lo) - max a.lo (s - b.hi))

lemma ovl_nonneg (a b : Step) (s : ℝ) : 0 ≤ ovl a b s := le_max_left _ _

lemma ovl_pos {a b : Step} {s : ℝ} (h : ovl a b s ≠ 0) : a.lo + b.lo < s ∧ s < a.hi + b.hi := by
  by_contra hc
  rw [not_and_or, not_lt, not_lt] at hc
  apply h; unfold ovl
  apply max_eq_left
  rcases hc with hc | hc
  · have := min_le_right a.hi (s - b.lo); have := le_max_left a.lo (s - b.hi); linarith
  · have := min_le_left a.hi (s - b.lo); have := le_max_right a.lo (s - b.hi); linarith

lemma ratio_aux {I : ℝ} (hI : 100 ≤ I) : 1 + 1 / (5 * I) ≤ (1 + 1 / (2 * I)) / (1 + 1 / (4 * I)) := by
  have h0 : 0 < I := by linarith
  rw [le_div_iff₀ (by positivity)]
  have e : (1 + 1 / (5 * I)) * (1 + 1 / (4 * I)) = 1 + 9 / (20 * I) + 1 / (20 * I * I) := by
    field_simp; ring
  have e2 : 1 + 1 / (2 * I) = 1 + 10 / (20 * I) := by field_simp; ring
  rw [e, e2]
  have : 1 / (20 * I * I) ≤ 1 / (20 * I) := by
    apply one_div_le_one_div_of_le (by positivity); nlinarith
  have : 9 / (20 * I) + 1 / (20 * I) = 10 / (20 * I) := by ring
  linarith

namespace ACtx
variable (C : ACtx)

/-- children pairs `𝒫(J)` (two-child case) -/
noncomputable def grpT (ℓ n : ℕ) (U Z : ℕ × ℕ) (r : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (C.win (ℓ+1) n ×ˢ C.win (ℓ+1) n).filter (fun e => C.chd ℓ U e.1 ∧ C.run ℓ n U Z e.1 = r ∧
    C.chd ℓ Z e.2 ∧ C.ad (ℓ+1) e.1 e.2)

/-- `F_J` (two-child case) -/
noncomputable def Ftc (ℓ n : ℕ) (U Z : ℕ × ℕ) (r : ℕ) (s : ℝ) : ℝ :=
  ∑ e ∈ C.grpT ℓ n U Z r, C.tt (ℓ+1) e.1 * C.tt (ℓ+1) e.2 * ovl (C.st (ℓ+1) e.1) (C.st (ℓ+1) e.2) s
/-- `F_J` (star case) -/
noncomputable def Fst (ℓ n : ℕ) (U Z : ℕ × ℕ) (r : ℕ) (s : ℝ) : ℝ :=
  ∑ x ∈ C.grp3 ℓ n U Z r, C.tt (ℓ+1) x * C.tt ℓ Z * ovl (C.st (ℓ+1) x) (C.st ℓ Z) s
noncomputable def FJ (ℓ n : ℕ) (U Z : ℕ × ℕ) (r : ℕ) (s : ℝ) : ℝ :=
  if C.inB ℓ Z.1 then C.Ftc ℓ n U Z r s else C.Fst ℓ n U Z r s

/-- `s` is not in the exceptional set `T'_n` (Lemma 6.2) -/
def GoodJ (i n : ℕ) (s : ℝ) : Prop :=
  ∀ U W r, C.pe i n U W → C.inB i U.1 → r < C.R1 i n U W →
    Kl (C.st i U).lo (C.h1 i n U W) r (C.st i W) ≤ s →
    s ≤ Kr (C.st i U).lo (C.h1 i n U W) r (C.st i W) →
    1 + 1 / (2 * (C.I i : ℝ)) ≤ C.mb i n U W * C.FJ i n U W r s

lemma card_children (H : C.Hyp) {ℓ : ℕ} {U : ℕ × ℕ} (T : Finset (ℕ × ℕ))
    (hT : ∀ x ∈ T, C.chd ℓ U x) : T.card ≤ (C.cs (ℓ+1)).V := by
  have : T ⊆ (Finset.range (C.nO (ℓ+1) U.1)).image (fun a => (U.1, a)) := by
    intro x hx
    obtain ⟨hv, -, hp⟩ := hT x hx
    have h1 : x.1 = U.1 := by rw [← hp]; rfl
    simp only [Finset.mem_image, Finset.mem_range]
    exact ⟨x.2, by rw [← h1]; exact hv, Prod.ext h1.symm rfl⟩
  exact (Finset.card_le_card this).trans (Finset.card_image_le.trans
    (by rw [Finset.card_range]; exact C.nO_le H _ _))

/-- the final count of Lemma 6.6 -/
lemma count66 (H : C.Hyp) {i : ℕ} {q : ℕ} (hq : (primeLB C.hRL C.p (i+1) : ℝ) ≤ q)
    {Fm card : ℝ} (hF : 1 + 1 / (2 * (C.I i : ℝ)) ≤ Fm) (hc : card ≤ (C.cs (i+1)).V) :
    (q : ℝ) ≤ q * Fm / (1 + 1 / (4 * (C.I i : ℝ))) - 2 * card := by
  have hI : (100:ℝ) ≤ C.I i := by exact_mod_cast C.I_ge H i
  have hq0 : (0:ℝ) ≤ q := le_trans (Nat.cast_nonneg _) hq
  have h4 : (0:ℝ) < 1 + 1 / (4 * (C.I i : ℝ)) := by positivity
  have hr := ratio_aux hI
  have hlb : (primeLB C.hRL C.p (i+1) : ℝ) = 10 * ((C.I i : ℝ) + 3) ^ 2 * ((C.cs (i+1)).V + 1) := by
    simp only [primeLB, C.I_succ]; push_cast; ring
  rw [hlb] at hq
  have hV : (0:ℝ) ≤ (C.cs (i+1)).V := Nat.cast_nonneg _
  have hA : (q : ℝ) * (1 + 1 / (5 * (C.I i : ℝ))) ≤ q * Fm / (1 + 1 / (4 * (C.I i : ℝ))) := by
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hq0
    exact hr.trans (div_le_div_of_nonneg_right hF h4.le)
  have hB : 2 * ((C.cs (i+1)).V : ℝ) ≤ q * (1 / (5 * (C.I i : ℝ))) := by
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    nlinarith
  nlinarith

/-- **Lemma 6.6, two-child case** -/
lemma second_tc (H : C.Hyp) {i n : ℕ} {U W : ℕ × ℕ} (hp : C.pe i n U W) {r : ℕ} (s : ℤ)
    (hs1 : (3:ℝ) ^ n ≤ s) (hs2 : (s : ℝ) < 3 ^ (n+1))
    (hF : 1 + 1 / (2 * (C.I i : ℝ)) ≤ C.mb i n U W * C.Ftc i n U W r s) :
    ∃ x y r', C.chd i U x ∧ C.run i n U W x = r ∧ C.chd i W y ∧ C.ad (i+1) x y ∧
      r' < C.R2t i n U W x y ∧
      Kl (C.st (i+1) x).lo (C.h2t i n U W x y) r' (C.st (i+1) y) ≤ s ∧
      (s : ℝ) ≤ Kr (C.st (i+1) x).lo (C.h2t i n U W x y) r' (C.st (i+1) y) ∧
      C.col2 i n U W r (C.eb (i+1) x y) (x, y, r') ≡ s [ZMOD C.mβ (i+1) n (C.eb (i+1) x y)] := by
  set β := C.bk (i+1) s
  have hspos : (0:ℝ) < s := lt_of_lt_of_le (by positivity) hs1
  have hβ : β ∈ C.bset (i+1) n := (C.bset_spec H (i+1) n).2 _ hspos (annulus_eq hs1 hs2)
  have hOK : C.OK (i+1, n, C.bidx (i+1) n β) := by
    unfold OK nsup; simp only; have := C.bidx_lt H hβ; dsimp only [ACtx.cs] at *; omega
  set q := C.mβ (i+1) n β
  have hq : 0 < q := (C.prm_prime H hOK).pos
  have hqlb : (primeLB C.hRL C.p (i+1) : ℝ) ≤ q := by exact_mod_cast C.prm_lb H hOK
  have hm : (0:ℝ) < C.mb i n U W := by exact_mod_cast C.mb_pos H hp.2.1
  set P := C.grp2 i n U W r β
  have hPm : ∀ e ∈ P, C.vld (i+1) e.1 ∧ C.vld (i+1) e.2 ∧ C.eb (i+1) e.1 e.2 = β := by
    intro e he
    simp only [P, grp2, Finset.mem_filter] at he
    exact ⟨(C.ad_vld he.2.2.2.2.1).1, (C.ad_vld he.2.2.2.2.1).2, he.2.2.2.2.2⟩
  have hH2 : ∀ e ∈ P, 0 < C.h2t i n U W e.1 e.2 := fun e he =>
    h2_pos (C.mb_pos H hp.2.1) (by rw [(hPm e he).2.2]; exact hq) (C.tt_pos H (hPm e he).1)
      (C.tt_pos H (hPm e he).2.1)
  have hcount : (q : ℝ) ≤ (B2.act (C.lf2 i n U W) (C.rf2 i n U W) (C.F2 i n U W r β) s).card := by
    have hc := count_ge P (fun x _ => (C.st (i+1) x).lo) (fun x _ => (C.st (i+1) x).hi)
      (C.h2t i n U W) (fun _ y => (C.st (i+1) y).lo) (fun _ y => (C.st (i+1) y).hi) hH2 s
    have e1 : (fun i' : Idx => Kl (C.st (i+1) i'.1).lo (C.h2t i n U W i'.1 i'.2.1) i'.2.2
        ⟨(C.st (i+1) i'.2.1).lo, 0, 0⟩) = C.lf2 i n U W := by funext; simp [lf2, Kl]
    have e2 : (fun i' : Idx => Kr (C.st (i+1) i'.1).lo (C.h2t i n U W i'.1 i'.2.1) i'.2.2
        ⟨0, (C.st (i+1) i'.2.1).hi, 0⟩) = C.rf2 i n U W := by funext; simp [rf2, Kr]
    rw [e1, e2] at hc
    refine le_trans ?_ hc
    have hper : ∀ e ∈ P, (C.mb i n U W : ℝ) * q / (1 + 1 / (4 * (C.I i : ℝ))) *
        (C.tt (i+1) e.1 * C.tt (i+1) e.2 * ovl (C.st (i+1) e.1) (C.st (i+1) e.2) s) =
        max 0 (min (C.st (i+1) e.1).hi (s - (C.st (i+1) e.2).lo) -
          max (C.st (i+1) e.1).lo (s - (C.st (i+1) e.2).hi)) / C.h2t i n U W e.1 e.2 := by
      intro e he
      have ht1 := C.tt_pos H (hPm e he).1
      have ht2 := C.tt_pos H (hPm e he).2.1
      have hI : (0:ℝ) < C.I i := by exact_mod_cast (show 0 < C.I i by have := C.I_ge H i; omega)
      simp only [h2t, h2, (hPm e he).2.2, ovl]
      have : (0:ℝ) < q := by exact_mod_cast hq
      field_simp
      simp only [q]; ring
    have hsum := Finset.sum_le_sum (fun e he => (sub_le_sub_right (le_of_eq (hper e he)) 2))
    refine le_trans ?_ hsum
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, nsmul_eq_mul]
    -- `F_J(s)` is the sum over the group of the bucket of `s` (Lemma 6.3)
    have hFle : C.Ftc i n U W r s ≤ ∑ e ∈ P, C.tt (i+1) e.1 * C.tt (i+1) e.2 *
        ovl (C.st (i+1) e.1) (C.st (i+1) e.2) s := by
      unfold Ftc
      rw [← Finset.sum_filter_add_sum_filter_not (C.grpT i n U W r)
        (fun e => C.eb (i+1) e.1 e.2 = β)]
      have h0 : ∑ e ∈ (C.grpT i n U W r).filter (fun e => ¬ C.eb (i+1) e.1 e.2 = β),
          C.tt (i+1) e.1 * C.tt (i+1) e.2 * ovl (C.st (i+1) e.1) (C.st (i+1) e.2) s = 0 := by
        refine Finset.sum_eq_zero (fun e he => ?_)
        simp only [Finset.mem_filter, grpT] at he
        by_contra hne
        have hov : ovl (C.st (i+1) e.1) (C.st (i+1) e.2) s ≠ 0 := fun h => hne (by rw [h, mul_zero])
        obtain ⟨b1, b2⟩ := ovl_pos hov
        exact he.2 (C.bk_edge H he.1.2.2.2.2 b1.le b2.le).symm
      rw [h0, add_zero]
      apply le_of_eq; apply Finset.sum_congr _ (fun _ _ => rfl)
      ext e; simp only [Finset.mem_filter, grpT, grp2, P, and_assoc]
    have hcard : (P.card : ℝ) ≤ (C.cs (i+1)).V := by
      have hinj : Set.InjOn (fun e : (ℕ × ℕ) × (ℕ × ℕ) => e.1) (P : Set _) := by
        intro e he e' he' h
        simp only [P, grp2, Finset.coe_filter, Set.mem_setOf_eq] at he he'
        simp only at h
        exact Prod.ext h (C.matching H (h ▸ he.2.2.2.2.1) he'.2.2.2.2.1
          (by rw [← h, he.2.2.2.2.2, ← he'.2.2.2.2.2, h]))
      rw [← Finset.card_image_of_injOn hinj]
      exact_mod_cast C.card_children H _ (fun x hx => by
        simp only [Finset.mem_image, P, grp2, Finset.mem_filter] at hx
        obtain ⟨e, he, rfl⟩ := hx; exact he.2.1)
    have := C.count66 H hqlb (Fm := C.mb i n U W * C.Ftc i n U W r s) hF hcard
    have hmF : (C.mb i n U W : ℝ) * q / (1 + 1 / (4 * (C.I i : ℝ))) * C.Ftc i n U W r s ≤
        (C.mb i n U W : ℝ) * q / (1 + 1 / (4 * (C.I i : ℝ))) *
          ∑ e ∈ P, C.tt (i+1) e.1 * C.tt (i+1) e.2 * ovl (C.st (i+1) e.1) (C.st (i+1) e.2) s :=
      mul_le_mul_of_nonneg_left hFle (by positivity)
    have e3 : (C.mb i n U W : ℝ) * q / (1 + 1 / (4 * (C.I i : ℝ))) * C.Ftc i n U W r s =
        q * (C.mb i n U W * C.Ftc i n U W r s) / (1 + 1 / (4 * (C.I i : ℝ))) := by ring
    linarith
  -- colouring
  have hcolp := (B2.interval_coloring (C.lf2 i n U W) (C.rf2 i n U W) q hq
    (C.F2 i n U W r β)).choose_spec
  have hsm : (s % q).toNat < q := by
    have h0 : (0:ℤ) ≤ s % q := Int.emod_nonneg _ (by exact_mod_cast hq.ne')
    have h1 : s % q < q := Int.emod_lt_of_pos _ (by exact_mod_cast hq)
    omega
  obtain ⟨a, ha, hca⟩ := hcolp s (by exact_mod_cast hcount) ⟨(s % q).toNat, hsm⟩
  simp only [B2.act, Finset.mem_filter] at ha
  obtain ⟨ha1, ha2, ha3⟩ := ha
  simp only [F2, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at ha1
  obtain ⟨e, he, r', hr', rfl⟩ := ha1
  have he' := he
  simp only [grp2, Finset.mem_filter] at he'
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := he'
  refine ⟨e.1, e.2, r', h1, h2, h3, h4, hr', ha2, ha3, ?_⟩
  rw [h5]
  exact colOf_modEq hq (by rw [hca])

/-- **Lemma 6.6, star case** -/
lemma second_st (H : C.Hyp) {i n : ℕ} {U W : ℕ × ℕ} (hp : C.pe i n U W) {r : ℕ} (s : ℤ)
    (hF : 1 + 1 / (2 * (C.I i : ℝ)) ≤ C.mb i n U W * C.Fst i n U W r s) :
    ∃ x r', C.chd i U x ∧ C.run i n U W x = r ∧ r' < C.R2s i n U W x ∧
      Kl (C.st (i+1) x).lo (C.h2s i n U W x) r' (C.st i W) ≤ s ∧
      (s : ℝ) ≤ Kr (C.st (i+1) x).lo (C.h2s i n U W x) r' (C.st i W) ∧
      C.col3 i n U W r (x, W, r') ≡ s [ZMOD C.prm (C.sobj i n U W)] := by
  have hOK := C.sobj_OK H hp.2.1
  set q := C.prm (C.sobj i n U W)
  have hq : 0 < q := (C.prm_prime H hOK).pos
  have hqlb : (primeLB C.hRL C.p (i+1) : ℝ) ≤ q := by
    have := C.prm_lb H hOK; simp only [sobj] at this; exact_mod_cast this
  have hW := (C.ad_vld hp.2.1.1).2
  set G := C.grp3 i n U W r
  have hGm : ∀ x ∈ G, C.vld (i+1) x := fun x hx => (Finset.mem_filter.1 hx).2.1.1
  set P := G.image (fun x => (x, W))
  have hH2 : ∀ e ∈ P, 0 < C.h2s i n U W e.1 := by
    intro e he; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
    exact h2_pos (C.mb_pos H hp.2.1) hq (C.tt_pos H (hGm x hx)) (C.tt_pos H hW)
  have hF3 : C.F3 i n U W r = P.biUnion (fun e => (Finset.range
      ⌊((C.st (i+1) e.1).hi - (C.st (i+1) e.1).lo) / C.h2s i n U W e.1⌋₊).image
        (fun r' => (e.1, e.2, r'))) := by
    simp only [F3, P, Finset.image_biUnion]; rfl
  have hcount : (q : ℝ) ≤ (B2.act (C.lf3 i n U W) (C.rf3 i n U W) (C.F3 i n U W r) s).card := by
    have hc := count_ge P (fun x _ => (C.st (i+1) x).lo) (fun x _ => (C.st (i+1) x).hi)
      (fun x _ => C.h2s i n U W x) (fun _ _ => (C.st i W).lo) (fun _ _ => (C.st i W).hi) hH2 s
    have e1 : (fun i' : Idx => Kl (C.st (i+1) i'.1).lo (C.h2s i n U W i'.1) i'.2.2
        ⟨(C.st i W).lo, 0, 0⟩) = C.lf3 i n U W := by funext; simp [lf3, Kl]
    have e2 : (fun i' : Idx => Kr (C.st (i+1) i'.1).lo (C.h2s i n U W i'.1) i'.2.2
        ⟨0, (C.st i W).hi, 0⟩) = C.rf3 i n U W := by funext; simp [rf3, Kr]
    rw [e1, e2, ← hF3] at hc
    refine le_trans ?_ hc
    rw [Finset.sum_image (fun x _ y _ h => by simpa using h)]
    have hper : ∀ x ∈ G, (C.mb i n U W : ℝ) * q / (1 + 1 / (4 * (C.I i : ℝ))) *
        (C.tt (i+1) x * C.tt i W * ovl (C.st (i+1) x) (C.st i W) s) =
        max 0 (min (C.st (i+1) x).hi (s - (C.st i W).lo) -
          max (C.st (i+1) x).lo (s - (C.st i W).hi)) / C.h2s i n U W x := by
      intro x hx
      have ht1 := C.tt_pos H (hGm x hx)
      have ht2 := C.tt_pos H hW
      have hI : (0:ℝ) < C.I i := by exact_mod_cast (show 0 < C.I i by have := C.I_ge H i; omega)
      have hm : (0:ℝ) < C.mb i n U W := by exact_mod_cast C.mb_pos H hp.2.1
      simp only [h2s, h2, ovl]
      have : (0:ℝ) < q := by exact_mod_cast hq
      field_simp
      simp only [q]; ring
    have hsum := Finset.sum_le_sum (fun x hx => (sub_le_sub_right (le_of_eq (hper x hx)) 2))
    refine le_trans ?_ hsum
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hcard : (G.card : ℝ) ≤ (C.cs (i+1)).V := by
      exact_mod_cast C.card_children H G (fun x hx => (Finset.mem_filter.1 hx).2.1)
    have := C.count66 H hqlb (Fm := C.mb i n U W * C.Fst i n U W r s) hF hcard
    have e3 : (C.mb i n U W : ℝ) * q / (1 + 1 / (4 * (C.I i : ℝ))) * C.Fst i n U W r s =
        q * (C.mb i n U W * C.Fst i n U W r s) / (1 + 1 / (4 * (C.I i : ℝ))) := by ring
    have hFs : C.Fst i n U W r s =
        ∑ x ∈ G, C.tt (i+1) x * C.tt i W * ovl (C.st (i+1) x) (C.st i W) s := rfl
    rw [hFs] at this e3
    linarith
  have hcolp := (B2.interval_coloring (C.lf3 i n U W) (C.rf3 i n U W) q hq
    (C.F3 i n U W r)).choose_spec
  have hsm : (s % q).toNat < q := by
    have h0 : (0:ℤ) ≤ s % q := Int.emod_nonneg _ (by exact_mod_cast hq.ne')
    have h1 : s % q < q := Int.emod_lt_of_pos _ (by exact_mod_cast hq)
    omega
  obtain ⟨a, ha, hca⟩ := hcolp s (by exact_mod_cast hcount) ⟨(s % q).toNat, hsm⟩
  simp only [B2.act, Finset.mem_filter] at ha
  obtain ⟨ha1, ha2, ha3⟩ := ha
  simp only [F3, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at ha1
  obtain ⟨x, hx, r', hr', rfl⟩ := ha1
  have hx' := (Finset.mem_filter.1 hx).2
  exact ⟨x, r', hx'.1, hx'.2, hr', ha2, ha3, colOf_modEq hq (by rw [hca])⟩

/-- **Pointwise Lemma 6.7**: every integer `s ∈ D_n` with `G_n(s) ≥ 1 - 1/I` outside `T'_n`
is demanded. -/
lemma demand_pt (H : C.Hyp) {i n : ℕ} (hP : C.Prim i n) (s : ℤ) (hs1 : (3:ℝ) ^ n ≤ s)
    (hs2 : (s : ℝ) < 3 ^ (n+1)) (hG : 1 - 1 / (C.I i : ℝ) ≤ Gd C.hRL C.p C.b i n s)
    (hJ : C.GoodJ i n s) : ∃ x y α β, C.S.Demand s x y α β := by
  obtain ⟨U, W, r, hp, hr, hK1, hK2, hcol⟩ := C.first_sel H hP s hs1 hs2 hG
  by_cases hBU : C.inB i U.1
  · have hF := hJ U W r hp hBU hr hK1 hK2
    by_cases hBW : C.inB i W.1
    · simp only [FJ, if_pos hBW] at hF
      obtain ⟨x, y, r', hx, hrx, hy, ha, hr', h1, h2, h3⟩ := C.second_tc H hp s hs1 hs2 hF
      subst hrx
      exact C.demand_c H hp hx.2.1 hy.2.1 hx.2.2 hy.2.2 ha hr hr' s h1 h2 hcol h3
    · simp only [FJ, if_neg hBW] at hF
      obtain ⟨x, r', hx, hrx, hr', h1, h2, h3⟩ := C.second_st H hp s hF
      subst hrx
      exact C.demand_b H hp hBU hBW hx.1 hx.2.1 hx.2.2 hr hr' s h1 h2 hcol h3
  · exact C.demand_a H hp hBU hr s hK1 hK2 hcol

end ACtx
end Asg
end Basis
