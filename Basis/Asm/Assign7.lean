import Basis.Asm.Assign6

/-! # Stage D, part 7: Lemma 6.7 — demands from selected pieces (cases: final, star, two-child) -/

namespace Basis
open Classical MeasureTheory

namespace Asg

lemma Role.val_pcs {a h : ℝ} {R : ℕ} {col : ℕ → ℤ} (hh : 0 < h) {r : ℕ} (hr : r < R) {z : ℝ}
    (h1 : a + r * h < z) (h2 : z < a + (r + 1) * h) : (Role.pcs a h R col).val z = col r := by
  have hfl : ⌊(z - a) / h⌋₊ = r := by
    rw [Nat.floor_eq_iff (div_nonneg (by nlinarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]) hh.le)]
    constructor
    · rw [le_div_iff₀ hh]; linarith
    · rw [div_lt_iff₀ hh]; linarith
  have hz : a < z := by nlinarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  simp only [Role.val, hfl]; rw [if_pos ⟨hz, hr⟩]

lemma Role.mem_bp {a h : ℝ} {R : ℕ} {col : ℕ → ℤ} {r : ℕ} (hr : r ≤ R) :
    a + r * h ∈ (Role.pcs a h R col).bp := by
  exact Finset.mem_image.2 ⟨r, Finset.mem_range.2 (Nat.lt_succ_of_le hr), rfl⟩

lemma colOf_modEq {S : Finset Idx} {lf rf : Idx → ℝ} {m : ℕ} (hm : 0 < m) {i : Idx} {s : ℤ}
    (h : ((B2.interval_coloring lf rf m hm S).choose i : ℕ) = (s % m).toNat) :
    colOf S lf rf m i ≡ s [ZMOD m] := by
  simp only [colOf, dif_pos hm]
  rw [h, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hm.ne'))]
  exact Int.mod_modEq _ _

namespace ACtx
variable (C : ACtx)

lemma tt_pos (H : C.Hyp) {c : ℕ} {u : ℕ × ℕ} (hu : C.vld c u) : 0 < C.tt c u := by
  unfold tt; have := C.d_pos H hu; have := C.I_ge H c; positivity

lemma tt_ge (H : C.Hyp) {c : ℕ} {u : ℕ × ℕ} (hu : C.vld c u) :
    (1 + 4 / (C.I c : ℝ)) * C.d c u ≤ C.tt c u := by
  unfold tt; have := C.d_pos H hu; have := C.I_ge H c
  have : (4 : ℝ) / C.I c ≤ 8 / C.I c := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  nlinarith

lemma tt_ge' (H : C.Hyp) {c : ℕ} {u : ℕ × ℕ} (hu : C.vld (c+1) u) :
    (1 + 4 / (C.I c : ℝ)) * C.d (c+1) u ≤ C.tt (c+1) u := by
  unfold tt; have := C.d_pos H hu; have := C.I_ge H c
  have e : (C.I (c+1) : ℝ) = C.I c + 1 := by rw [C.I_succ]; push_cast; ring
  have hI : (100:ℝ) ≤ C.I c := by exact_mod_cast C.I_ge H c
  have : (4 : ℝ) / C.I c ≤ 8 / (C.I c + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  rw [e]; nlinarith

lemma mb_pos (H : C.Hyp) {c n : ℕ} {u v : ℕ × ℕ} (h : C.el c n u v) : 0 < C.mb c n u v :=
  (C.prm_prime H (C.bobj_OK H h)).pos

lemma gw_pos (H : C.Hyp) {ℓ : ℕ} {U : ℕ × ℕ} (hU : C.vld ℓ U) : 0 < C.gw ℓ U := by
  obtain ⟨-, h, -⟩ := C.st_good H hU
  unfold gw; exact div_pos (by linarith) (by exact_mod_cast C.Kc_pos H ℓ)

lemma hh_pos (H : C.Hyp) {c n : ℕ} {u v : ℕ × ℕ} (h : C.el c n u v) : 0 < C.hh c n u v := by
  obtain ⟨hu, hv⟩ := C.ad_vld h.1
  have := C.d_pos H hu; have := C.d_pos H hv; have := C.I_ge H c
  have : (0:ℝ) < C.mb c n u v := by exact_mod_cast C.mb_pos H h
  unfold hh; positivity

lemma h1_ge (H : C.Hyp) {c n : ℕ} {u v : ℕ × ℕ} (h : C.el c n u v) : C.hh c n u v ≤ C.h1 c n u v := by
  have hg := C.gw_pos H (C.ad_vld h.1).1
  unfold h1 L1
  have := Nat.le_ceil (C.hh c n u v / C.gw c u)
  rw [div_le_iff₀ hg] at this; exact this

lemma h1_pos (H : C.Hyp) {c n : ℕ} {u v : ℕ × ℕ} (h : C.el c n u v) : 0 < C.h1 c n u v :=
  lt_of_lt_of_le (C.hh_pos H h) (C.h1_ge H h)

lemma R1_le (H : C.Hyp) {c n : ℕ} {u v : ℕ × ℕ} (h : C.el c n u v) :
    (C.st c u).lo + C.R1 c n u v * C.h1 c n u v ≤ (C.st c u).hi := by
  have hp := C.h1_pos H h
  have := Nat.floor_le (div_nonneg (sub_nonneg.2 (C.st_good H (C.ad_vld h.1).1).2.1.le) hp.le)
  unfold R1
  rw [le_div_iff₀ hp] at this; linarith

/-- the first piece is long enough (`|J| ≥ h > 1/(m t t)`) -/
lemma h1_len (H : C.Hyp) {c n : ℕ} {u v : ℕ × ℕ} (h : C.el c n u v) {c' : ℕ}
    (htu : (1 + 4 / (C.I c : ℝ)) * C.d c u ≤ C.tt c u)
    (htv : (1 + 4 / (C.I c : ℝ)) * C.d c v ≤ C.tt c' v) :
    1 / ((C.mb c n u v : ℝ) * C.tt c u * C.tt c' v) < C.h1 c n u v := by
  obtain ⟨hu, hv⟩ := C.ad_vld h.1
  have du := C.d_pos H hu; have dv := C.d_pos H hv
  have hI : (0:ℝ) < C.I c := by exact_mod_cast (show 0 < C.I c by have := C.I_ge H c; omega)
  have hm : (0:ℝ) < C.mb c n u v := by exact_mod_cast C.mb_pos H h
  refine lt_of_lt_of_le ?_ (C.h1_ge H h)
  unfold hh
  have a1 : 0 < (1 + 4 / (C.I c : ℝ)) * C.d c u := by positivity
  have a2 : 0 < (1 + 4 / (C.I c : ℝ)) * C.d c v := by positivity
  have t2 : 0 < C.tt c' v := lt_of_lt_of_le a2 htv
  calc 1 / ((C.mb c n u v : ℝ) * C.tt c u * C.tt c' v)
      ≤ 1 / ((C.mb c n u v : ℝ) * ((1 + 4 / (C.I c : ℝ)) * C.d c u) *
          ((1 + 4 / (C.I c : ℝ)) * C.d c v)) := by
        apply one_div_le_one_div_of_le (mul_pos (mul_pos hm a1) a2)
        exact mul_le_mul (mul_le_mul_of_nonneg_left htu hm.le) htv a2.le
          (mul_pos hm (lt_of_lt_of_le a1 htu)).le
    _ < _ := by
        rw [div_lt_div_iff_of_pos_right (by positivity)]
        have : (0:ℝ) < 1 / C.I c := by positivity
        linarith

/-! ## the three cases of Lemma 6.7 -/

/-- case (a): the left end `U` of the primary edge is final -/
lemma demand_a (H : C.Hyp) {i n : ℕ} {U W : ℕ × ℕ} (hp : C.pe i n U W) (hfU : ¬ C.inB i U.1)
    {r : ℕ} (hr : r < C.R1 i n U W) (s : ℤ)
    (hK1 : Kl (C.st i U).lo (C.h1 i n U W) r (C.st i W) ≤ s)
    (hK2 : (s : ℝ) ≤ Kr (C.st i U).lo (C.h1 i n U W) r (C.st i W))
    (hcol : C.col1 i n (C.eb i U W) (U, W, r) ≡ s [ZMOD C.mb i n U W]) :
    ∃ x y α β, C.S.Demand s x y α β := by
  obtain ⟨hU, hW⟩ := C.ad_vld hp.2.1.1
  have hfW : ¬ C.inB i W.1 := by
    rcases hp.2.2 with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact absurd h1 hfU
    · exact fun h => hfU (h1.2 h)
  have hUsed : C.UsedAt i U i W i n := Or.inl ⟨rfl, rfl, hp, hfU⟩
  have hS1 : C.Src i U (C.bobj i n U W) (Role.pcs (C.st i U).lo (C.h1 i n U W) (C.R1 i n U W)
      (fun r => C.col1 i n (C.eb i U W) (U, W, r))) := Or.inl ⟨n, W, hp, rfl, rfl⟩
  have hS2 : C.Src i W (C.bobj i n U W) Role.zero := Or.inr (Or.inl ⟨n, U, hp, rfl, rfl⟩)
  have hh := C.h1_pos H hp.2.1
  have hR := C.R1_le H hp.2.1
  have hrR : (r : ℝ) + 1 ≤ C.R1 i n U W := by exact_mod_cast hr
  set a := (C.st i U).lo
  set h := C.h1 i n U W
  have e1 : a + (r + 1 : ℕ) * h ≤ (C.st i U).hi := by push_cast; nlinarith
  have hO := C.mem_objs_of H hS1
  refine ⟨_, _, a + r * h, a + ((r + 1 : ℕ) : ℝ) * h, C.demand_of H hUsed hU hfU hW hfW s ?_ ?_ e1
    ?_ ?_ ?_ ?_ {C.mb i n U W} ?_ ?_ ?_ ?_⟩
  · push_cast; nlinarith
  · nlinarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  · unfold Kr at hK2; linarith
  · unfold Kl at hK1; push_cast; linarith
  · exact C.mem_bps_of i U hO (by rw [C.role_eq H hfU hS1]; exact Role.mem_bp hr.le)
      (by nlinarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]) (by nlinarith)
  · exact C.mem_bps_of i U hO (by rw [C.role_eq H hfU hS1]; exact Role.mem_bp hr)
      (by push_cast; nlinarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]) e1
  · intro q hq; rw [Finset.mem_singleton] at hq; subst hq
    exact Finset.mem_inter.2 ⟨Finset.mem_image.2 ⟨_, hO, rfl⟩,
      Finset.mem_image.2 ⟨_, C.mem_objs_of H hS2, rfl⟩⟩
  · rw [Finset.prod_singleton]; push_cast
    have := C.h1_len H hp.2.1 (C.tt_ge H hU) (C.tt_ge H hW); simp only [h] at *; linarith
  · intro O hO' z hz1 hz2
    rcases hO' with ⟨-, rfl⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [C.rv_eq H hfU hS1, Role.val_pcs hh hr hz1 (by push_cast at hz2; exact hz2)]
      exact hcol
    · omega
    · omega
  · intro O hO' z
    rcases hO' with ⟨-, rfl⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [C.rv_eq H hfW hS2]; rfl
    · omega
    · omega

lemma h2_pos {I m q : ℕ} {tx ty : ℝ} (hm : 0 < m) (hq : 0 < q) (htx : 0 < tx) (hty : 0 < ty) :
    0 < h2 I m q tx ty := by
  unfold h2; have : (0:ℝ) < m := by exact_mod_cast hm
  have : (0:ℝ) < q := by exact_mod_cast hq
  have : (0:ℝ) ≤ 1 / (4 * (I : ℝ)) := by positivity
  apply div_pos (by linarith); positivity

lemma h2_len {I m q : ℕ} {tx ty : ℝ} (hI : 0 < I) (hm : 0 < m) (hq : 0 < q) (htx : 0 < tx)
    (hty : 0 < ty) : 1 / (((m * q : ℕ) : ℝ) * tx * ty) < h2 I m q tx ty := by
  unfold h2; push_cast
  have : (0:ℝ) < m := by exact_mod_cast hm
  have : (0:ℝ) < q := by exact_mod_cast hq
  have : (0:ℝ) < 1 / (4 * (I : ℝ)) := by
    have : (0:ℝ) < I := by exact_mod_cast hI
    positivity
  rw [div_lt_div_iff_of_pos_right (by positivity)]; linarith

lemma floor_le_aux {lo hi h : ℝ} (hlh : lo ≤ hi) (hh : 0 < h) :
    lo + (⌊(hi - lo) / h⌋₊ : ℕ) * h ≤ hi := by
  have := Nat.floor_le (div_nonneg (sub_nonneg.2 hlh) hh.le)
  rw [le_div_iff₀ hh] at this; linarith

lemma pair_Q0 {A B : Finset ℕ} {m q : ℕ} (hmq : m ≠ q) (hm : m ∈ A ∩ B) (hq : q ∈ A ∩ B) :
    ({m, q} : Finset ℕ) ⊆ A ∩ B ∧ (∏ x ∈ ({m, q} : Finset ℕ), x) = m * q := by
  refine ⟨fun x hx => ?_, Finset.prod_pair hmq⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> assumption

/-- generic second-level demand: pieces `[a + r h, a + (r+1) h]` of `x`, two objects -/
lemma demand_two (H : C.Hyp) {c c' i n : ℕ} {u v : ℕ × ℕ} (hU : C.UsedAt c u c' v i n)
    (hu : C.vld c u) (hfu : ¬ C.inB c u.1) (hv : C.vld c' v) (hfv : ¬ C.inB c' v.1)
    {O1 O2 : Obj} {ρ1 : Role} {h : ℝ} {R r : ℕ} {col : ℕ → ℤ}
    (hS1 : C.Src c u O1 ρ1) (hS2 : C.Src c u O2 (Role.pcs (C.st c u).lo h R col))
    (hT1 : C.Src c' v O1 Role.zero) (hT2 : C.Src c' v O2 Role.zero)
    (hne : O1.1 ≠ O2.1) (hPO : ∀ O, C.PairObj c u c' v i n O → O = O1 ∨ O = O2)
    (hh : 0 < h) (hR : (C.st c u).lo + R * h ≤ (C.st c u).hi) (hr : r < R)
    (hlen : 1 / (((C.prm O1 * C.prm O2 : ℕ) : ℝ) * C.tt c u * C.tt c' v) < h) (s : ℤ)
    (hK1 : Kl (C.st c u).lo h r (C.st c' v) ≤ s) (hK2 : (s : ℝ) ≤ Kr (C.st c u).lo h r (C.st c' v))
    (hc1 : ∀ z, ρ1.val z ≡ s [ZMOD C.prm O1]) (hc2 : col r ≡ s [ZMOD C.prm O2]) :
    ∃ x y α β, C.S.Demand s x y α β := by
  have hrR : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr
  set a := (C.st c u).lo
  have e1 : a + (r + 1 : ℕ) * h ≤ (C.st c u).hi := by push_cast; nlinarith
  have hO1 := C.mem_objs_of H hS1
  have hO2 := C.mem_objs_of H hS2
  have hmq : C.prm O1 ≠ C.prm O2 := fun e => hne (by
    have := H.rq.inj _ _ _ _ _ _ (Nat.mod_lt _ (C.per_pos _)) (C.mem_objs.1 hO1).2.1
      (Nat.mod_lt _ (C.per_pos _)) (C.mem_objs.1 hO2).2.1 e
    exact this.1)
  obtain ⟨hQ, hpr⟩ := pair_Q0 hmq
    (Finset.mem_inter.2 ⟨Finset.mem_image.2 ⟨_, hO1, rfl⟩,
      Finset.mem_image.2 ⟨_, C.mem_objs_of H hT1, rfl⟩⟩)
    (Finset.mem_inter.2 ⟨Finset.mem_image.2 ⟨_, hO2, rfl⟩,
      Finset.mem_image.2 ⟨_, C.mem_objs_of H hT2, rfl⟩⟩)
  refine ⟨_, _, a + r * h, a + ((r + 1 : ℕ) : ℝ) * h, C.demand_of H hU hu hfu hv hfv s ?_ ?_ e1
    ?_ ?_ ?_ ?_ {C.prm O1, C.prm O2} hQ ?_ ?_ ?_⟩
  · push_cast; nlinarith
  · nlinarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  · unfold Kr at hK2; linarith
  · unfold Kl at hK1; push_cast; linarith
  · exact C.mem_bps_of c u hO2 (by rw [C.role_eq H hfu hS2]; exact Role.mem_bp hr.le)
      (by nlinarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]) (by nlinarith)
  · exact C.mem_bps_of c u hO2 (by rw [C.role_eq H hfu hS2]; exact Role.mem_bp hr)
      (by push_cast; nlinarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]) e1
  · rw [hpr]; convert hlen using 1; push_cast; ring
  · intro O hO' z hz1 hz2
    rcases hPO O hO' with rfl | rfl
    · rw [C.rv_eq H hfu hS1]; exact hc1 z
    · rw [C.rv_eq H hfu hS2, Role.val_pcs hh hr hz1 (by push_cast at hz2; exact hz2)]; exact hc2
  · intro O hO' z
    rcases hPO O hO' with rfl | rfl
    · rw [C.rv_eq H hfv hT1]; rfl
    · rw [C.rv_eq H hfv hT2]; rfl

/-- case (b): star (`U` refined, `W` final); `x` a child of `U` in the piece `r` -/
lemma demand_b (H : C.Hyp) {i n : ℕ} {U W x : ℕ × ℕ} (hp : C.pe i n U W) (hBU : C.inB i U.1)
    (hfW : ¬ C.inB i W.1) (hx : C.vld (i+1) x) (hBx : C.inB i x.1) (hpx : C.par i x = U)
    (hr : C.run i n U W x < C.R1 i n U W) {r' : ℕ} (hr' : r' < C.R2s i n U W x) (s : ℤ)
    (hK1 : Kl (C.st (i+1) x).lo (C.h2s i n U W x) r' (C.st i W) ≤ s)
    (hK2 : (s : ℝ) ≤ Kr (C.st (i+1) x).lo (C.h2s i n U W x) r' (C.st i W))
    (hcol1 : C.col1 i n (C.eb i U W) (U, W, C.run i n U W x) ≡ s [ZMOD C.mb i n U W])
    (hcol3 : C.col3 i n U W (C.run i n U W x) (x, W, r') ≡ s [ZMOD C.prm (C.sobj i n U W)]) :
    ∃ x y α β, C.S.Demand s x y α β := by
  subst hpx
  have hW := (C.ad_vld hp.2.1.1).2
  have hfx : ¬ C.inB (i+1) x.1 := C.inB_succ H hBx
  have hUsed : C.UsedAt (i+1) x i W i n := Or.inr (Or.inl ⟨rfl, rfl, hx, hBx, hp, hfW, hr⟩)
  have hS1 : C.Src (i+1) x (C.bobj i n (C.par i x) W) (Role.cst (C.inh i n (C.par i x) W x)) :=
    Or.inr (Or.inr (Or.inr (Or.inl ⟨i, n, W, rfl, hBx, hp, rfl, rfl⟩)))
  have hS2 : C.Src (i+1) x (C.sobj i n (C.par i x) W) (Role.pcs (C.st (i+1) x).lo
      (C.h2s i n (C.par i x) W x) (C.R2s i n (C.par i x) W x)
      (fun r => C.col3 i n (C.par i x) W (C.run i n (C.par i x) W x) (x, W, r))) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, n, W, rfl, hBx, hp, hfW, hr, rfl,
      rfl⟩))))))
  have hT1 : C.Src i W (C.bobj i n (C.par i x) W) Role.zero :=
    Or.inr (Or.inl ⟨n, C.par i x, hp, rfl, rfl⟩)
  have hT2 : C.Src i W (C.sobj i n (C.par i x) W) Role.zero :=
    Or.inr (Or.inr (Or.inl ⟨n, C.par i x, hp, hBU, rfl, rfl⟩))
  have hm := C.mb_pos H hp.2.1
  have hq := (C.prm_prime H (C.sobj_OK H hp.2.1)).pos
  have htx := C.tt_pos H hx
  have htW := C.tt_pos H hW
  have hh : 0 < C.h2s i n (C.par i x) W x := h2_pos hm hq htx htW
  refine C.demand_two H hUsed hx hfx hW hfW hS1 hS2 hT1 hT2 (by simp [bobj, sobj])
    (fun O hO => ?_) hh (floor_le_aux (C.st_good H hx).2.1.le hh) hr' ?_ s hK1 hK2
    (fun z => ?_) hcol3
  · rcases hO with ⟨h1, -⟩ | ⟨-, -, h | h⟩ | ⟨-, h1, -⟩
    · omega
    · exact Or.inl h
    · exact Or.inr h
    · omega
  · exact h2_len (by have := C.I_ge H i; omega) hm hq htx htW
  · simp only [Role.val, inh, if_pos hr]; exact hcol1

/-- case (c): two-child (`U`, `W` refined); `x` child of `U` in piece `r`, `y` child of `W` -/
lemma demand_c (H : C.Hyp) {i n : ℕ} {U W x y : ℕ × ℕ} (hp : C.pe i n U W) (hBx : C.inB i x.1)
    (hBy : C.inB i y.1) (hpx : C.par i x = U) (hpy : C.par i y = W) (ha : C.ad (i+1) x y)
    (hr : C.run i n U W x < C.R1 i n U W) {r' : ℕ} (hr' : r' < C.R2t i n U W x y) (s : ℤ)
    (hK1 : Kl (C.st (i+1) x).lo (C.h2t i n U W x y) r' (C.st (i+1) y) ≤ s)
    (hK2 : (s : ℝ) ≤ Kr (C.st (i+1) x).lo (C.h2t i n U W x y) r' (C.st (i+1) y))
    (hcol1 : C.col1 i n (C.eb i U W) (U, W, C.run i n U W x) ≡ s [ZMOD C.mb i n U W])
    (hcol2 : C.col2 i n U W (C.run i n U W x) (C.eb (i+1) x y) (x, y, r') ≡ s
      [ZMOD C.mβ (i+1) n (C.eb (i+1) x y)]) :
    ∃ x y α β, C.S.Demand s x y α β := by
  subst hpx hpy
  obtain ⟨hx, hy⟩ := C.ad_vld ha
  have hfx : ¬ C.inB (i+1) x.1 := C.inB_succ H hBx
  have hfy : ¬ C.inB (i+1) y.1 := C.inB_succ H hBy
  have hUsed : C.UsedAt (i+1) x (i+1) y i n := Or.inr (Or.inr ⟨rfl, rfl, hBx, hBy, ha, hp, hr⟩)
  have hS1 : C.Src (i+1) x (C.bobj i n (C.par i x) (C.par i y))
      (Role.cst (C.inh i n (C.par i x) (C.par i y) x)) :=
    Or.inr (Or.inr (Or.inr (Or.inl ⟨i, n, C.par i y, rfl, hBx, hp, rfl, rfl⟩)))
  have hS2 : C.Src (i+1) x (C.bobj (i+1) n x y) (Role.pcs (C.st (i+1) x).lo
      (C.h2t i n (C.par i x) (C.par i y) x y) (C.R2t i n (C.par i x) (C.par i y) x y)
      (fun r => C.col2 i n (C.par i x) (C.par i y) (C.run i n (C.par i x) (C.par i y) x)
        (C.eb (i+1) x y) (x, y, r))) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, n, y, rfl, hBx, hBy, ha, hp, hr, rfl,
      rfl⟩)))))
  have hT1 : C.Src (i+1) y (C.bobj i n (C.par i x) (C.par i y)) Role.zero :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, n, C.par i x, rfl, hBy, hp, rfl, rfl⟩))))
  have hT2 : C.Src (i+1) y (C.bobj (i+1) n x y) Role.zero :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, n, x, rfl, hBy, hBx, ha, hp, hr,
      rfl, rfl⟩))))))
  have hm := C.mb_pos H hp.2.1
  have hq := (C.prm_prime H (C.bobj_OK' H ha (C.tc_ann H hBx hBy ha hp.2.1))).pos
  have htx := C.tt_pos H hx
  have hty := C.tt_pos H hy
  have hh : 0 < C.h2t i n (C.par i x) (C.par i y) x y := h2_pos hm hq htx hty
  refine C.demand_two H hUsed hx hfx hy hfy hS1 hS2 hT1 hT2 (by simp [bobj])
    (fun O hO => ?_) hh (floor_le_aux (C.st_good H hx).2.1.le hh) hr' ?_ s hK1 hK2
    (fun z => ?_) hcol2
  · rcases hO with ⟨h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, -, h | h⟩
    · omega
    · omega
    · exact Or.inl h
    · exact Or.inr h
  · exact h2_len (by have := C.I_ge H i; omega) hm hq htx hty
  · simp only [Role.val, inh, if_pos hr]; exact hcol1

end ACtx
end Asg
end Basis
