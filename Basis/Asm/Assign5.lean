import Basis.Asm.Assign4

/-! # Stage D, part 5: common primes of used pairs (Lemmas 6.9–6.11) -/

namespace Basis
open Classical MeasureTheory

namespace Asg

/-- gcd of products of prime sets -/
lemma gcd_prod (A B : Finset ℕ) (hA : ∀ p ∈ A, p.Prime) (hB : ∀ p ∈ B, p.Prime) :
    Nat.gcd (∏ p ∈ A, p) (∏ p ∈ B, p) = ∏ p ∈ A ∩ B, p := by
  have e1 : ∏ p ∈ A, p = (∏ p ∈ A ∩ B, p) * ∏ p ∈ A \ B, p := by
    rw [mul_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have e2 : ∏ p ∈ B, p = (∏ p ∈ A ∩ B, p) * ∏ p ∈ B \ A, p := by
    rw [Finset.inter_comm, mul_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter B A),
      Finset.sdiff_union_inter]
  have hc : Nat.Coprime (∏ p ∈ A \ B, p) (∏ p ∈ B \ A, p) := by
    refine Nat.Coprime.prod_left (fun p hp => Nat.Coprime.prod_right (fun q hq => ?_))
    rw [Finset.mem_sdiff] at hp hq
    exact (Nat.coprime_primes (hA p hp.1) (hB q hq.1)).2 (by rintro rfl; exact hq.2 hp.1)
  rw [e1, e2, Nat.gcd_mul_left, hc.gcd_eq_one, mul_one]

/-- congruence modulo a product of pairwise coprime moduli -/
lemma modEq_prod (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) {a b : ℤ}
    (h : ∀ p ∈ T, a ≡ b [ZMOD p]) : a ≡ b [ZMOD ((∏ p ∈ T, p : ℕ) : ℤ)] := by
  induction T using Finset.induction_on with
  | empty => simp [Int.ModEq, Int.emod_one]
  | insert q T hq ih =>
    rw [Finset.prod_insert hq]
    have hc : Nat.Coprime q (∏ p ∈ T, p) := Nat.Coprime.prod_right (fun p hp =>
      (Nat.coprime_primes (hT q (Finset.mem_insert_self _ _))
        (hT p (Finset.mem_insert_of_mem hp))).2 (by rintro rfl; exact hq hp))
    have ih' := ih (fun p hp => hT p (Finset.mem_insert_of_mem hp))
      (fun p hp => h p (Finset.mem_insert_of_mem hp))
    have hc' : (q : ℤ).natAbs.Coprime ((∏ p ∈ T, p : ℕ) : ℤ).natAbs := by
      simpa only [Int.natAbs_natCast] using hc
    rw [Nat.cast_mul]
    exact (Int.modEq_and_modEq_iff_modEq_mul hc').1 ⟨h q (Finset.mem_insert_self _ _), ih'⟩

namespace ACtx
variable (C : ACtx)

/-- `X` is the layer-`ℓ` ancestor-or-self of the layer-`c` vertex `u` -/
def Anc (ℓ c : ℕ) (u X : ℕ × ℕ) : Prop :=
  (ℓ = c ∧ X = u) ∨ (c = ℓ + 1 ∧ C.inB ℓ u.1 ∧ X = C.par ℓ u)

lemma src_bucket (H : C.Hyp) {c : ℕ} {u : ℕ × ℕ} {O : Obj} {ρ : Role} (h : C.Src c u O ρ)
    (hj : O.2.2 < (C.cs O.1).Nb) :
    ∃ X Z, C.Anc O.1 c u X ∧ C.ad O.1 X Z ∧
      annulus ((C.st O.1 X).lo + (C.st O.1 Z).lo) = O.2.1 ∧
      O.2.2 = C.bidx O.1 O.2.1 (C.eb O.1 X Z) ∧
      (C.Prim O.1 O.2.1 ∨ (O.1 = c ∧ 1 ≤ c ∧ C.Prim (c - 1) O.2.1)) := by
  rcases h with ⟨n, z, hp, rfl, -⟩ | ⟨n, z, hp, rfl, -⟩ | ⟨n, z, hp, -, rfl, -⟩ |
    ⟨ℓ, n, Z, rfl, hB, hp, rfl, -⟩ | ⟨ℓ, n, Z, rfl, hB, hp, rfl, -⟩ |
    ⟨ℓ, n, y, rfl, hB, hBy, ha, hp, -, rfl, -⟩ | ⟨ℓ, n, y, rfl, hB, hBy, ha, hp, -, rfl, -⟩ |
    ⟨ℓ, n, Z, rfl, hB, hp, -, -, rfl, -⟩
  · exact ⟨u, z, Or.inl ⟨rfl, rfl⟩, hp.2.1.1, C.el_sum_ann H hp.2.1, rfl, Or.inl hp.1⟩
  · refine ⟨u, z, Or.inl ⟨rfl, rfl⟩, C.ad_symm H hp.2.1.1, ?_, ?_, Or.inl hp.1⟩
    · rw [add_comm]; exact C.el_sum_ann H hp.2.1
    · simp only [bobj, C.eb_comm c z u]
  · simp only [sobj] at hj; omega
  · exact ⟨C.par ℓ u, Z, Or.inr ⟨rfl, hB, rfl⟩, hp.2.1.1, C.el_sum_ann H hp.2.1, rfl,
      Or.inl hp.1⟩
  · refine ⟨C.par ℓ u, Z, Or.inr ⟨rfl, hB, rfl⟩, C.ad_symm H hp.2.1.1, ?_, ?_, Or.inl hp.1⟩
    · rw [add_comm]; exact C.el_sum_ann H hp.2.1
    · simp only [bobj, C.eb_comm ℓ Z]
  · exact ⟨u, y, Or.inl ⟨rfl, rfl⟩, ha, C.tc_ann H hB hBy ha hp.2.1, rfl,
      Or.inr ⟨rfl, by omega, by simpa [bobj] using hp.1⟩⟩
  · refine ⟨u, y, Or.inl ⟨rfl, rfl⟩, C.ad_symm H ha, ?_, ?_,
      Or.inr ⟨rfl, by omega, by simpa [bobj] using hp.1⟩⟩
    · rw [add_comm]; exact C.tc_ann H hBy hB ha hp.2.1
    · simp only [bobj, C.eb_comm (ℓ+1) y]
  · simp only [sobj] at hj; omega

lemma src_star (H : C.Hyp) {c : ℕ} {u : ℕ × ℕ} {O : Obj} {ρ : Role} (hf : ¬ C.inB c u.1)
    (h : C.Src c u O ρ) (hj : (C.cs O.1).Nb ≤ O.2.2) :
    ∃ ℓ n U W, O = C.sobj ℓ n U W ∧ C.pe ℓ n U W ∧ ¬ C.inB ℓ W.1 ∧
      ((c = ℓ ∧ u = W) ∨ (c = ℓ + 1 ∧ C.inB ℓ u.1 ∧ C.par ℓ u = U)) := by
  rcases C.tags H hf h with ⟨e1, -, j1, -⟩ | ⟨-, ⟨n, z, hp, hz, rfl, -⟩⟩ | ⟨-, g⟩ |
    ⟨e1, -, -, j1, -⟩ | ⟨-, -, ⟨ℓ, n, Z, rfl, hB, hp, hZ, -, rfl, -⟩⟩
  · rw [e1] at hj; omega
  · exact ⟨c, n, z, u, rfl, hp, hf, Or.inl ⟨rfl, rfl⟩⟩
  · exfalso
    rcases g with ⟨ℓ, n, Z, rfl, hB, hp, rfl, -⟩ | ⟨ℓ, n, Z, rfl, hB, hp, rfl, -⟩
    · have := C.bidx_lt H (C.eb_mem H hp.2.1); simp only [bobj] at hj; omega
    · have := C.bidx_lt H (C.eb_mem H hp.2.1); simp only [bobj] at hj; omega
  · rw [e1] at hj; omega
  · exact ⟨ℓ, n, C.par ℓ u, Z, rfl, hp, hZ, Or.inr ⟨rfl, hB, rfl⟩⟩

/-- **Lemma 6.10** (ancestors of a used pair form an edge) + the sum annulus -/
lemma anc_used (H : C.Hyp) {c c' i n ℓ : ℕ} {u v X Y : ℕ × ℕ} (hU : C.UsedAt c u c' v i n)
    (hX : C.Anc ℓ c u X) (hY : C.Anc ℓ c' v Y) :
    C.ad ℓ X Y ∧ annulus ((C.st ℓ X).lo + (C.st ℓ Y).lo) = n := by
  rcases hU with ⟨hc, hc', hp, -⟩ | ⟨hc, hc', hu, hB, hp, -, -⟩ |
    ⟨hc, hc', hBu, hBv, ha, hp, -⟩ <;> subst c c'
  · rcases hX with ⟨rfl, rfl⟩ | ⟨rfl, hBu, rfl⟩ <;> rcases hY with ⟨h1, rfl⟩ | ⟨h1, hBv, rfl⟩
    · exact ⟨hp.2.1.1, C.el_sum_ann H hp.2.1⟩
    · omega
    · omega
    · refine ⟨hp.2.1.2.2.2.2.2 ℓ rfl hBu hBv, ?_⟩
      rw [← C.child_pair_ann H (C.ad_vld hp.2.1.1).1 (C.ad_vld hp.2.1.1).2 hBu hBv
        (hp.2.1.2.2.2.2.2 ℓ rfl hBu hBv)]
      exact C.el_sum_ann H hp.2.1
  · rcases hX with ⟨rfl, rfl⟩ | ⟨h1, -, rfl⟩ <;> rcases hY with ⟨h2, rfl⟩ | ⟨h2, -, rfl⟩
    · omega
    · omega
    · obtain rfl : ℓ = i := by omega
      exact ⟨hp.2.1.1, C.el_sum_ann H hp.2.1⟩
    · omega
  · rcases hX with ⟨rfl, rfl⟩ | ⟨h1, -, rfl⟩ <;> rcases hY with ⟨h2, rfl⟩ | ⟨h2, -, rfl⟩
    · exact ⟨ha, C.tc_ann H hBu hBv ha hp.2.1⟩
    · omega
    · omega
    · obtain rfl : ℓ = i := by omega
      exact ⟨hp.2.1.1, C.el_sum_ann H hp.2.1⟩

/-- the objects whose primes form the modulus of a used pair -/
def PairObj (c : ℕ) (u : ℕ × ℕ) (c' : ℕ) (v : ℕ × ℕ) (i n : ℕ) (O : Obj) : Prop :=
  (c = i ∧ O = C.bobj i n u v) ∨
  (c = i + 1 ∧ c' = i ∧ (O = C.bobj i n (C.par i u) v ∨ O = C.sobj i n (C.par i u) v)) ∨
  (c = i + 1 ∧ c' = i + 1 ∧ (O = C.bobj i n (C.par i u) (C.par i v) ∨ O = C.bobj c n u v))

lemma usedAt_prim {c c' i n : ℕ} {u v : ℕ × ℕ} (hU : C.UsedAt c u c' v i n) : C.Prim i n := by
  rcases hU with ⟨-, -, hp, -⟩ | ⟨-, -, -, -, hp, -⟩ | ⟨-, -, -, -, -, hp, -⟩ <;> exact hp.1

lemma usedAt_ne (H : C.Hyp) {c c' i n : ℕ} {u v : ℕ × ℕ} (hU : C.UsedAt c u c' v i n) :
    ¬ (c = c' ∧ u = v) := by
  rintro ⟨rfl, rfl⟩
  rcases hU with ⟨-, -, hp, -⟩ | ⟨h1, h2, -⟩ | ⟨-, -, -, -, ha, -⟩
  · exact C.ad_irrefl H hp.2.1.1
  · omega
  · exact C.ad_irrefl H ha

/-- **Lemma 6.11** (⊆): an object prescribing both ends of a used pair is one of its moduli. -/
lemma common_obj (H : C.Hyp) {c c' i n : ℕ} {u v : ℕ × ℕ} {O : Obj}
    (hU : C.UsedAt c u c' v i n) (hfu : ¬ C.inB c u.1) (hfv : ¬ C.inB c' v.1)
    (hO : O ∈ C.objs c u) (hO' : O ∈ C.objs c' v) : C.PairObj c u c' v i n O := by
  obtain ⟨-, -, ρ, hs⟩ := C.mem_objs.1 hO
  obtain ⟨-, -, ρ', hs'⟩ := C.mem_objs.1 hO'
  have hPi := C.usedAt_prim hU
  by_cases hj : O.2.2 < (C.cs O.1).Nb
  · obtain ⟨X, Z1, hX, ha1, hn1, hb1, hp1⟩ := C.src_bucket H hs hj
    obtain ⟨Y, Z2, hY, ha2, hn2, hb2, hp2⟩ := C.src_bucket H hs' hj
    obtain ⟨haXY, hnXY⟩ := C.anc_used H hU hX hY
    have he : C.eb O.1 X Z1 = C.eb O.1 Y Z2 :=
      C.bidx_inj (C.eb_mem' H ha1 hn1) (C.eb_mem' H ha2 hn2) (hb1.symm.trans hb2)
    have hc := C.common H haXY ha1 ha2 he
    have hOn : O.2.1 = n := by
      rw [← hn1, ← hnXY]
      obtain ⟨hXv, hZv⟩ := C.ad_vld ha1
      obtain ⟨-, hYv⟩ := C.ad_vld haXY
      obtain ⟨a1, -⟩ := C.st_good H hXv; obtain ⟨b1, -⟩ := C.st_good H hZv
      obtain ⟨d1, -⟩ := C.st_good H hYv
      have p1 : (0:ℝ) < 3 ^ X.1 := by positivity
      have p2 : (0:ℝ) < 3 ^ Z1.1 := by positivity
      have p3 : (0:ℝ) < 3 ^ Y.1 := by positivity
      exact C.bk_ann H (by linarith) (by linarith) hc
    have hO2 : O = (O.1, n, C.bidx O.1 n (C.eb O.1 X Y)) := by
      rw [← hOn, ← hc, ← hb1]
    rcases hp1 with hp1 | ⟨e1, c1, hp1⟩
    · rw [hOn] at hp1
      have e := C.prim_unique H hp1 hPi
      rw [e] at hX hY hO2
      rcases hU with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, hB, -⟩ | ⟨rfl, rfl, hBu, hBv, -⟩
      · rcases hX with ⟨-, rfl⟩ | ⟨h, -⟩ <;> [skip; omega]
        rcases hY with ⟨-, rfl⟩ | ⟨h, -⟩ <;> [skip; omega]
        exact Or.inl ⟨rfl, hO2⟩
      · rcases hX with ⟨h, -⟩ | ⟨-, -, rfl⟩ <;> [omega; skip]
        rcases hY with ⟨-, rfl⟩ | ⟨h, -⟩ <;> [skip; omega]
        exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl hO2⟩)
      · rcases hX with ⟨h, -⟩ | ⟨-, -, rfl⟩ <;> [omega; skip]
        rcases hY with ⟨h, -⟩ | ⟨-, -, rfl⟩ <;> [omega; skip]
        exact Or.inr (Or.inr ⟨rfl, rfl, Or.inl hO2⟩)
    · rw [hOn] at hp1
      have e := C.prim_unique H hp1 hPi
      rw [e1] at hX hY hO2
      rcases hU with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, hB, -⟩ | ⟨rfl, rfl, hBu, hBv, -⟩
      · omega
      · rcases hY with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
      · rcases hX with ⟨-, rfl⟩ | ⟨h, -⟩ <;> [skip; omega]
        rcases hY with ⟨-, rfl⟩ | ⟨h, -⟩ <;> [skip; omega]
        exact Or.inr (Or.inr ⟨rfl, rfl, Or.inr hO2⟩)
  · push Not at hj
    obtain ⟨ℓ, n1, U1, W1, rfl, hp1, hW1, hx⟩ := C.src_star H hfu hs hj
    obtain ⟨ℓ', n2, U2, W2, e2, hp2, hW2, hy⟩ := C.src_star H hfv hs' hj
    simp only [sobj, Prod.mk.injEq, add_right_inj, add_left_inj] at e2
    obtain ⟨rfl, rfl, e2⟩ := e2
    have e3 : C.eidx ℓ n1 U1 W1 = C.eidx ℓ n1 U2 W2 := by omega
    obtain ⟨rfl, rfl⟩ := C.eidx_inj H hp1.2.1 hp2.2.1 e3
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, hBu, hpu⟩ <;> rcases hy with ⟨h, rfl⟩ | ⟨h, hBv, hpv⟩
    · exact absurd ⟨h.symm, rfl⟩ (C.usedAt_ne H hU)
    · exfalso
      rcases hU with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> omega
    · rcases hU with ⟨h1, h2, -⟩ | ⟨h1, h2, -, -, hp, -⟩ | ⟨h1, h2, -⟩
      · omega
      · have hl : ℓ = i := by omega
        subst hl
        rw [C.el_n_unique H hp1.2.1 (hpu ▸ hp.2.1)]
        exact Or.inr (Or.inl ⟨h1, h, Or.inr (by rw [hpu])⟩)
      · omega
    · exfalso
      rcases hU with ⟨h1, h2, hp, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -, -, -, hp, -⟩
      · subst h1
        have := hp.2.1.2.2.2.2.2 ℓ rfl hBu hBv
        rw [hpu, hpv] at this; exact C.ad_irrefl H this
      · omega
      · have hl : ℓ = i := by omega
        subst hl
        have := hp.2.1.1; rw [hpu, hpv] at this; exact C.ad_irrefl H this

/-- distance facts of a used pair -/
lemma usedAt_near {c c' i n : ℕ} {u v : ℕ × ℕ} (hU : C.UsedAt c u c' v i n) :
    (c = i ∨ c = i + 1) ∧ (c' = i ∨ c' = i + 1) ∧
      (u.1 : ℤ) - v.1 ≤ C.I i ∧ (v.1 : ℤ) - u.1 ≤ C.I i := by
  rcases hU with ⟨rfl, rfl, hp, -⟩ | ⟨rfl, rfl, -, -, hp, -⟩ | ⟨rfl, rfl, -, -, -, hp, -⟩
  · exact ⟨Or.inl rfl, Or.inl rfl, hp.2.1.2.2.2.1, hp.2.1.2.2.2.2.1⟩
  · exact ⟨Or.inr rfl, Or.inl rfl, hp.2.1.2.2.2.1, hp.2.1.2.2.2.2.1⟩
  · exact ⟨Or.inr rfl, Or.inr rfl, hp.2.1.2.2.2.1, hp.2.1.2.2.2.2.1⟩

/-- objects of the two ends of a used pair with equal primes are equal (Lemma 8.2) -/
lemma obj_eq_pair (H : C.Hyp) {c c' i n : ℕ} {u v : ℕ × ℕ} {O O' : Obj}
    (hU : C.UsedAt c u c' v i n) (hO : O ∈ C.objs c u) (hO' : O' ∈ C.objs c' v)
    (he : C.prm O = C.prm O') : O = O' := by
  obtain ⟨-, hk, ρ, hs⟩ := C.mem_objs.1 hO
  obtain ⟨-, hk', ρ', hs'⟩ := C.mem_objs.1 hO'
  obtain ⟨-, h1, h2, h3⟩ := C.src_win H hs
  obtain ⟨-, -, h2', h3'⟩ := C.src_win H hs'
  obtain ⟨g1, g2, g3, g4⟩ := C.usedAt_near hU
  apply C.prm_inj H hk hk' _ _ he <;> simp only [per, ACtx.I, Par.I] at * <;> omega

/-- the primes common to both ends of a used pair -/
lemma prs_common (H : C.Hyp) {c c' i n : ℕ} {u v : ℕ × ℕ} (hU : C.UsedAt c u c' v i n)
    (hfu : ¬ C.inB c u.1) (hfv : ¬ C.inB c' v.1) {q : ℕ} (hq : q ∈ C.prs c u)
    (hq' : q ∈ C.prs c' v) : ∃ O, C.PairObj c u c' v i n O ∧ q = C.prm O := by
  obtain ⟨O, hO, rfl⟩ := Finset.mem_image.1 hq
  obtain ⟨O', hO', e⟩ := Finset.mem_image.1 hq'
  have := C.obj_eq_pair H hU hO hO' e.symm
  subst this
  exact ⟨O, C.common_obj H hU hfu hfv hO hO', rfl⟩

lemma prs_prime (H : C.Hyp) {c : ℕ} {u : ℕ × ℕ} {q : ℕ} (hq : q ∈ C.prs c u) : q.Prime := by
  obtain ⟨O, hO, rfl⟩ := Finset.mem_image.1 hq
  exact C.prm_prime H (C.mem_objs.1 hO).2.1

end ACtx
end Asg
end Basis
