import Basis.Asm.Assign1

/-! # Stage D, part 2: children, primary ranges, objects and their primes (Lemma 8.2) -/

namespace Basis
open Classical MeasureTheory

namespace Asg

lemma pair_inj {a b a' b' M : ℕ} (hb : b < M) (hb' : b' < M) (h : a * M + b = a' * M + b') :
    a = a' ∧ b = b' := by
  have hM : 0 < M := by omega
  have h1 : (a * M + b) / M = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hb, Nat.zero_add]
  have h2 : (a' * M + b') / M = a' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hb', Nat.zero_add]
  have ha : a = a' := by rw [← h1, ← h2, h]
  subst ha; exact ⟨rfl, by omega⟩

lemma mod_window {n n' P : ℕ} (h : n % P = n' % P) (h1 : n < n' + P) (h2 : n' < n + P) : n = n' := by
  have e1 := Nat.div_add_mod n P
  have e2 := Nat.div_add_mod n' P
  rcases lt_trichotomy (n / P) (n' / P) with hq | hq | hq
  · have : P * (n / P) + P ≤ P * (n' / P) := by
      have := Nat.mul_le_mul_left P (Nat.succ_le_of_lt hq); simpa [Nat.mul_succ] using this
    omega
  · rw [hq] at e1; omega
  · have : P * (n' / P) + P ≤ P * (n / P) := by
      have := Nat.mul_le_mul_left P (Nat.succ_le_of_lt hq); simpa [Nat.mul_succ] using this
    omega

namespace ACtx
variable (C : ACtx)

/-! ## monotonicity, overlaps, primary ranges -/

lemma b_le (H : C.Hyp) {i j : ℕ} (h : i ≤ j) : C.b i ≤ C.b j :=
  monotone_nat_of_le_succ (C.b_mono H) h

lemma inB_succ (H : C.Hyp) {c k : ℕ} (h : C.inB c k) : ¬ C.inB (c+1) k := by
  have := H.dh.gap (c+1)
  simp only [inB, Basis.inB, Par.I] at *; omega

lemma inB_pred (H : C.Hyp) {c k : ℕ} (h : C.inB (c+1) k) : ¬ C.inB c k := fun h' =>
  C.inB_succ H h' h

lemma prim_unique (H : C.Hyp) {c c' n : ℕ} (h : C.Prim c n) (h' : C.Prim c' n) : c = c' := by
  by_contra hne
  wlog hlt : c < c' generalizing c c'
  · exact this h' h (Ne.symm hne) (by omega)
  have hb := C.b_le H (show c + 1 ≤ c' by omega)
  simp only [Prim, Basis.Prim, Par.I] at h h'; omega

/-! ## children -/

/-- `u` (layer `ℓ+1`) is a child of `U` (layer `ℓ`) -/
def chd (ℓ : ℕ) (U u : ℕ × ℕ) : Prop := C.vld (ℓ+1) u ∧ C.inB ℓ u.1 ∧ C.par ℓ u = U

/-- sub-step width of a layer-`ℓ` vertex -/
noncomputable def gw (ℓ : ℕ) (U : ℕ × ℕ) : ℝ := ((C.st ℓ U).hi - (C.st ℓ U).lo) / C.p.Kc ℓ

lemma Kc_pos (H : C.Hyp) (ℓ : ℕ) : 0 < C.p.Kc ℓ := H.dh.Kc ℓ

lemma child_facts (H : C.Hyp) {ℓ : ℕ} {u : ℕ × ℕ} (hu : C.vld (ℓ+1) u) (hB : C.inB ℓ u.1) :
    C.vld ℓ (C.par ℓ u) ∧ C.sig ℓ u < C.p.Kc ℓ ∧
    (C.st ℓ (C.par ℓ u)).lo + C.sig ℓ u * C.gw ℓ (C.par ℓ u) ≤ (C.st (ℓ+1) u).lo ∧
    (C.st (ℓ+1) u).hi ≤ (C.st ℓ (C.par ℓ u)).lo + (C.sig ℓ u + 1) * C.gw ℓ (C.par ℓ u) := by
  obtain ⟨e, he⟩ := lay_succ_inp_B C.hRL C.p C.b hB
  have hK := C.Kc_pos H ℓ
  set m := (C.L (ℓ+1)).o.par u.1 ⟨u.2, hu⟩ with hm
  have hm2 : m.1 < C.nO ℓ u.1 * C.p.Kc ℓ := lt_of_lt_of_eq m.2 e
  have hpin : C.pin (ℓ+1) u = m.1 := by
    simp only [pin, dif_pos (show u.2 < C.nO (ℓ+1) u.1 from hu)]; rfl
  have hm3 : m.1 / C.p.Kc ℓ < C.nO ℓ u.1 :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hm2)
  have hv : C.vld ℓ (C.par ℓ u) := by simp only [vld, par, hpin]; exact hm3
  refine ⟨hv, by simp only [sig, hpin]; exact Nat.mod_lt _ hK, ?_⟩
  have hst : C.st ℓ (C.par ℓ u) = (C.L ℓ).o.out u.1 ⟨m.1 / C.p.Kc ℓ, hm3⟩ := by
    rw [C.st_eq hv]; exact congrArg ((C.L ℓ).o.out u.1) (Fin.ext (by simp [par, hpin]))
  obtain ⟨s1, -, s3⟩ := (C.spec H (ℓ+1)).sub u.1 ⟨u.2, hu⟩
  rw [he m] at s1 s3
  rw [C.st_eq hu, gw, hst, show C.sig ℓ u = m.1 % C.p.Kc ℓ by simp only [sig, hpin]]
  simp only [Step.piece] at s1 s3
  have hK' : (0:ℝ) < C.p.Kc ℓ := by exact_mod_cast hK
  constructor
  · calc _ = ((C.L ℓ).o.out u.1 ⟨m.1 / C.p.Kc ℓ, hm3⟩).lo + ((m.1 % C.p.Kc ℓ : ℕ) : ℝ) *
          (((C.L ℓ).o.out u.1 ⟨m.1 / C.p.Kc ℓ, hm3⟩).hi -
            ((C.L ℓ).o.out u.1 ⟨m.1 / C.p.Kc ℓ, hm3⟩).lo) / C.p.Kc ℓ := by ring
      _ ≤ _ := s1
  · refine s3.trans (le_of_eq ?_); push_cast; ring

/-! ## objects and primes -/

/-- chosen finite set of bucket labels of layer `ℓ` in annulus `n` -/
noncomputable def bset (ℓ n : ℕ) : Finset ℕ :=
  if h : ∃ B : Finset ℕ, B.card ≤ (C.cs ℓ).Nb ∧ ∀ s, 0 < s → annulus s = n → C.bk ℓ s ∈ B
  then h.choose else ∅

lemma bset_spec (H : C.Hyp) (ℓ n : ℕ) :
    (C.bset ℓ n).card ≤ (C.cs ℓ).Nb ∧ ∀ s, 0 < s → annulus s = n → C.bk ℓ s ∈ C.bset ℓ n := by
  have h : ∃ B : Finset ℕ, B.card ≤ (C.cs ℓ).Nb ∧ ∀ s, 0 < s → annulus s = n → C.bk ℓ s ∈ B := by
    obtain ⟨B, h1, h2⟩ := (C.spec H ℓ).bkt_count n; exact ⟨B, h1, h2⟩
  simp only [bset, dif_pos h]; exact h.choose_spec

/-- local index of a bucket label -/
noncomputable def bidx (ℓ n β : ℕ) : ℕ := ((C.bset ℓ n).filter (· < β)).card

lemma bidx_lt (H : C.Hyp) {ℓ n β : ℕ} (h : β ∈ C.bset ℓ n) : C.bidx ℓ n β < (C.cs ℓ).Nb := by
  refine lt_of_lt_of_le ?_ (C.bset_spec H ℓ n).1
  exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨β, h, lt_irrefl β⟩)

lemma bidx_inj {ℓ n β β' : ℕ} (h : β ∈ C.bset ℓ n) (h' : β' ∈ C.bset ℓ n)
    (he : C.bidx ℓ n β = C.bidx ℓ n β') : β = β' := by
  by_contra hne
  wlog hlt : β < β' generalizing β β'
  · exact this h' h he.symm (Ne.symm hne) (by omega)
  have : ((C.bset ℓ n).filter (· < β)) ⊂ ((C.bset ℓ n).filter (· < β')) := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun he' => ?_⟩
    · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hlt⟩
    · have : β ∈ (C.bset ℓ n).filter (· < β') := by simp [h, hlt]
      rw [← he'] at this; simp at this
  have := Finset.card_lt_card this
  unfold bidx at he; omega

lemma eb_mem (H : C.Hyp) {ℓ n : ℕ} {u v : ℕ × ℕ} (h : C.el ℓ n u v) :
    C.eb ℓ u v ∈ C.bset ℓ n := by
  obtain ⟨hu, hv⟩ := C.ad_vld h.1
  obtain ⟨a1, -⟩ := C.st_good H hu; obtain ⟨b1, -⟩ := C.st_good H hv
  have p1 : (0:ℝ) < 3 ^ u.1 := by positivity
  have p2 : (0:ℝ) < 3 ^ v.1 := by positivity
  exact (C.bset_spec H ℓ n).2 _ (by linarith) (C.el_sum_ann H h)

/-- local index of a primary edge (within its sum annulus) -/
noncomputable def eidx (ℓ n : ℕ) (u v : ℕ × ℕ) : ℕ :=
  ((n - u.1) * (C.cs ℓ).V + u.2) * ((C.I ℓ + 2) * (C.cs ℓ).V) + ((n - v.1) * (C.cs ℓ).V + v.2)

lemma eidx_aux (H : C.Hyp) {ℓ n : ℕ} {u : ℕ × ℕ} (hu : C.vld ℓ u) (h1 : u.1 ≤ n)
    (h2 : n ≤ u.1 + C.I ℓ + 1) : (n - u.1) * (C.cs ℓ).V + u.2 < (C.I ℓ + 2) * (C.cs ℓ).V := by
  have hv : u.2 < (C.cs ℓ).V := lt_of_lt_of_le hu (C.nO_le H ℓ u.1)
  have : (n - u.1) * (C.cs ℓ).V + (C.cs ℓ).V ≤ (C.I ℓ + 2) * (C.cs ℓ).V := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  omega

lemma eidx_lt (H : C.Hyp) {ℓ n : ℕ} {u v : ℕ × ℕ} (h : C.el ℓ n u v) :
    C.eidx ℓ n u v < Eb C.hRL C.p ℓ := by
  obtain ⟨hu, hv⟩ := C.ad_vld h.1
  obtain ⟨a1, a2, a3, a4⟩ := C.el_ann H h
  have e1 := C.eidx_aux H hu a1 a3
  have e2 := C.eidx_aux H hv a2 a4
  unfold eidx Eb
  set M := (C.I ℓ + 2) * (C.cs ℓ).V
  have : ((n - u.1) * (C.cs ℓ).V + u.2) * M + M ≤ M * M := by
    rw [← Nat.succ_mul, Nat.mul_comm M M]; exact Nat.mul_le_mul_right _ e1
  show _ < ((C.p.I ℓ + 2) * (C.cs ℓ).V) ^ 2
  rw [sq]; change _ < M * M; omega

lemma eidx_inj (H : C.Hyp) {ℓ n : ℕ} {u v u' v' : ℕ × ℕ} (h : C.el ℓ n u v) (h' : C.el ℓ n u' v')
    (he : C.eidx ℓ n u v = C.eidx ℓ n u' v') : u = u' ∧ v = v' := by
  obtain ⟨hu, hv⟩ := C.ad_vld h.1
  obtain ⟨hu', hv'⟩ := C.ad_vld h'.1
  obtain ⟨a1, a2, a3, a4⟩ := C.el_ann H h
  obtain ⟨b1, b2, b3, b4⟩ := C.el_ann H h'
  have hV : ∀ {w : ℕ × ℕ}, C.vld ℓ w → w.2 < (C.cs ℓ).V := fun hw =>
    lt_of_lt_of_le hw (C.nO_le H ℓ _)
  obtain ⟨e1, e2⟩ := pair_inj (C.eidx_aux H hv a2 a4) (C.eidx_aux H hv' b2 b4) he
  obtain ⟨f1, f2⟩ := pair_inj (hV hu) (hV hu') e1
  obtain ⟨g1, g2⟩ := pair_inj (hV hv) (hV hv') e2
  exact ⟨Prod.ext (by omega) f2, Prod.ext (by omega) g2⟩

/-- objects: (supply layer, sum annulus, supply index) -/
abbrev Obj := ℕ × ℕ × ℕ

/-- the prime of an object -/
noncomputable def prm (O : Obj) : ℕ := C.sp O.1 (O.2.1 % per C.p O.1) O.2.2

/-- bucket object of the edge `(u,v)` of layer `ℓ` in sum annulus `n` -/
noncomputable def bobj (ℓ n : ℕ) (u v : ℕ × ℕ) : Obj := (ℓ, n, C.bidx ℓ n (C.eb ℓ u v))
/-- star object of the primary edge `(u,v)` of layer `ℓ` (prime from supply `ℓ+1`) -/
noncomputable def sobj (ℓ n : ℕ) (u v : ℕ × ℕ) : Obj :=
  (ℓ + 1, n, (C.cs (ℓ+1)).Nb + C.eidx ℓ n u v)

/-- objects in range of the supply -/
def OK (O : Obj) : Prop := O.2.2 < nsup C.hRL C.p O.1

lemma per_pos (ℓ : ℕ) : 0 < per C.p ℓ := by unfold per; omega

lemma prm_prime (H : C.Hyp) {O : Obj} (h : C.OK O) : (C.prm O).Prime :=
  H.rq.prime _ _ _ (Nat.mod_lt _ (C.per_pos _)) h

lemma prm_lb (H : C.Hyp) {O : Obj} (h : C.OK O) : primeLB C.hRL C.p O.1 ≤ C.prm O :=
  H.rq.lb _ _ _ (Nat.mod_lt _ (C.per_pos _)) h

lemma prm_le (H : C.Hyp) {O : Obj} (h : C.OK O) : C.prm O ≤ spMax C.hRL C.p C.sp O.1 := by
  unfold prm spMax
  exact Finset.le_sup (f := fun q => C.sp O.1 q.1 q.2) (b := (O.2.1 % per C.p O.1, O.2.2))
    (Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ (C.per_pos _)), Finset.mem_range.2 h⟩)

/-- **Lemma 8.2 (period)**: equal primes of objects with close annuli ⇒ equal objects. -/
lemma prm_inj (H : C.Hyp) {O O' : Obj} (h : C.OK O) (h' : C.OK O')
    (hn1 : O.2.1 < O'.2.1 + per C.p O.1) (hn2 : O'.2.1 < O.2.1 + per C.p O.1)
    (he : C.prm O = C.prm O') : O = O' := by
  obtain ⟨e1, e2, e3⟩ := H.rq.inj _ _ _ _ _ _ (Nat.mod_lt _ (C.per_pos _)) h
    (Nat.mod_lt _ (C.per_pos _)) h' he
  obtain ⟨l, n, j⟩ := O
  obtain ⟨l', n', j'⟩ := O'
  simp only at e1 e2 e3 hn1 hn2
  subst e1 e3
  rw [mod_window e2 hn1 hn2]

lemma bobj_OK (H : C.Hyp) {ℓ n : ℕ} {u v : ℕ × ℕ} (h : C.el ℓ n u v) : C.OK (C.bobj ℓ n u v) := by
  unfold OK bobj nsup; simp only
  have := C.bidx_lt H (C.eb_mem H h); dsimp only [ACtx.cs] at *; omega

lemma sobj_OK (H : C.Hyp) {ℓ n : ℕ} {u v : ℕ × ℕ} (h : C.el ℓ n u v) : C.OK (C.sobj ℓ n u v) := by
  unfold OK sobj nsup; simp only [Nat.add_sub_cancel]
  have := C.eidx_lt H h; dsimp only [ACtx.cs] at *; omega

end ACtx
end Asg
end Basis
