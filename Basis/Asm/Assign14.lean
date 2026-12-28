import Basis.Asm.Assign13

/-! # Stage D, part 14: sub-steps, children sets, and the RL errors of layer `i+1` (flattened) -/

namespace Basis
open Classical MeasureTheory

namespace Asg

lemma sum_fin_filter {n : ℕ} (P : Fin n → Prop) (P' : ℕ → Prop) (hP : ∀ x : Fin n, P x ↔ P' x.val)
    (g : ℕ → ℝ) : ∑ x ∈ Finset.univ.filter P, g x = ∑ j ∈ (Finset.range n).filter P', g j := by
  rw [Finset.sum_filter, Finset.sum_filter]
  rw [← Fin.sum_univ_eq_sum_range (fun j => if P' j then g j else 0) n]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [hP x]

lemma sum_fin_univ {n : ℕ} (F : Fin n → ℝ) :
    ∑ x : Fin n, F x = ∑ j ∈ Finset.range n, (if h : j < n then F ⟨j, h⟩ else 0) := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < n then F ⟨j, h⟩ else 0) n]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [dif_pos x.2]

lemma sum_range_mul (A K : ℕ) (G : ℕ → ℝ) :
    ∑ j ∈ Finset.range (A * K), G j = ∑ a ∈ Finset.range A, ∑ σ ∈ Finset.range K, G (a * K + σ) := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

namespace ACtx
variable (C : ACtx)

/-- `σ`-th uniform sub-step of a layer-`ℓ` vertex (an input of layer `ℓ+1`) -/
noncomputable def sub (ℓ : ℕ) (U : ℕ × ℕ) (σ : ℕ) : Step := (C.st ℓ U).piece (C.p.Kc ℓ) σ

/-- the children of the sub-step `σ` of `U` -/
noncomputable def chs (ℓ : ℕ) (U : ℕ × ℕ) (σ : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (C.nO (ℓ+1) U.1)).filter
    (fun j => C.pin (ℓ+1) (U.1, j) = U.2 * C.p.Kc ℓ + σ)).image (fun j => (U.1, j))

lemma nIn_eq (H : C.Hyp) {i k : ℕ} (hB : C.inB i k) :
    (C.L (i+1)).nIn k = C.nO i k * C.p.Kc i := (lay_succ_inp_B C.hRL C.p C.b hB).choose

lemma inp_eq (H : C.Hyp) {i k : ℕ} (hB : C.inB i k) (m : Fin ((C.L (i+1)).nIn k)) :
    (C.L (i+1)).inp k m = C.sub i (k, m.1 / C.p.Kc i) (m.1 % C.p.Kc i) := by
  obtain ⟨e, he⟩ := lay_succ_inp_B C.hRL C.p C.b hB
  rw [he m]
  have hm : m.1 / C.p.Kc i < C.nO i k := Nat.div_lt_of_lt_mul (by
    rw [Nat.mul_comm]; exact lt_of_lt_of_eq m.2 e)
  simp only [sub, C.st_eq (show (k, m.1 / C.p.Kc i).2 < C.nO i (k, m.1 / C.p.Kc i).1 from hm)]

lemma mem_chs (H : C.Hyp) {ℓ : ℕ} {U x : ℕ × ℕ} {σ : ℕ} (hσ : σ < C.p.Kc ℓ) :
    x ∈ C.chs ℓ U σ ↔ C.vld (ℓ+1) x ∧ x.1 = U.1 ∧ C.pin (ℓ+1) x = U.2 * C.p.Kc ℓ + σ := by
  simp only [chs, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨j, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, rfl, h2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨x.2, ⟨by rw [← h2]; exact h1, by rw [← h2]; exact h3⟩, ?_⟩
    exact Prod.ext h2.symm rfl

lemma chs_child (H : C.Hyp) {ℓ : ℕ} {U x : ℕ × ℕ} {σ : ℕ} (hσ : σ < C.p.Kc ℓ)
    (hx : x ∈ C.chs ℓ U σ) : C.vld (ℓ+1) x ∧ x.1 = U.1 ∧ C.par ℓ x = U ∧ C.sig ℓ x = σ := by
  obtain ⟨h1, h2, h3⟩ := (C.mem_chs H hσ).1 hx
  have hK := C.Kc_pos H ℓ
  refine ⟨h1, h2, ?_, ?_⟩
  · simp only [par, h3]
    refine Prod.ext h2 ?_
    simp only
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hσ, Nat.zero_add]
  · simp only [sig, h3]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hσ]

lemma chs_of_child (H : C.Hyp) {ℓ : ℕ} {U x : ℕ × ℕ} (hx : C.chd ℓ U x) :
    x ∈ C.chs ℓ U (C.sig ℓ x) := by
  obtain ⟨h1, h2, h3⟩ := hx
  have hK := C.Kc_pos H ℓ
  rw [C.mem_chs H (show C.sig ℓ x < C.p.Kc ℓ from Nat.mod_lt _ hK)]
  refine ⟨h1, by rw [← h3]; rfl, ?_⟩
  have : U.2 = C.pin (ℓ+1) x / C.p.Kc ℓ := by rw [← h3]; rfl
  rw [this, sig, Nat.mul_comm, Nat.div_add_mod]

lemma chs_disj (H : C.Hyp) {ℓ : ℕ} {U U' : ℕ × ℕ} {σ σ' : ℕ} (hσ : σ < C.p.Kc ℓ)
    (hσ' : σ' < C.p.Kc ℓ) (hne : (U, σ) ≠ (U', σ')) : Disjoint (C.chs ℓ U σ) (C.chs ℓ U' σ') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨-, -, h1, h2⟩ := C.chs_child H hσ hx
  obtain ⟨-, -, h1', h2'⟩ := C.chs_child H hσ' hx'
  exact hne (by rw [← h1, ← h1', ← h2, ← h2'])

/-! ## RL errors of layer `i+1` on the overlap `B i` -/

/-- children-filter sums over `Fin` = sums over `chs` -/
lemma sum_par_eq (H : C.Hyp) {i k : ℕ} (hB : C.inB i k) {a σ : ℕ} (hσ : σ < C.p.Kc i)
    (m : Fin ((C.L (i+1)).nIn k)) (hm : m.1 = a * C.p.Kc i + σ) (g : ℕ × ℕ → ℝ) :
    ∑ x ∈ Finset.univ.filter (fun x => (C.L (i+1)).o.par k x = m), g (k, x.1) =
      ∑ x ∈ C.chs i (k, a) σ, g x := by
  have hP : ∀ x : Fin ((C.L (i+1)).o.nOut k), (C.L (i+1)).o.par k x = m ↔
      C.pin (i+1) (k, x.val) = a * C.p.Kc i + σ := by
    intro x
    have hx : (k, x.1).2 < C.nO (i+1) (k, x.1).1 := x.2
    simp only [pin, dif_pos hx, ← hm]
    exact ⟨fun h => by rw [h], fun h => Fin.ext h⟩
  have h := sum_fin_filter (n := (C.L (i+1)).o.nOut k) (fun x => (C.L (i+1)).o.par k x = m)
    (fun j => C.pin (i+1) (k, j) = a * C.p.Kc i + σ) hP (fun j => g (k, j))
  have h2 : ∑ x ∈ Finset.univ.filter (fun x => (C.L (i+1)).o.par k x = m), g (k, x.1) =
      ∑ j ∈ (Finset.range (C.nO (i+1) k)).filter
        (fun j => C.pin (i+1) (k, j) = a * C.p.Kc i + σ), g (k, j) := by
    convert h using 2 <;> ext x <;> simp [nO]
  rw [h2]
  simp only [chs]
  rw [Finset.sum_image (fun x _ y _ h => by simpa using h)]

lemma st_succ (k : ℕ) {i : ℕ} (x : Fin ((C.L (i+1)).o.nOut k)) :
    C.st (i+1) (k, x.1) = (C.L (i+1)).o.out k x := by
  rw [C.st_eq (show (k, x.1).2 < C.nO (i+1) (k, x.1).1 from x.2)]

/-- splitting a `Fin (A*K)`-indexed sum -/
lemma split_sum {N A K : ℕ} (hN : N = A * K) (F : Fin N → ℝ) :
    ∑ m : Fin N, F m = ∑ a ∈ Finset.range A, ∑ σ ∈ Finset.range K,
      (if h : a * K + σ < N then F ⟨a * K + σ, h⟩ else 0) := by
  rw [sum_fin_univ, Finset.sum_congr (by rw [hN]) (fun _ _ => rfl), sum_range_mul]

lemma idx_lt {a σ A K N : ℕ} (hN : N = A * K) (ha : a < A) (hσ : σ < K) : a * K + σ < N := by
  rw [hN]
  calc a * K + σ < a * K + K := by omega
    _ = (a + 1) * K := by ring
    _ ≤ A * K := Nat.mul_le_mul_right _ ha

lemma idx_div {a σ K : ℕ} (hσ : σ < K) : (a * K + σ) / K = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hσ, Nat.zero_add]
lemma idx_mod {a σ K : ℕ} (hσ : σ < K) : (a * K + σ) % K = σ := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hσ]

lemma dsum_eq (H : C.Hyp) {i k l : ℕ} (hk : C.inB i k) (hl : C.inB i l) {a σ b τ : ℕ}
    (hσ : σ < C.p.Kc i) (hτ : τ < C.p.Kc i) (m : Fin ((C.L (i+1)).nIn k))
    (hm : m.1 = a * C.p.Kc i + σ) (m' : Fin ((C.L (i+1)).nIn l)) (hm' : m'.1 = b * C.p.Kc i + τ)
    (s : ℝ) :
    ∑ x ∈ Finset.univ.filter (fun x => (C.L (i+1)).o.par k x = m),
      ∑ y ∈ Finset.univ.filter (fun y => (C.L (i+1)).o.par l y = m'),
        ((C.L (i+1)).o.out k x).conv ((C.L (i+1)).o.out l y) s =
    ∑ x ∈ C.chs i (k, a) σ, ∑ y ∈ C.chs i (l, b) τ, (C.st (i+1) x).conv (C.st (i+1) y) s := by
  simp only [← C.st_succ]
  rw [C.sum_par_eq H hk hσ m hm (fun x => ∑ y ∈ Finset.univ.filter
    (fun y => (C.L (i+1)).o.par l y = m'), (C.st (i+1) x).conv (C.st (i+1) (l, y.1)) s)]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  exact C.sum_par_eq H hl hτ m' hm' (fun y => (C.st (i+1) x).conv (C.st (i+1) y) s)

/-- RL3 of layer `i+1` in flattened form -/
lemma R3 (H : C.Hyp) {i k l : ℕ} (hk : C.inB i k) (hl : C.inB i l)
    (h1 : (k : ℤ) - l ≤ C.I (i+1) + 5) (h2 : (l : ℤ) - k ≤ C.I (i+1) + 5) :
    ∑ a ∈ Finset.range (C.nO i k), ∑ σ ∈ Finset.range (C.p.Kc i),
      ∑ b ∈ Finset.range (C.nO i l), ∑ τ ∈ Finset.range (C.p.Kc i),
        ∫ s, |(C.sub i (k, a) σ).conv (C.sub i (l, b) τ) s -
          ∑ x ∈ C.chs i (k, a) σ, ∑ y ∈ C.chs i (l, b) τ, (C.st (i+1) x).conv (C.st (i+1) y) s|
      ≤ C.p.ξ (i+1) * √3 ^ (k + l) := by
  have hc := (C.spec H (i+1)).conv k l (by exact_mod_cast h1) (by exact_mod_cast h2)
  refine le_trans (le_of_eq ?_) hc
  have hk' := C.nIn_eq H hk; have hl' := C.nIn_eq H hl
  rw [split_sum hk']
  refine Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun σ hσ => ?_))
  rw [Finset.mem_range] at ha hσ
  rw [dif_pos (idx_lt hk' ha hσ), split_sum hl']
  refine Finset.sum_congr rfl (fun b hb => Finset.sum_congr rfl (fun τ hτ => ?_))
  rw [Finset.mem_range] at hb hτ
  rw [dif_pos (idx_lt hl' hb hτ)]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun s => ?_))
  simp only
  rw [C.inp_eq H hk, C.inp_eq H hl, idx_div hσ, idx_mod hσ, idx_div hτ, idx_mod hτ,
    C.dsum_eq H hk hl hσ hτ _ rfl _ rfl s]

/-- RL4 of layer `i+1` in flattened form -/
lemma R4 (H : C.Hyp) {i k l : ℕ}
    (h1 : (k : ℤ) - l ≤ C.I (i+1) + 5) (h2 : (l : ℤ) - k ≤ C.I (i+1) + 5) :
    ∑ j ∈ Finset.range (C.nO (i+1) k), ∑ j' ∈ Finset.range (C.nO (i+1) l),
      (if C.ad (i+1) (k, j) (l, j') then 0 else
        (C.st (i+1) (k, j)).mass * (C.st (i+1) (l, j')).mass) ≤ C.p.ξ (i+1) * √3 ^ (k + l) := by
  have hc := (C.spec H (i+1)).nonedge k l (by exact_mod_cast h1) (by exact_mod_cast h2)
  refine le_trans (le_of_eq ?_) hc
  rw [sum_fin_univ]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' : j < (C.L (i+1)).o.nOut k := Finset.mem_range.1 hj
  rw [dif_pos hj', sum_fin_univ]
  refine Finset.sum_congr rfl (fun j' hj2 => ?_)
  have hj2' : j' < (C.L (i+1)).o.nOut l := Finset.mem_range.1 hj2
  rw [dif_pos hj2']
  have e : C.ad (i+1) (k, j) (l, j') ↔
      (C.L (i+1)).o.adj ⟨k, ⟨j, hj'⟩⟩ ⟨l, ⟨j', hj2'⟩⟩ := ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hj', hj2', h⟩⟩
  simp only [e, C.st_eq (show (k, j).2 < C.nO (i+1) (k, j).1 from hj'),
    C.st_eq (show (l, j').2 < C.nO (i+1) (l, j').1 from hj2')]

/-- cdf errors of layer `i+1` in flattened form -/
lemma Rc (H : C.Hyp) {i k : ℕ} (hk : C.inB i k) :
    ∃ ε : ℕ → ℕ → ℝ, (∑ a ∈ Finset.range (C.nO i k), ∑ σ ∈ Finset.range (C.p.Kc i), ε a σ ≤
      C.p.ξ (i+1) * √3 ^ k) ∧ ∀ a < C.nO i k, ∀ σ < C.p.Kc i, ∀ c,
        |(C.sub i (k, a) σ).cdf c - ∑ x ∈ C.chs i (k, a) σ, (C.st (i+1) x).cdf c| ≤ ε a σ := by
  obtain ⟨ε, hsum, hε⟩ := (C.spec H (i+1)).cdf k
  have hk' := C.nIn_eq H hk
  refine ⟨fun a σ => if h : a * C.p.Kc i + σ < (C.L (i+1)).nIn k then ε ⟨_, h⟩ else 0, ?_, ?_⟩
  · rw [← split_sum hk']; exact hsum
  · intro a ha σ hσ c
    simp only [dif_pos (idx_lt hk' ha hσ)]
    have := hε ⟨a * C.p.Kc i + σ, idx_lt hk' ha hσ⟩ c
    rw [C.inp_eq H hk, idx_div hσ, idx_mod hσ] at this
    have e2 := C.sum_par_eq H hk hσ ⟨a * C.p.Kc i + σ, idx_lt hk' ha hσ⟩ rfl
      (fun x => (C.st (i+1) x).cdf c)
    simp only [← C.st_succ] at this
    rw [e2] at this; exact this

end ACtx
end Asg
end Basis
