import Basis.RLEdge3

/-! # Nonedge estimate: counting (b1). -/

noncomputable section
namespace Basis
namespace RL
namespace Cfg
open Classical
open scoped Pointwise
variable (c : Cfg)

/-- copies of annulus `k` -/
def Ck (k : ℕ) : Finset c.ι := Finset.univ.filter (fun C => c.ann C = k)

lemma vci_mem_Ck {k : ℕ} (x : c.Vtx k) : c.vci x ∈ c.Ck k := by
  simp only [Ck, Finset.mem_filter, Finset.mem_univ, true_and]; rfl

lemma card_ann_window (lo hi : ℕ) :
    ((Finset.univ.filter (fun C : c.ι => lo ≤ c.ann C ∧ c.ann C ≤ hi)).card : ℝ) ≤
      ((hi + 1 - lo : ℕ) : ℝ) * (c.K * (2 * c.L) * c.t) := by
  have h1 : (Finset.univ.filter (fun C : c.ι => lo ≤ c.ann C ∧ c.ann C ≤ hi)) ⊆
      ((Finset.univ.filter (fun a : Fin c.k1 => lo ≤ (a : ℕ) ∧ (a : ℕ) ≤ hi)) ×ˢ Finset.univ) := by
    intro C hC
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true] at hC ⊢
    exact hC
  have h2 := Finset.card_le_card h1
  rw [Finset.card_product] at h2
  have h3 : (Finset.univ.filter (fun a : Fin c.k1 => lo ≤ (a : ℕ) ∧ (a : ℕ) ≤ hi)).card ≤ hi + 1 - lo := by
    have : (Finset.univ.filter (fun a : Fin c.k1 => lo ≤ (a : ℕ) ∧ (a : ℕ) ≤ hi)).map
        Fin.valEmbedding ⊆ Finset.Icc lo hi := by
      intro z hz
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply] at hz
      obtain ⟨a, ha, rfl⟩ := hz
      exact Finset.mem_Icc.2 ha
    have := Finset.card_le_card this
    rw [Finset.card_map, Nat.card_Icc] at this
    exact this
  have h4 : (Finset.univ : Finset (Fin c.K × Fin (2 * c.L) × Fin c.t)).card = c.K * (2 * c.L) * c.t := by
    simp [Finset.card_univ, mul_assoc]
  rw [h4] at h2
  have : ((Finset.univ.filter (fun C : c.ι => lo ≤ c.ann C ∧ c.ann C ≤ hi)).card : ℝ) ≤
      ((hi + 1 - lo : ℕ) : ℝ) * (c.K * (2 * c.L) * c.t) := by
    have := h2.trans (Nat.mul_le_mul_right _ h3)
    exact_mod_cast this
  exact this

def T (k : ℕ) : Finset (c.ι × ZMod c.Q) :=
  (c.Ck k ×ˢ Finset.univ).filter (fun p => p.2 ∈ c.S (c.clab p.1))

def φ {k : ℕ} (x : c.Vtx k) : c.ι × ZMod c.Q := (c.vci x, c.valpha x)

lemma φ_inj (k : ℕ) : Function.Injective (fun x : c.Vtx k => c.φ x) := by
  intro x x' h
  simp only [φ, Prod.mk.injEq] at h
  exact c.vtx_eq_of h.1 h.2

lemma φ_mem {k : ℕ} (x : c.Vtx k) : c.φ x ∈ c.T k := by
  simp only [T, φ, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
  exact ⟨c.vci_mem_Ck x, c.elt_mem _ _⟩

lemma sum_T (k : ℕ) (g : c.ι × ZMod c.Q → ℝ) :
    ∑ p ∈ c.T k, g p = ∑ C ∈ c.Ck k, ∑ α ∈ c.S (c.clab C), g (C, α) := by
  unfold T
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [← Finset.sum_filter]
  congr 1
  ext α; simp

lemma sum_vtx_le_T {k : ℕ} (g : c.ι × ZMod c.Q → ℝ) (hg : ∀ p, 0 ≤ g p) :
    ∑ x : c.Vtx k, g (c.φ x) ≤ ∑ p ∈ c.T k, g p := by
  rw [← Finset.sum_image (f := g) (fun x _ y _ h => c.φ_inj k h)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hp
    exact c.φ_mem x
  · intros; exact hg _

lemma sum_pairs_le {k l : ℕ} (F : c.ι × ZMod c.Q → c.ι × ZMod c.Q → ℝ) (hF : ∀ p q, 0 ≤ F p q) :
    ∑ x : c.Vtx k, ∑ y : c.Vtx l, F (c.φ x) (c.φ y) ≤
      ∑ C ∈ c.Ck k, ∑ D ∈ c.Ck l, ∑ α ∈ c.S (c.clab C), ∑ β ∈ c.S (c.clab D), F (C, α) (D, β) := by
  have h1 : ∀ x : c.Vtx k, ∑ y : c.Vtx l, F (c.φ x) (c.φ y) ≤ ∑ q ∈ c.T l, F (c.φ x) q :=
    fun x => c.sum_vtx_le_T (fun q => F (c.φ x) q) (fun q => hF _ _)
  calc _ ≤ ∑ x : c.Vtx k, ∑ q ∈ c.T l, F (c.φ x) q := Finset.sum_le_sum fun x _ => h1 x
    _ ≤ ∑ p ∈ c.T k, ∑ q ∈ c.T l, F p q :=
        c.sum_vtx_le_T (fun p => ∑ q ∈ c.T l, F p q) (fun p => Finset.sum_nonneg fun q _ => hF _ _)
    _ = _ := by
        rw [c.sum_T k]
        apply Finset.sum_congr rfl; intro C _
        simp_rw [c.sum_T l]
        exact Finset.sum_comm

lemma Ck_card (k : ℕ) : ((c.Ck k).card : ℝ) ≤ c.K * (2 * c.L) * c.t := by
  have := c.card_ann_window k k
  have e : c.Ck k = Finset.univ.filter (fun C : c.ι => k ≤ c.ann C ∧ c.ann C ≤ k) := by
    ext C; simp only [Ck, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [e]; refine this.trans ?_; simp

lemma Vtx_card (k : ℕ) : (Fintype.card (c.Vtx k) : ℝ) ≤ c.K * (2 * c.L) * c.t * c.n := by
  have h := c.sum_vtx_le_T (k := k) (fun _ => (1:ℝ)) (fun _ => zero_le_one)
  rw [c.sum_T] at h
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, c.hS] at h
  refine h.trans ?_
  have := c.Ck_card k
  have hn : (0:ℝ) ≤ c.n := by positivity
  calc ((c.Ck k).card : ℝ) * c.n ≤ c.K * (2 * c.L) * c.t * c.n := mul_le_mul_of_nonneg_right this hn
    _ = _ := rfl

lemma clab_inj_near {C D : c.ι} (h : c.clab C = c.clab D) (hn : c.ann C ≤ c.ann D + c.R)
    (hn' : c.ann D ≤ c.ann C + c.R) : C = D := by
  obtain ⟨h1, h2, h3, h4⟩ := c.lab_inj h
  have hP := c.hP
  have : (C.1 : ℕ) = D.1 := by
    unfold ann at hn hn'
    rcases le_total (C.1 : ℕ) D.1 with hle | hle
    · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
      have h5 : Nat.ModEq c.P ((C.1 : ℕ) + r) ((C.1 : ℕ) + 0) := by
        rw [← hr]; simpa [Nat.ModEq] using h4.symm
      have h6 := Nat.ModEq.add_left_cancel' _ h5
      have h7 : r % c.P = 0 := by simpa [Nat.ModEq] using h6
      rw [Nat.mod_eq_of_lt (by omega)] at h7
      omega
    · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
      have h5 : Nat.ModEq c.P ((D.1 : ℕ) + r) ((D.1 : ℕ) + 0) := by
        rw [← hr]; simpa [Nat.ModEq] using h4
      have h6 := Nat.ModEq.add_left_cancel' _ h5
      have h7 : r % c.P = 0 := by simpa [Nat.ModEq] using h6
      rw [Nat.mod_eq_of_lt (by omega)] at h7
      omega
  obtain ⟨C1, C2, C3, C4⟩ := C
  obtain ⟨D1, D2, D3, D4⟩ := D
  simp only at h1 h2 h3 this
  rw [Fin.ext this, h1, h2, h3]

lemma W_card (k : ℕ) (e : c.ι) : ((c.W k e).card : ℝ) ≤ (2 * c.R + 1) * (c.K * (2 * c.L) * c.t) := by
  have h1 : c.W k e ⊆ Finset.univ.filter (fun C : c.ι => k - c.R ≤ c.ann C ∧ c.ann C ≤ k + c.R) := by
    intro C hC
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
    omega
  have h2 := (Finset.card_le_card h1)
  have h3 := c.card_ann_window (k - c.R) (k + c.R)
  have h4 : ((k + c.R + 1 - (k - c.R) : ℕ) : ℝ) ≤ 2 * c.R + 1 := by
    have : k + c.R + 1 - (k - c.R) ≤ 2 * c.R + 1 := by omega
    exact_mod_cast this
  calc ((c.W k e).card : ℝ) ≤ _ := by exact_mod_cast h2
    _ ≤ _ := h3
    _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by positivity)

lemma vstep_mass_le {β0 B0 : ℝ} (hβ : 0 < β0) (hgood : ∀ k a, (c.inp k a).Good k β0 B0)
    (ω : c.Ω) {k : ℕ} (x : c.Vtx k) :
    0 ≤ (c.vstep ω x).mass ∧ (c.vstep ω x).mass ≤ B0 * √3 ^ k / (c.n * c.t * c.L) := by
  have hL : (0:ℝ) < c.L := by exact_mod_cast c.hL
  have hQ : (0:ℝ) < c.Q := by exact_mod_cast c.hQ
  have hn : (0:ℝ) < c.n := by exact_mod_cast c.hn
  have ht : (0:ℝ) < c.t := by exact_mod_cast c.ht
  have hd := c.good_ht_nonneg (hgood k x.1.1) hβ
  have hp := c.good_pow_ht (hgood k x.1.1) hβ
  have e : (c.vstep ω x).mass = 3 ^ k * (c.inp k x.1.1).ht / (c.n * c.t * c.L) := by
    rw [vstep_eq']; unfold Step.mass wk; dsimp only; field_simp; ring
  rw [e]
  constructor
  · positivity
  · exact div_le_div_of_nonneg_right hp (by positivity)

/-- nonedge mass of an annulus pair -/
def NE (ω : c.Ω) (k l : ℕ) : ℝ :=
  ∑ x : c.Vtx k, ∑ y : c.Vtx l,
    if c.adj ω ⟨k, x⟩ ⟨l, y⟩ then 0 else (c.vstep ω x).mass * (c.vstep ω y).mass

section Bnd
variable {k l : ℕ} (x : c.Vtx k) (y : c.Vtx l)

def I1 : ℝ := if c.vci x = c.vci y then 1 else 0
def I2 : ℝ := if c.vci x ≠ c.vci y ∧ ¬ c.retained (c.vlab x) (c.vlab y) (c.valpha x) (c.valpha y)
  then 1 else 0
def I3 (ω : c.Ω) : ℝ := if c.vci x ≠ c.vci y ∧ c.bkt ((c.vstep ω x).lo + (c.vstep ω y).lo) ≠
  c.bkt ((c.vstep ω x).hi + (c.vstep ω y).hi) then 1 else 0
def I4 (ω : c.Ω) : ℝ := if c.vci x ≠ c.vci y then
  ∑ C' ∈ c.W l (c.vci y), ∑ D' ∈ c.W k (c.vci x), ∑ δ ∈ Finset.Icc (-(c.H0 : ℤ)) c.H0,
    (if (C', D') ≠ (c.vci x, c.vci y) ∧ c.Zw ω x y C' D' δ ∈ c.S (c.clab C') - c.S (c.clab D')
      then (1:ℝ) else 0) else 0
def I5 : ℝ := if c.vci x ≠ c.vci y ∧ ∃ δ ∈ Finset.Icc (-(c.H0 : ℤ)) c.H0, δ ≠ 0 ∧
    c.valpha x - c.valpha y - 3 ^ l * (δ : ZMod c.Q) ∈ c.S (c.vlab x) - c.S (c.vlab y) then 1 else 0

lemma I4_nonneg (ω : c.Ω) : 0 ≤ c.I4 x y ω := by
  unfold I4; split_ifs
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs <;> norm_num
  · exact le_rfl

lemma nonadj_le (ω : c.Ω) (hlk : l ≤ k) (hkl : k ≤ l + c.R) :
    (if c.adj ω ⟨k, x⟩ ⟨l, y⟩ then (0:ℝ) else 1) ≤
      c.I1 x y + c.I2 x y + c.I3 x y ω + c.I4 x y ω + c.I5 x y := by
  have h1 : 0 ≤ c.I1 x y := by unfold I1; split_ifs <;> norm_num
  have h2 : 0 ≤ c.I2 x y := by unfold I2; split_ifs <;> norm_num
  have h3 : 0 ≤ c.I3 x y ω := by unfold I3; split_ifs <;> norm_num
  have h4 := c.I4_nonneg x y ω
  have h5 : 0 ≤ c.I5 x y := by unfold I5; split_ifs <;> norm_num
  split_ifs with hadj
  · linarith
  by_cases hxy : c.vci x = c.vci y
  · have : c.I1 x y = 1 := by unfold I1; rw [if_pos hxy]
    linarith
  rcases c.nonadj_cases ω x y hlk hkl hadj with h | h | h | h | h
  · exact absurd h hxy
  · have : c.I2 x y = 1 := by unfold I2; rw [if_pos h]
    linarith
  · have : c.I3 x y ω = 1 := by unfold I3; rw [if_pos h]
    linarith
  · obtain ⟨C', hC', D', hD', hp, δ, hδ, hE⟩ := h
    have : 1 ≤ c.I4 x y ω := by
      unfold I4; rw [if_pos hxy]
      have hi : (1:ℝ) = if (C', D') ≠ (c.vci x, c.vci y) ∧ c.Zw ω x y C' D' δ ∈
          c.S (c.clab C') - c.S (c.clab D') then 1 else 0 := by rw [if_pos ⟨hp, hE⟩]
      refine le_trans (le_of_eq hi) ?_
      refine le_trans ?_ (Finset.single_le_sum (fun C _ => Finset.sum_nonneg fun D _ =>
        Finset.sum_nonneg fun d _ => by split_ifs <;> norm_num) hC')
      refine le_trans ?_ (Finset.single_le_sum (fun D _ =>
        Finset.sum_nonneg fun d _ => by split_ifs <;> norm_num) hD')
      exact Finset.single_le_sum (f := fun d : ℤ => if (C', D') ≠ (c.vci x, c.vci y) ∧
        c.Zw ω x y C' D' d ∈ c.S (c.clab C') - c.S (c.clab D') then (1:ℝ) else 0)
        (fun d _ => by split_ifs <;> norm_num) hδ
    linarith
  · have : c.I5 x y = 1 := by unfold I5; rw [if_pos h]
    linarith

end Bnd

lemma Icc_card : ((Finset.Icc (-(c.H0 : ℤ)) c.H0).card : ℝ) = 2 * c.H0 + 1 := by
  rw [Int.card_Icc]
  have : ((c.H0 : ℤ) + 1 - -(c.H0 : ℤ)).toNat = 2 * c.H0 + 1 := by omega
  rw [this]; push_cast; ring

lemma avg_I4 {k l : ℕ} (x : c.Vtx k) (y : c.Vtx l) (ε : ℝ) (hε : 0 ≤ ε)
    (hdiff : ∀ i j : Fin c.tl, ((c.S i - c.S j).card : ℝ) ≤ ε * c.Q) :
    avg (fun ω => c.I4 x y ω) ≤
      ((c.W l (c.vci y)).card : ℝ) * ((c.W k (c.vci x)).card * ((2 * c.H0 + 1) * ε)) := by
  have hQ : (0:ℝ) < c.Q := by exact_mod_cast c.hQ
  unfold I4
  by_cases hxy : c.vci x = c.vci y
  · simp only [hxy, ne_eq, not_true_eq_false, if_false, avg_const]; positivity
  simp only [if_pos hxy]
  rw [avg_sum]
  have hterm : ∀ C' ∈ c.W l (c.vci y), ∀ D' ∈ c.W k (c.vci x), ∀ δ : ℤ,
      avg (fun ω : c.Ω => if (C', D') ≠ (c.vci x, c.vci y) ∧ c.Zw ω x y C' D' δ ∈
        c.S (c.clab C') - c.S (c.clab D') then (1:ℝ) else 0) ≤ ε := by
    intro C' hC' D' hD' δ
    by_cases hp : (C', D') = (c.vci x, c.vci y)
    · simp only [hp, ne_eq, not_true_eq_false, false_and, if_false, avg_const]; exact hε
    have hC : C' ≠ c.vci y := (Finset.mem_filter.1 hC').2.1
    have hD : D' ≠ c.vci x := (Finset.mem_filter.1 hD').2.1
    simp only [ne_eq, hp, not_false_eq_true, true_and]
    rw [c.E_prob x y C' D' δ hxy hC hD hp, div_le_iff₀ hQ]
    exact hdiff _ _
  calc ∑ C' ∈ c.W l (c.vci y), avg (fun ω => ∑ D' ∈ c.W k (c.vci x),
        ∑ δ ∈ Finset.Icc (-(c.H0 : ℤ)) c.H0, (if (C', D') ≠ (c.vci x, c.vci y) ∧
          c.Zw ω x y C' D' δ ∈ c.S (c.clab C') - c.S (c.clab D') then (1:ℝ) else 0))
      ≤ ∑ C' ∈ c.W l (c.vci y), ∑ D' ∈ c.W k (c.vci x), ∑ δ ∈ Finset.Icc (-(c.H0 : ℤ)) c.H0, ε := by
        apply Finset.sum_le_sum; intro C' hC'
        rw [avg_sum]; apply Finset.sum_le_sum; intro D' hD'
        rw [avg_sum]; apply Finset.sum_le_sum; intro δ _
        exact hterm C' hC' D' hD' δ
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, c.Icc_card]

lemma avg_I3 {k l : ℕ} (x : c.Vtx k) (y : c.Vtx l) (hlk : l ≤ k) :
    avg (fun ω => c.I3 x y ω) ≤ 4 / c.B + 4 / c.Q := by
  unfold I3
  by_cases hxy : c.vci x = c.vci y
  · simp only [hxy, ne_eq, not_true_eq_false, false_and, if_false, avg_const]; positivity
  simp only [ne_eq, hxy, not_false_eq_true, true_and]
  exact c.straddle_prob x y hlk hxy

/-- the deterministic bad-pair indicator -/
def Fd (l : ℕ) (p q : c.ι × ZMod c.Q) : ℝ :=
  (if p.1 = q.1 then 1 else 0) +
  (if p.1 ≠ q.1 ∧ ¬ Ret (c.S (c.clab p.1)) (c.S (c.clab q.1)) p.2 q.2 then 1 else 0) +
  (if p.1 ≠ q.1 ∧ ∃ δ ∈ Finset.Icc (-(c.H0 : ℤ)) c.H0, δ ≠ 0 ∧
    p.2 - q.2 - 3 ^ l * (δ : ZMod c.Q) ∈ c.S (c.clab p.1) - c.S (c.clab q.1) then 1 else 0)

lemma Fd_nonneg (l : ℕ) (p q : c.ι × ZMod c.Q) : 0 ≤ c.Fd l p q := by
  unfold Fd; split_ifs <;> norm_num

lemma I125_eq {k l : ℕ} (x : c.Vtx k) (y : c.Vtx l) :
    c.I1 x y + c.I2 x y + c.I5 x y = c.Fd l (c.φ x) (c.φ y) := rfl

lemma sum_Fd {k l : ℕ} (hlk : l ≤ k) (hkl : k ≤ l + c.R) (ε : ℝ) (hε : 0 ≤ ε)
    (hnon : ∀ i j : Fin c.tl, i ≠ j →
      ((((c.S i) ×ˢ (c.S j)).filter (fun p => ¬ Ret (c.S i) (c.S j) p.1 p.2)).card : ℝ) ≤ ε * c.n ^ 2)
    (hshift : ∀ i j : Fin c.tl, i ≠ j → ∀ (u : (ZMod c.Q)ˣ) (h : ℤ), 0 < |h| → |h| ≤ c.H0 →
      ((((c.S i) ×ˢ (c.S j)).filter (fun p => p.1 - p.2 + (u : ZMod c.Q) * h ∈ c.S i - c.S j)).card
        : ℝ) ≤ ε * c.n ^ 2) :
    ∑ C ∈ c.Ck k, ∑ D ∈ c.Ck l, ∑ α ∈ c.S (c.clab C), ∑ β ∈ c.S (c.clab D), c.Fd l (C, α) (D, β) ≤
      (c.Ck k).card * c.n ^ 2 + (c.Ck k).card * ((c.Ck l).card * ((2 * c.H0 + 2) * ε * c.n ^ 2)) := by
  -- per copy pair
  have hpair : ∀ C ∈ c.Ck k, ∀ D ∈ c.Ck l,
      ∑ α ∈ c.S (c.clab C), ∑ β ∈ c.S (c.clab D), c.Fd l (C, α) (D, β) ≤
        (if C = D then (c.n : ℝ) ^ 2 else 0) + (2 * c.H0 + 2) * ε * c.n ^ 2 := by
    intro C hC D hD
    have hCk : c.ann C = k := (Finset.mem_filter.1 hC).2
    have hDl : c.ann D = l := (Finset.mem_filter.1 hD).2
    by_cases hCD : C = D
    · subst hCD
      simp only [Fd, if_true, ne_eq, not_true_eq_false, false_and, if_false, add_zero]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, c.hS]
      have : (0:ℝ) ≤ (2 * c.H0 + 2) * ε * c.n ^ 2 := by positivity
      push_cast; nlinarith
    have hlab : c.clab C ≠ c.clab D := fun h => hCD (c.clab_inj_near h (by omega) (by omega))
    simp only [Fd, hCD, if_false, zero_add, ne_eq, not_false_eq_true, true_and]
    simp_rw [Finset.sum_add_distrib]
    set S1 := c.S (c.clab C)
    set S2 := c.S (c.clab D)
    have hA : ∑ α ∈ S1, ∑ β ∈ S2, (if ¬ Ret S1 S2 α β then (1:ℝ) else 0) ≤ ε * c.n ^ 2 := by
      rw [← Finset.sum_product' (f := fun α β => if ¬ Ret S1 S2 α β then (1:ℝ) else 0)]
      rw [Finset.sum_boole]
      exact hnon _ _ hlab
    have hB : ∑ α ∈ S1, ∑ β ∈ S2, (if ∃ δ ∈ Finset.Icc (-(c.H0 : ℤ)) c.H0, δ ≠ 0 ∧
        α - β - 3 ^ l * (δ : ZMod c.Q) ∈ S1 - S2 then (1:ℝ) else 0) ≤ (2 * c.H0 + 1) * (ε * c.n ^ 2) := by
      have hind : ∀ α β, (if ∃ δ ∈ Finset.Icc (-(c.H0 : ℤ)) c.H0, δ ≠ 0 ∧
          α - β - 3 ^ l * (δ : ZMod c.Q) ∈ S1 - S2 then (1:ℝ) else 0) ≤
          ∑ δ ∈ Finset.Icc (-(c.H0 : ℤ)) c.H0, (if δ ≠ 0 ∧
            α - β - 3 ^ l * (δ : ZMod c.Q) ∈ S1 - S2 then (1:ℝ) else 0) := by
        intro α β
        split_ifs with h
        · obtain ⟨δ, hδ, h1, h2⟩ := h
          exact le_trans (le_of_eq (if_pos ⟨h1, h2⟩).symm)
            (Finset.single_le_sum (f := fun d : ℤ => if d ≠ 0 ∧ α - β - 3 ^ l * (d : ZMod c.Q) ∈ S1 - S2
              then (1:ℝ) else 0) (fun d _ => by split_ifs <;> norm_num) hδ)
        · exact Finset.sum_nonneg fun d _ => by split_ifs <;> norm_num
      calc _ ≤ ∑ α ∈ S1, ∑ β ∈ S2, ∑ δ ∈ Finset.Icc (-(c.H0 : ℤ)) c.H0, (if δ ≠ 0 ∧
            α - β - 3 ^ l * (δ : ZMod c.Q) ∈ S1 - S2 then (1:ℝ) else 0) :=
            Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => hind α β
        _ = ∑ δ ∈ Finset.Icc (-(c.H0 : ℤ)) c.H0, ∑ α ∈ S1, ∑ β ∈ S2, (if δ ≠ 0 ∧
            α - β - 3 ^ l * (δ : ZMod c.Q) ∈ S1 - S2 then (1:ℝ) else 0) := by
            exact (Finset.sum_congr rfl fun α _ => Finset.sum_comm).trans Finset.sum_comm
        _ ≤ ∑ δ ∈ Finset.Icc (-(c.H0 : ℤ)) c.H0, ε * c.n ^ 2 := by
            apply Finset.sum_le_sum; intro δ hδ
            by_cases h0 : δ = 0
            · simp only [h0, ne_eq, not_true_eq_false, false_and, if_false, Finset.sum_const_zero]
              positivity
            simp only [ne_eq, h0, not_false_eq_true, true_and]
            rw [← Finset.sum_product' (f := fun α β => if α - β - 3 ^ l * (δ : ZMod c.Q) ∈ S1 - S2
              then (1:ℝ) else 0), Finset.sum_boole]
            have hu := c.three_pow_unit l
            have := hshift _ _ hlab hu.unit (-δ) (by simpa using h0)
              (by rw [abs_neg]; have := (Finset.mem_Icc.1 hδ); rw [abs_le]; omega)
            have hfe : (S1 ×ˢ S2).filter (fun p => p.1 - p.2 - 3 ^ l * (δ : ZMod c.Q) ∈ S1 - S2) =
                (S1 ×ˢ S2).filter (fun p => p.1 - p.2 + (hu.unit : ZMod c.Q) * ((-δ : ℤ) : ZMod c.Q) ∈
                  S1 - S2) := by
              apply Finset.filter_congr; intro p _
              rw [IsUnit.unit_spec, Int.cast_neg, mul_neg, ← sub_eq_add_neg]
            rw [hfe]; exact this
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, c.Icc_card]
    have : (2 * (c.H0 : ℝ) + 2) * ε * c.n ^ 2 = ε * c.n ^ 2 + (2 * c.H0 + 1) * (ε * c.n ^ 2) := by ring
    linarith
  calc ∑ C ∈ c.Ck k, ∑ D ∈ c.Ck l, ∑ α ∈ c.S (c.clab C), ∑ β ∈ c.S (c.clab D), c.Fd l (C, α) (D, β)
      ≤ ∑ C ∈ c.Ck k, ∑ D ∈ c.Ck l, ((if C = D then (c.n : ℝ) ^ 2 else 0) +
          (2 * c.H0 + 2) * ε * c.n ^ 2) :=
        Finset.sum_le_sum fun C hC => Finset.sum_le_sum fun D hD => hpair C hC D hD
    _ ≤ ∑ C ∈ c.Ck k, ((c.n : ℝ) ^ 2 + (c.Ck l).card * ((2 * c.H0 + 2) * ε * c.n ^ 2)) := by
        apply Finset.sum_le_sum; intro C _
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        gcongr
        rw [Finset.sum_ite_eq]
        split_ifs
        · exact le_rfl
        · positivity
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

theorem avg_NE {β0 B0 : ℝ} (hβ : 0 < β0) (hB0 : 0 ≤ B0) (hgood : ∀ k a, (c.inp k a).Good k β0 B0)
    {k l : ℕ} (hlk : l ≤ k) (hkl : k ≤ l + c.R) (ε : ℝ) (hε : 0 ≤ ε)
    (hnon : ∀ i j : Fin c.tl, i ≠ j →
      ((((c.S i) ×ˢ (c.S j)).filter (fun p => ¬ Ret (c.S i) (c.S j) p.1 p.2)).card : ℝ) ≤ ε * c.n ^ 2)
    (hdiff : ∀ i j : Fin c.tl, ((c.S i - c.S j).card : ℝ) ≤ ε * c.Q)
    (hshift : ∀ i j : Fin c.tl, i ≠ j → ∀ (u : (ZMod c.Q)ˣ) (h : ℤ), 0 < |h| → |h| ≤ c.H0 →
      ((((c.S i) ×ˢ (c.S j)).filter (fun p => p.1 - p.2 + (u : ZMod c.Q) * h ∈ c.S i - c.S j)).card
        : ℝ) ≤ ε * c.n ^ 2) :
    avg (fun ω => c.NE ω k l) ≤
      (B0 * √3 ^ k / (c.n * c.t * c.L)) * (B0 * √3 ^ l / (c.n * c.t * c.L)) *
        ((c.K * (2 * c.L) * c.t) * c.n ^ 2 +
         (c.K * (2 * c.L) * c.t) * ((c.K * (2 * c.L) * c.t) * ((2 * c.H0 + 2) * ε * c.n ^ 2)) +
         ((c.K * (2 * c.L) * c.t * c.n) * (c.K * (2 * c.L) * c.t * c.n)) *
           (4 / c.B + 4 / c.Q + ((2 * c.R + 1) * (c.K * (2 * c.L) * c.t)) *
             (((2 * c.R + 1) * (c.K * (2 * c.L) * c.t)) * ((2 * c.H0 + 1) * ε)))) := by
  set μk := B0 * √3 ^ k / (c.n * c.t * c.L)
  set μl := B0 * √3 ^ l / (c.n * c.t * c.L)
  set G := (c.K : ℝ) * (2 * c.L) * c.t
  have hn : (0:ℝ) < c.n := by exact_mod_cast c.hn
  have ht : (0:ℝ) < c.t := by exact_mod_cast c.ht
  have hL : (0:ℝ) < c.L := by exact_mod_cast c.hL
  have hμk : 0 ≤ μk := by positivity
  have hμl : 0 ≤ μl := by positivity
  have hG0 : 0 ≤ G := by positivity
  -- pointwise domination
  have hpt : ∀ ω, c.NE ω k l ≤ μk * μl * ∑ x : c.Vtx k, ∑ y : c.Vtx l,
      (c.I1 x y + c.I2 x y + c.I3 x y ω + c.I4 x y ω + c.I5 x y) := by
    intro ω
    unfold NE
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro y _
    have hb := c.nonadj_le x y ω hlk hkl
    have m1 := c.vstep_mass_le hβ hgood ω x
    have m2 := c.vstep_mass_le hβ hgood ω y
    split_ifs at hb ⊢ with hadj
    · have : 0 ≤ c.I1 x y + c.I2 x y + c.I3 x y ω + c.I4 x y ω + c.I5 x y := by linarith
      positivity
    · calc (c.vstep ω x).mass * (c.vstep ω y).mass ≤ μk * μl := mul_le_mul m1.2 m2.2 m2.1 hμk
        _ = μk * μl * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hb (mul_nonneg hμk hμl)
  refine (avg_mono hpt).trans ?_
  rw [avg_const_mul]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hμk hμl)
  rw [avg_sum]; simp_rw [avg_sum]
  have hsplit : ∀ (x : c.Vtx k) (y : c.Vtx l), avg (fun ω => c.I1 x y + c.I2 x y + c.I3 x y ω +
      c.I4 x y ω + c.I5 x y) ≤ c.Fd l (c.φ x) (c.φ y) + ((4 / c.B + 4 / c.Q) +
        ((2 * c.R + 1) * G) * (((2 * c.R + 1) * G) * ((2 * c.H0 + 1) * ε))) := by
    intro x y
    rw [avg_add', avg_add', avg_add', avg_add', avg_const, avg_const, avg_const, ← I125_eq]
    have h3 := c.avg_I3 x y hlk
    have h4 := c.avg_I4 x y ε hε hdiff
    have w1 := c.W_card l (c.vci y)
    have w2 := c.W_card k (c.vci x)
    have h4' : ((c.W l (c.vci y)).card : ℝ) * ((c.W k (c.vci x)).card * ((2 * c.H0 + 1) * ε)) ≤
        ((2 * c.R + 1) * G) * (((2 * c.R + 1) * G) * ((2 * c.H0 + 1) * ε)) := by
      have : 0 ≤ (2 * (c.H0:ℝ) + 1) * ε := by positivity
      gcongr
    linarith
  calc ∑ x : c.Vtx k, ∑ y : c.Vtx l, avg (fun ω => c.I1 x y + c.I2 x y + c.I3 x y ω +
        c.I4 x y ω + c.I5 x y)
      ≤ ∑ x : c.Vtx k, ∑ y : c.Vtx l, (c.Fd l (c.φ x) (c.φ y) + ((4 / c.B + 4 / c.Q) +
        ((2 * c.R + 1) * G) * (((2 * c.R + 1) * G) * ((2 * c.H0 + 1) * ε)))) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hsplit x y
    _ = ∑ x : c.Vtx k, ∑ y : c.Vtx l, c.Fd l (c.φ x) (c.φ y) +
        (Fintype.card (c.Vtx k) : ℝ) * ((Fintype.card (c.Vtx l) : ℝ) * ((4 / c.B + 4 / c.Q) +
        ((2 * c.R + 1) * G) * (((2 * c.R + 1) * G) * ((2 * c.H0 + 1) * ε)))) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ _ := by
        have hF := (c.sum_pairs_le (k := k) (l := l) (c.Fd l) (c.Fd_nonneg l)).trans
          (c.sum_Fd hlk hkl ε hε hnon hshift)
        have v1 := c.Vtx_card k
        have v2 := c.Vtx_card l
        have c1 := c.Ck_card k
        have c2 := c.Ck_card l
        have hX : 0 ≤ (4 / (c.B:ℝ) + 4 / c.Q) +
            ((2 * c.R + 1) * G) * (((2 * c.R + 1) * G) * ((2 * c.H0 + 1) * ε)) := by positivity
        have hc1 : ((c.Ck k).card : ℝ) * c.n ^ 2 ≤ G * c.n ^ 2 := by gcongr
        have hc2 : ((c.Ck k).card : ℝ) * ((c.Ck l).card * ((2 * c.H0 + 2) * ε * c.n ^ 2)) ≤
            G * (G * ((2 * c.H0 + 2) * ε * c.n ^ 2)) := by
          have : 0 ≤ (2 * (c.H0:ℝ) + 2) * ε * c.n ^ 2 := by positivity
          gcongr
        have hv : (Fintype.card (c.Vtx k) : ℝ) * ((Fintype.card (c.Vtx l) : ℝ) * ((4 / c.B + 4 / c.Q) +
            ((2 * c.R + 1) * G) * (((2 * c.R + 1) * G) * ((2 * c.H0 + 1) * ε)))) ≤
            (G * c.n) * ((G * c.n) * ((4 / c.B + 4 / c.Q) +
            ((2 * c.R + 1) * G) * (((2 * c.R + 1) * G) * ((2 * c.H0 + 1) * ε)))) := by
          gcongr
        have e : (G * c.n) * ((G * c.n) * ((4 / c.B + 4 / c.Q) +
            ((2 * c.R + 1) * G) * (((2 * c.R + 1) * G) * ((2 * c.H0 + 1) * ε)))) =
            ((G * c.n) * (G * c.n)) * ((4 / c.B + 4 / c.Q) +
            ((2 * c.R + 1) * G) * (((2 * c.R + 1) * G) * ((2 * c.H0 + 1) * ε))) := by ring
        linarith

end Cfg
end RL
end Basis
