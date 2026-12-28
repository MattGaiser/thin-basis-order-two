import Basis.RLDet

/-! # Bucket geometry for the edge estimate (b1). -/

noncomputable section
namespace Basis
namespace RL
namespace Cfg
open Classical
variable (c : Cfg)

lemma roff_arg_nonneg (s : ℝ) (hs : 1 ≤ s) :
    0 ≤ (s * c.L * c.Q - 3 ^ annulus s * c.L * c.Q) / (c.B * 3 ^ annulus s) := by
  have := annulus_le s hs
  have hB : (0:ℝ) < c.B := by exact_mod_cast c.hB
  apply div_nonneg _ (by positivity)
  have : (0:ℝ) ≤ c.L * c.Q := by positivity
  nlinarith

lemma roff_arg_eq (s : ℝ) : (s * c.L * c.Q - 3 ^ annulus s * c.L * c.Q) / (c.B * 3 ^ annulus s) =
    (s - 3 ^ annulus s) * (c.L * c.Q / (c.B * 3 ^ annulus s)) := by
  ring

lemma M_le : (c.M : ℝ) ≤ 2 * c.L * c.Q / c.B + 1 := by
  unfold M
  have hB : (0:ℝ) < c.B := by exact_mod_cast c.hB
  push_cast
  have := Nat.cast_div_le (α := ℝ) (m := 2 * c.L * c.Q) (n := c.B)
  push_cast at this
  linarith

/-- Growth of the bucket index. -/
lemma bkt_growth {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ 3 * x) :
    (c.bkt y : ℝ) - c.bkt x ≤ (y - x) * (c.L * c.Q / (c.B * 3 ^ annulus x)) + 2 := by
  have hB : (0:ℝ) < c.B := by exact_mod_cast c.hB
  have hL : (0:ℝ) < c.L := by exact_mod_cast c.hL
  have hQ : (0:ℝ) < c.Q := by exact_mod_cast c.hQ
  set j := annulus x
  have hj1 := annulus_le x hx
  have hj2 := annulus_lt x (by linarith)
  have hyl := annulus_lt y (by linarith)
  have hy1 : 1 ≤ y := by linarith
  have hjy := annulus_mono hx hxy
  have hjy2 : annulus y ≤ j + 1 := by
    by_contra h; push_neg at h
    have h1 : (3:ℝ) ^ (j + 2) ≤ 3 ^ annulus y := pow_le_pow_right₀ (by norm_num) h
    have h2 := annulus_le y hy1
    have : (3:ℝ) ^ (j + 2) = 3 * 3 ^ (j + 1) := by ring
    linarith
  set κ : ℝ := (c.L : ℝ) * c.Q / (c.B * 3 ^ j) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  -- floor bounds
  have rx_lo : (x - 3 ^ j) * κ - 1 < c.roff x := by
    unfold roff
    rw [roff_arg_eq]
    have := Nat.lt_floor_add_one ((x - 3 ^ annulus x) * (c.L * c.Q / (c.B * 3 ^ annulus x)))
    simp only [j, κ] at *
    linarith
  rcases Nat.lt_or_eq_of_le hjy with h | h
  · -- crossing into annulus j+1
    have hy' : annulus y = j + 1 := by omega
    have ry : (c.roff y : ℝ) ≤ (y - 3 ^ (j + 1)) * κ := by
      unfold roff
      rw [roff_arg_eq, hy']
      have h0 : 0 ≤ (y - 3 ^ (j + 1)) * (c.L * c.Q / (c.B * 3 ^ (j + 1))) := by
        have := annulus_le y hy1; rw [hy'] at this
        apply mul_nonneg (by linarith) (by positivity)
      refine (Nat.floor_le h0).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by have := annulus_le y hy1; rw [hy'] at this; linarith)
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hB.le
    rw [bkt_eq, bkt_eq, hy']
    push_cast
    have hM := c.M_le
    have e : 2 * (c.L:ℝ) * c.Q / c.B = (3 ^ (j + 1) - 3 ^ j) * κ := by
      simp only [κ]; field_simp; ring
    nlinarith
  · rw [bkt_eq, bkt_eq, ← h]
    have ry : (c.roff y : ℝ) ≤ (y - 3 ^ j) * κ := by
      unfold roff
      rw [roff_arg_eq, ← h]
      exact Nat.floor_le (mul_nonneg (by linarith) hκ0)
    push_cast
    nlinarith

/-- Same bucket ⇒ close sums. -/
lemma bkt_close {s1 s2 : ℝ} (h1 : 1 ≤ s1) (h2 : 1 ≤ s2) (h : c.bkt s1 = c.bkt s2) :
    annulus s1 = annulus s2 ∧ |s1 - s2| * c.L * c.Q < c.B * 3 ^ annulus s1 := by
  have ha := c.bkt_ann s1 s2 (by linarith) (by linarith) h
  refine ⟨ha, ?_⟩
  have hr : c.roff s1 = c.roff s2 := by
    rw [bkt_eq, bkt_eq, ha] at h; omega
  have hB : (0:ℝ) < c.B := by exact_mod_cast c.hB
  have hL : (0:ℝ) < c.L := by exact_mod_cast c.hL
  have hQ : (0:ℝ) < c.Q := by exact_mod_cast c.hQ
  unfold roff at hr
  rw [roff_arg_eq, roff_arg_eq, ← ha] at hr
  set j := annulus s1
  set κ : ℝ := (c.L : ℝ) * c.Q / (c.B * 3 ^ j)
  have hκ : 0 < κ := by positivity
  have a1 := annulus_le s1 h1
  have a2 := annulus_le s2 h2; rw [← ha] at a2
  have f1 := Nat.floor_le (mul_nonneg (by linarith : (0:ℝ) ≤ s1 - 3 ^ j) hκ.le)
  have f2 := Nat.lt_floor_add_one ((s1 - 3 ^ j) * κ)
  have f3 := Nat.floor_le (mul_nonneg (by linarith : (0:ℝ) ≤ s2 - 3 ^ j) hκ.le)
  have f4 := Nat.lt_floor_add_one ((s2 - 3 ^ j) * κ)
  rw [hr] at f1 f2
  have hlt : |s1 - s2| * κ < 1 := by
    rw [← abs_of_pos hκ, ← abs_mul, abs_lt]
    constructor <;> nlinarith
  have e : |s1 - s2| * c.L * c.Q = |s1 - s2| * κ * (c.B * 3 ^ j) := by
    simp only [κ]; field_simp
  rw [e]
  have : 0 < c.B * (3:ℝ) ^ j := by positivity
  nlinarith

lemma telescope2 (f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range N, (f (i + 2) - f i) = f N + f (N + 1) - f 0 - f 1 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

/-- Straddle count along an arithmetic progression of left ends. -/
lemma straddle_count (p0 w : ℝ) (hp0 : 1 ≤ p0) (hw : 0 < w)
    (hwj : w * (c.L * c.Q) ≤ 3 ^ annulus p0) (hlen : (c.Q + 1 : ℝ) * w ≤ 2 * p0) :
    (((Finset.range c.Q).filter (fun i : ℕ => c.bkt (p0 + (i:ℝ) * w) < c.bkt (p0 + ((i:ℝ) + 2) * w))).card : ℝ)
      ≤ 2 * (c.Q + 1) / c.B + 4 := by
  have hB : (0:ℝ) < c.B := by exact_mod_cast c.hB
  have hL : (0:ℝ) < c.L := by exact_mod_cast c.hL
  have hQ : (0:ℝ) < c.Q := by exact_mod_cast c.hQ
  set f : ℕ → ℝ := fun i => (c.bkt (p0 + i * w) : ℝ)
  have hmono : ∀ i j : ℕ, i ≤ j → f i ≤ f j := by
    intro i j hij
    simp only [f]
    have : (i:ℝ) * w ≤ j * w := mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hw.le
    exact_mod_cast c.bkt_mono (by have : 0 ≤ (i:ℝ) * w := by positivity
                                  linarith) (by linarith)
  have hcount : (((Finset.range c.Q).filter
      (fun i : ℕ => c.bkt (p0 + (i:ℝ) * w) < c.bkt (p0 + ((i:ℝ) + 2) * w))).card : ℝ) ≤
      ∑ i ∈ Finset.range c.Q, (f (i + 2) - f i) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    split_ifs with h
    · simp only [f]; push_cast
      have : (c.bkt (p0 + i * w) : ℝ) + 1 ≤ c.bkt (p0 + (i + 2) * w) := by exact_mod_cast h
      linarith
    · simp only [f]
      have := hmono i (i + 2) (by omega)
      simp only [f] at this; push_cast at this ⊢; linarith
  rw [telescope2] at hcount
  have h1 := hmono 0 1 (by omega)
  have h2 := hmono c.Q (c.Q + 1) (by omega)
  have hg : f (c.Q + 1) - f 0 ≤ (c.Q + 1) / c.B + 2 := by
    simp only [f]
    have := c.bkt_growth (x := p0 + (0:ℕ) * w) (y := p0 + ((c.Q + 1 : ℕ) : ℝ) * w)
      (by simp; linarith) (by push_cast; nlinarith) (by push_cast; nlinarith)
    simp only [CharP.cast_eq_zero, zero_mul, add_zero] at this ⊢
    refine this.trans ?_
    push_cast
    have e : (p0 + (c.Q + 1) * w - p0) * (c.L * c.Q / (c.B * 3 ^ annulus p0)) =
        (c.Q + 1) * (w * (c.L * c.Q)) / (c.B * 3 ^ annulus p0) := by ring
    rw [e]
    have : (c.Q + 1) * (w * (c.L * c.Q)) / (c.B * 3 ^ annulus p0) ≤ (c.Q + 1) / c.B := by
      rw [div_le_div_iff₀ (by positivity) hB]
      have := mul_le_mul_of_nonneg_left hwj (by positivity : (0:ℝ) ≤ (c.Q + 1))
      nlinarith
    linarith
  have : 2 * ((c.Q:ℝ) + 1) / c.B = 2 * ((c.Q + 1) / c.B) := by ring
  linarith

end Cfg
end RL
end Basis
