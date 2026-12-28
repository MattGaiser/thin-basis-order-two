import Basis.RLConv

/-! # cdf and mass fields of the replacement (b1). -/

noncomputable section
namespace Basis
namespace RL
namespace Cfg
open Classical
variable (c : Cfg)

lemma cells_mass_sum {k : ℕ} (a : Fin (c.nIn k)) (m : Fin (2 * c.L)) (ω : c.Ω) :
    ∑ j : Fin c.t, ∑ α ∈ (c.mac a m).S j, ((c.mac a m).cell c.n α (ω ((c.mac a m).e j))).mass =
      (c.mac a m).mass := by
  have hn : (0:ℝ) < c.n := by exact_mod_cast c.hn
  have ht : (0:ℝ) < c.t := by exact_mod_cast c.ht
  simp only [cell_mass, Finset.sum_const, nsmul_eq_mul]
  simp only [mac, c.hS]
  unfold Mac.cellH Mac.mass; dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma macro_cdf_err {k : ℕ} (a : Fin (c.nIn k)) (m : Fin (2 * c.L)) (ω : c.Ω) (hd : 0 ≤ (c.inp k a).ht)
    (x : ℝ) :
    |(c.mac a m).step.cdf x - ∑ j : Fin c.t, ∑ α ∈ (c.mac a m).S j,
      ((c.mac a m).cell c.n α (ω ((c.mac a m).e j))).cdf x| ≤ (c.mac a m).mass ∧
    ((x ≤ c.xm k m ∨ c.xm k (m + 1) ≤ x) →
      (c.mac a m).step.cdf x - ∑ j : Fin c.t, ∑ α ∈ (c.mac a m).S j,
        ((c.mac a m).cell c.n α (ω ((c.mac a m).e j))).cdf x = 0) := by
  set A := c.mac a m
  have hw := c.wk_pos k
  have hA : 0 < A.w := hw
  have h0 : 0 ≤ A.cellH c.n := by
    unfold Mac.cellH; simp only [A, mac]; have := c.hn; have := c.ht; positivity
  have hstep : A.step = ⟨c.xm k m, c.xm k (m + 1), (c.inp k a).ht⟩ := c.mac_step a m
  have hsl : A.step.lo ≤ A.step.hi := c.mac_step_le a m
  have hmass : A.step.mass = A.mass := by
    rw [hstep]; unfold Step.mass Mac.mass; simp only [A, mac, wk, xm_succ]
    have := c.hL; have := c.hQ; field_simp; ring
  have hcl : ∀ α b, (A.cell c.n α b).lo ≤ (A.cell c.n α b).hi := fun α b => cell_lo_lt c.n A hA α b
  have hsupp : ∀ α b, c.xm k m ≤ (A.cell c.n α b).lo ∧ (A.cell c.n α b).hi ≤ c.xm k (m + 1) := by
    intro α b
    have := cell_support c.n A hA α b
    have e : A.u + c.Q * A.w = c.xm k (m + 1) := by
      simp only [A, mac, wk, xm_succ]; have := c.hL; have := c.hQ; field_simp
    simp only [A, mac] at this e ⊢; rw [← e]; exact this
  set Sc := ∑ j : Fin c.t, ∑ α ∈ A.S j, (A.cell c.n α (ω (A.e j))).cdf x
  have hS0 : 0 ≤ Sc := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun α _ =>
    Step.cdf_nonneg _ h0 x
  have hSm : Sc ≤ A.mass := by
    rw [← c.cells_mass_sum a m ω]
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun α _ =>
      Step.cdf_le_mass _ h0 (hcl _ _) x
  have hc0 : 0 ≤ A.step.cdf x := Step.cdf_nonneg _ (by rw [hstep]; exact hd) x
  have hc1 : A.step.cdf x ≤ A.mass := hmass ▸ Step.cdf_le_mass _ (by rw [hstep]; exact hd) hsl x
  refine ⟨by rw [abs_le]; constructor <;> linarith, ?_⟩
  rintro (hx | hx)
  · have e1 : A.step.cdf x = 0 := Step.cdf_eq_zero _ (by rw [hstep]; exact hx)
    have e2 : Sc = 0 := Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun α _ =>
      Step.cdf_eq_zero _ (hx.trans (hsupp _ _).1)
    rw [e1, e2]; ring
  · have e1 : A.step.cdf x = A.mass := by
      rw [← hmass]; exact Step.cdf_eq_mass _ hsl (by rw [hstep]; exact hx)
    have e2 : Sc = A.mass := by
      rw [← c.cells_mass_sum a m ω]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun α _ =>
        Step.cdf_eq_mass _ (hcl _ _) ((hsupp _ _).2.trans hx)
    rw [e1, e2]; ring

lemma mac_mass_eq {k : ℕ} (a : Fin (c.nIn k)) (m : Fin (2 * c.L)) :
    (c.mac a m).mass = (c.inp k a).ht * (3 ^ k / c.L) := by
  unfold Mac.mass mac wk; dsimp only; have := c.hL; have := c.hQ; field_simp

theorem input_cdf_err (ω : c.Ω) {k : ℕ} (a : Fin (c.nIn k)) (hka : 3 ^ k ≤ (c.inp k a).lo)
    (hla : (c.inp k a).lo ≤ (c.inp k a).hi) (hha : (c.inp k a).hi ≤ 3 ^ (k + 1))
    (hd : 0 ≤ (c.inp k a).ht) (x : ℝ) :
    |(c.inp k a).cdf x - ∑ y ∈ c.ch a, (c.vstep ω y).cdf x| ≤ 3 * (c.inp k a).ht * (3 ^ k / c.L) := by
  obtain ⟨Rl, Rr, hl1, hr1, hl2, hr2, hlen, -, hcdf⟩ := c.input_decomp a hka hla hha
  rw [c.sum_ch_vstep ω a (fun st => st.cdf x), hcdf x]
  set E : Fin (2 * c.L) → ℝ := fun m => (c.mac a m).step.cdf x - ∑ j : Fin c.t,
    ∑ α ∈ (c.mac a m).S j, ((c.mac a m).cell c.n α (ω ((c.mac a m).e j))).cdf x
  have hid : Rl.cdf x + Rr.cdf x + ∑ m ∈ c.usedSet k a, (c.mac a m).step.cdf x -
      ∑ m ∈ c.usedSet k a, ∑ j : Fin c.t, ∑ α ∈ (c.mac a m).S j,
        ((c.mac a m).cell c.n α (ω ((c.mac a m).e j))).cdf x =
      Rl.cdf x + Rr.cdf x + ∑ m ∈ c.usedSet k a, E m := by
    simp only [E, Finset.sum_sub_distrib]; ring
  rw [hid]
  have hRl := Step.cdf_le_mass Rl (by rw [hl1]; exact hd) hl2 x
  have hRr := Step.cdf_le_mass Rr (by rw [hr1]; exact hd) hr2 x
  have hRl0 := Step.cdf_nonneg Rl (by rw [hl1]; exact hd) x
  have hRr0 := Step.cdf_nonneg Rr (by rw [hr1]; exact hd) x
  have hRm : Rl.mass + Rr.mass ≤ 2 * (3 ^ k / c.L) * (c.inp k a).ht := by
    unfold Step.mass; rw [hl1, hr1]; nlinarith
  -- at most one macro contributes
  have hE : |∑ m ∈ c.usedSet k a, E m| ≤ (c.inp k a).ht * (3 ^ k / c.L) := by
    set F := (c.usedSet k a).filter (fun m => E m ≠ 0)
    have hF1 : F.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro m hm m' hm'
      have hnz : ∀ m ∈ F, c.xm k m < x ∧ x < c.xm k (m + 1) := by
        intro m hm
        have hEm := (Finset.mem_filter.1 hm).2
        by_contra hc
        rw [not_and_or, not_lt, not_lt] at hc
        exact hEm ((c.macro_cdf_err a m ω hd x).2 hc)
      have h1 := hnz m hm; have h2 := hnz m' hm'
      have hmono : ∀ i j : ℕ, i ≤ j → c.xm k i ≤ c.xm k j := by
        intro i j hij; unfold xm
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : (i:ℝ) ≤ j := by exact_mod_cast hij
        have := c.hL; gcongr
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := hmono ((m : ℕ) + 1) m' (by rw [Fin.lt_def] at h; omega); linarith
      · have := hmono ((m' : ℕ) + 1) m (by rw [Fin.lt_def] at h; omega); linarith
    calc |∑ m ∈ c.usedSet k a, E m| ≤ ∑ m ∈ c.usedSet k a, |E m| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m ∈ F, |E m| := by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun m _ => by
            split_ifs with h <;> simp_all
      _ ≤ ∑ m ∈ F, (c.inp k a).ht * (3 ^ k / c.L) := Finset.sum_le_sum fun m _ => by
          rw [← c.mac_mass_eq a m]; exact (c.macro_cdf_err a m ω hd x).1
      _ = F.card * ((c.inp k a).ht * (3 ^ k / c.L)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * ((c.inp k a).ht * (3 ^ k / c.L)) := by
          have h0 : 0 ≤ (c.inp k a).ht * (3 ^ k / c.L) := by have := c.hL; positivity
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hF1) h0
      _ = _ := one_mul _
  calc |Rl.cdf x + Rr.cdf x + ∑ m ∈ c.usedSet k a, E m| ≤ |Rl.cdf x + Rr.cdf x| +
        |∑ m ∈ c.usedSet k a, E m| := abs_add_le _ _
    _ ≤ _ := by rw [abs_of_nonneg (by linarith)]; linarith

theorem input_mass (ω : c.Ω) {k : ℕ} (a : Fin (c.nIn k)) (hka : 3 ^ k ≤ (c.inp k a).lo)
    (hla : (c.inp k a).lo ≤ (c.inp k a).hi) (hha : (c.inp k a).hi ≤ 3 ^ (k + 1))
    (hd : 0 ≤ (c.inp k a).ht) :
    ∑ y ∈ c.ch a, (c.vstep ω y).mass ≤ (c.inp k a).mass := by
  obtain ⟨Rl, Rr, hl1, hr1, hl2, hr2, -, hconv, -⟩ := c.input_decomp a hka hla hha
  rw [c.sum_ch_vstep ω a (fun st => st.mass)]
  simp_rw [c.cells_mass_sum a _ ω]
  rw [c.mass_decomp a Rl Rr hl2 hr2 hla hconv (c.mac_step_le a)]
  have h1 := Step.mass_nonneg Rl (by rw [hl1]; exact hd) hl2
  have h2 := Step.mass_nonneg Rr (by rw [hr1]; exact hd) hr2
  have e : ∀ m, (c.mac a m).step.mass = (c.mac a m).mass := by
    intro m; rw [mac_step]; unfold Step.mass Mac.mass; simp only [mac, wk, xm_succ]
    have := c.hL; have := c.hQ; field_simp; ring
  simp_rw [e]; linarith

end Cfg
end RL
end Basis
