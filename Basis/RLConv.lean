import Basis.RLVert

/-! # Convolution error of an input pair (b1). -/

open MeasureTheory

noncomputable section
namespace Basis
namespace RL
namespace Cfg
open Classical
variable (c : Cfg)

lemma mass_decomp {k : ℕ} (a : Fin (c.nIn k)) (Rl Rr : Step) (hl : Rl.lo ≤ Rl.hi) (hr : Rr.lo ≤ Rr.hi)
    (hlh : (c.inp k a).lo ≤ (c.inp k a).hi)
    (h : ∀ g s, (c.inp k a).conv g s = Rl.conv g s + Rr.conv g s +
        ∑ m ∈ c.usedSet k a, (c.mac a m).step.conv g s)
    (hm : ∀ m, (c.mac a m).step.lo ≤ (c.mac a m).step.hi) :
    (c.inp k a).mass = Rl.mass + Rr.mass + ∑ m ∈ c.usedSet k a, (c.mac a m).step.mass := by
  set g : Step := ⟨0, 1, 1⟩
  have hg : g.lo ≤ g.hi := by simp [g]
  have hgm : g.mass = 1 := by simp [g, Step.mass]
  have e := congrArg (fun f : ℝ → ℝ => ∫ s, f s) (funext (h g))
  have i1 : Integrable (fun s => Rl.conv g s + Rr.conv g s) :=
    (Step.conv_integrable _ _).add (Step.conv_integrable _ _)
  have i2 : Integrable (fun s => ∑ m ∈ c.usedSet k a, (c.mac a m).step.conv g s) :=
    integrable_finsetSum _ fun m _ => Step.conv_integrable _ _
  rw [Step.integral_conv _ _ hlh hg, integral_add i1 i2,
    integral_add (Step.conv_integrable _ _) (Step.conv_integrable _ _),
    integral_finsetSum _ fun m _ => Step.conv_integrable _ _, Step.integral_conv _ _ hl hg,
    Step.integral_conv _ _ hr hg] at e
  rw [Finset.sum_congr rfl fun m _ => Step.integral_conv _ _ (hm m) hg] at e
  simp only [hgm, mul_one] at e
  linarith

lemma mac_step_le {k : ℕ} (a : Fin (c.nIn k)) (m : Fin (2 * c.L)) :
    (c.mac a m).step.lo ≤ (c.mac a m).step.hi := by
  rw [mac_step]; dsimp only; rw [xm_succ]
  have : (0:ℝ) < 3 ^ k / c.L := by have := c.hL; positivity
  linarith

/-- the `L¹` error of one input pair -/
def perr (ω : c.Ω) {k l : ℕ} (a : Fin (c.nIn k)) (b : Fin (c.nIn l)) : ℝ :=
  ∫ s, |(c.inp k a).conv (c.inp l b) s -
    ∑ x ∈ c.ch a, ∑ y ∈ c.ch b, (c.vstep ω x).conv (c.vstep ω y) s|

/-- the macro-pair error -/
def merr (ω : c.Ω) {k l : ℕ} (a : Fin (c.nIn k)) (b : Fin (c.nIn l)) (m m' : Fin (2 * c.L)) : ℝ :=
  ∫ s, |(c.mac a m).step.conv (c.mac b m').step s -
    ∑ j : Fin c.t, ∑ j' : Fin c.t, Ysum c.n (c.mac a m) (c.mac b m') j j' ω s|

lemma Ysum_integrable' {t : ℕ} (n : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {Q : ℕ} [NeZero Q]
    (A B : Mac ι Q t) (ω : ι → ZMod Q) :
    Integrable (fun s => ∑ j : Fin t, ∑ j' : Fin t, Ysum n A B j j' ω s) :=
  integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun j' _ => Ysum_integrable n A B j j' ω

theorem perr_le (ω : c.Ω) {k l : ℕ} (a : Fin (c.nIn k)) (b : Fin (c.nIn l))
    (hka : 3 ^ k ≤ (c.inp k a).lo) (hla : (c.inp k a).lo ≤ (c.inp k a).hi)
    (hha : (c.inp k a).hi ≤ 3 ^ (k + 1)) (hda : 0 ≤ (c.inp k a).ht)
    (hkb : 3 ^ l ≤ (c.inp l b).lo) (hlb : (c.inp l b).lo ≤ (c.inp l b).hi)
    (hhb : (c.inp l b).hi ≤ 3 ^ (l + 1)) (hdb : 0 ≤ (c.inp l b).ht) :
    c.perr ω a b ≤ 2 * (3 ^ k / c.L) * (c.inp k a).ht * (c.inp l b).mass +
      (c.inp k a).mass * (2 * (3 ^ l / c.L) * (c.inp l b).ht) +
      ∑ m ∈ c.usedSet k a, ∑ m' ∈ c.usedSet l b, c.merr ω a b m m' := by
  obtain ⟨Rla, Rra, hla1, hra1, hla2, hra2, hlen_a, hconv_a, -⟩ := c.input_decomp a hka hla hha
  obtain ⟨Rlb, Rrb, hlb1, hrb1, hlb2, hrb2, hlen_b, hconv_b, -⟩ := c.input_decomp b hkb hlb hhb
  set Ua := c.usedSet k a
  set Ub := c.usedSet l b
  set A := fun m => (c.mac a m).step
  set B := fun m' => (c.mac b m').step
  set Y := fun (m m' : Fin (2 * c.L)) s =>
    ∑ j : Fin c.t, ∑ j' : Fin c.t, Ysum c.n (c.mac a m) (c.mac b m') j j' ω s
  have hAd : ∀ m, (A m).ht = (c.inp k a).ht := fun m => by simp [A, mac_step]
  have hBd : ∀ m, (B m).ht = (c.inp l b).ht := fun m => by simp [B, mac_step]
  -- pointwise identity
  have hid : ∀ s, (c.inp k a).conv (c.inp l b) s - ∑ x ∈ c.ch a, ∑ y ∈ c.ch b,
      (c.vstep ω x).conv (c.vstep ω y) s =
      Rla.conv (c.inp l b) s + Rra.conv (c.inp l b) s +
      ∑ m ∈ Ua, (Rlb.conv (A m) s + Rrb.conv (A m) s) +
      ∑ m ∈ Ua, ∑ m' ∈ Ub, ((A m).conv (B m') s - Y m m' s) := by
    intro s
    rw [c.sum_pair ω a b s, hconv_a (c.inp l b) s]
    have : ∀ m, (A m).conv (c.inp l b) s = Rlb.conv (A m) s + Rrb.conv (A m) s +
        ∑ m' ∈ Ub, (A m).conv (B m') s := by
      intro m
      rw [Step.conv_comm, hconv_b (A m) s]
      congr 1
      exact Finset.sum_congr rfl fun m' _ => Step.conv_comm _ _ _
    simp only [A] at this
    rw [Finset.sum_congr rfl fun m _ => this m]
    simp only [Y, A, B, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have hn0 : ∀ (X Z : Step), 0 ≤ X.ht → 0 ≤ Z.ht → ∀ s, 0 ≤ X.conv Z s :=
    fun X Z hX hZ s => Step.conv_nonneg hX hZ s
  -- pointwise bound
  set Bd : ℝ → ℝ := fun s => Rla.conv (c.inp l b) s + Rra.conv (c.inp l b) s +
      ∑ m ∈ Ua, (Rlb.conv (A m) s + Rrb.conv (A m) s) +
      ∑ m ∈ Ua, ∑ m' ∈ Ub, |(A m).conv (B m') s - Y m m' s|
  have hpt : ∀ s, |(c.inp k a).conv (c.inp l b) s - ∑ x ∈ c.ch a, ∑ y ∈ c.ch b,
      (c.vstep ω x).conv (c.vstep ω y) s| ≤ Bd s := by
    intro s
    rw [hid s]
    have h1 := hn0 Rla (c.inp l b) (by rw [hla1]; exact hda) hdb s
    have h2 := hn0 Rra (c.inp l b) (by rw [hra1]; exact hda) hdb s
    have h3 : 0 ≤ ∑ m ∈ Ua, (Rlb.conv (A m) s + Rrb.conv (A m) s) :=
      Finset.sum_nonneg fun m _ => add_nonneg (hn0 _ _ (by rw [hlb1]; exact hdb) (by rw [hAd]; exact hda) s)
        (hn0 _ _ (by rw [hrb1]; exact hdb) (by rw [hAd]; exact hda) s)
    calc _ ≤ |Rla.conv (c.inp l b) s + Rra.conv (c.inp l b) s +
          ∑ m ∈ Ua, (Rlb.conv (A m) s + Rrb.conv (A m) s)| +
          |∑ m ∈ Ua, ∑ m' ∈ Ub, ((A m).conv (B m') s - Y m m' s)| := abs_add_le _ _
      _ ≤ _ := by
          simp only [Bd]
          rw [abs_of_nonneg (by linarith)]
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
          exact Finset.abs_sum_le_sum_abs _ _
  -- integrability
  have hYi : ∀ m m', Integrable (fun s => (A m).conv (B m') s - Y m m' s) := fun m m' =>
    (Step.conv_integrable _ _).sub (Ysum_integrable' c.n _ _ ω)
  have hBi1 : Integrable (fun s => Rla.conv (c.inp l b) s + Rra.conv (c.inp l b) s) :=
    (Step.conv_integrable _ _).add (Step.conv_integrable _ _)
  have hBi2 : Integrable (fun s => ∑ m ∈ Ua, (Rlb.conv (A m) s + Rrb.conv (A m) s)) :=
    integrable_finsetSum _ fun m _ => (Step.conv_integrable _ _).add (Step.conv_integrable _ _)
  have hBi3 : Integrable (fun s => ∑ m ∈ Ua, ∑ m' ∈ Ub, |(A m).conv (B m') s - Y m m' s|) :=
    integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun m' _ => (hYi m m').abs
  have hBi12 : Integrable (fun s => Rla.conv (c.inp l b) s + Rra.conv (c.inp l b) s +
      ∑ m ∈ Ua, (Rlb.conv (A m) s + Rrb.conv (A m) s)) := hBi1.add hBi2
  have hBdi : Integrable Bd := hBi12.add hBi3
  have hEi : Integrable (fun s => |(c.inp k a).conv (c.inp l b) s - ∑ x ∈ c.ch a, ∑ y ∈ c.ch b,
      (c.vstep ω x).conv (c.vstep ω y) s|) := by
    refine Integrable.abs ((Step.conv_integrable _ _).sub ?_)
    exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => Step.conv_integrable _ _
  have hmono := integral_mono hEi hBdi hpt
  unfold perr
  refine hmono.trans ?_
  -- compute the integral of the bound
  have hmA : ∀ m, (A m).lo ≤ (A m).hi := fun m => c.mac_step_le a m
  have e1 := integral_add hBi12 hBi3
  have e2 := integral_add hBi1 hBi2
  have e3 := integral_add (Step.conv_integrable Rla (c.inp l b)) (Step.conv_integrable Rra (c.inp l b))
  have e4 : ∫ s, ∑ m ∈ Ua, (Rlb.conv (A m) s + Rrb.conv (A m) s) =
      ∑ m ∈ Ua, (Rlb.mass * (A m).mass + Rrb.mass * (A m).mass) := by
    rw [integral_finsetSum (f := fun m s => Rlb.conv (A m) s + Rrb.conv (A m) s) _
      fun m _ => (Step.conv_integrable _ _).add (Step.conv_integrable _ _)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_add (Step.conv_integrable _ _) (Step.conv_integrable _ _),
      Step.integral_conv _ _ hlb2 (hmA m), Step.integral_conv _ _ hrb2 (hmA m)]
  have e5 : ∫ s, ∑ m ∈ Ua, ∑ m' ∈ Ub, |(A m).conv (B m') s - Y m m' s| =
      ∑ m ∈ Ua, ∑ m' ∈ Ub, c.merr ω a b m m' := by
    rw [integral_finsetSum (f := fun m s => ∑ m' ∈ Ub, |(A m).conv (B m') s - Y m m' s|) _
      fun m _ => integrable_finsetSum _ fun m' _ => (hYi m m').abs]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_finsetSum (f := fun m' s => |(A m).conv (B m') s - Y m m' s|) _
      fun m' _ => (hYi m m').abs]
    rfl
  simp only [Bd]
  rw [e1, e2, e3, e4, e5, Step.integral_conv _ _ hla2 hlb, Step.integral_conv _ _ hra2 hlb]
  -- masses
  have hma := c.mass_decomp a Rla Rra hla2 hra2 hla hconv_a (c.mac_step_le a)
  have hmb := c.mass_decomp b Rlb Rrb hlb2 hrb2 hlb hconv_b (c.mac_step_le b)
  have hmAnn : ∀ m, 0 ≤ (A m).mass := fun m => Step.mass_nonneg _ (by rw [hAd]; exact hda) (hmA m)
  have hR : Rla.mass + Rra.mass ≤ 2 * (3 ^ k / c.L) * (c.inp k a).ht := by
    simp only [Step.mass, hla1, hra1]; nlinarith
  have hRb : Rlb.mass + Rrb.mass ≤ 2 * (3 ^ l / c.L) * (c.inp l b).ht := by
    simp only [Step.mass, hlb1, hrb1]; nlinarith
  have hRa0 : 0 ≤ Rla.mass := Step.mass_nonneg _ (by rw [hla1]; exact hda) hla2
  have hRr0 : 0 ≤ Rra.mass := Step.mass_nonneg _ (by rw [hra1]; exact hda) hra2
  have hRlb0 : 0 ≤ Rlb.mass := Step.mass_nonneg _ (by rw [hlb1]; exact hdb) hlb2
  have hRrb0 : 0 ≤ Rrb.mass := Step.mass_nonneg _ (by rw [hrb1]; exact hdb) hrb2
  have hsumA : ∑ m ∈ Ua, (A m).mass ≤ (c.inp k a).mass := by
    simp only [A]; rw [hma]; linarith
  have hmb0 : 0 ≤ (c.inp l b).mass := Step.mass_nonneg _ hdb hlb
  have t2 : ∑ m ∈ Ua, (Rlb.mass * (A m).mass + Rrb.mass * (A m).mass) ≤
      (c.inp k a).mass * (2 * (3 ^ l / c.L) * (c.inp l b).ht) := by
    rw [show ∑ m ∈ Ua, (Rlb.mass * (A m).mass + Rrb.mass * (A m).mass) =
      (Rlb.mass + Rrb.mass) * ∑ m ∈ Ua, (A m).mass by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring]
    have h0 : 0 ≤ ∑ m ∈ Ua, (A m).mass := Finset.sum_nonneg fun m _ => hmAnn m
    calc (Rlb.mass + Rrb.mass) * ∑ m ∈ Ua, (A m).mass ≤ (2 * (3 ^ l / c.L) * (c.inp l b).ht) *
          (c.inp k a).mass := mul_le_mul hRb hsumA h0 (by positivity)
      _ = _ := by ring
  have t1 : Rla.mass * (c.inp l b).mass + Rra.mass * (c.inp l b).mass ≤
      2 * (3 ^ k / c.L) * (c.inp k a).ht * (c.inp l b).mass := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right hR hmb0
  linarith

lemma inv3_pow_unit (k : ℕ) : IsUnit (c.inv3 ^ k) := by
  apply IsUnit.pow
  exact isUnit_iff_exists_inv.2 ⟨3, by rw [mul_comm]; exact c.three_mul_inv3⟩

lemma three_pow_inv3 (r l : ℕ) : (3 : ZMod c.Q) ^ r * c.inv3 ^ (l + r) = c.inv3 ^ l := by
  rw [pow_add, ← mul_assoc, mul_comm ((3 : ZMod c.Q) ^ r), mul_assoc, ← mul_pow, three_mul_inv3,
    one_pow, mul_one]

lemma cidx_inj {k : ℕ} (a : Fin (c.nIn k)) (m : Fin (2 * c.L)) :
    Function.Injective (fun j => c.cidx a m j) := by
  intro j j' h
  simp only [cidx, Prod.mk.injEq] at h
  exact h.2.2.2

lemma slot_inj {k : ℕ} {a a' : Fin (c.nIn k)} (h : c.slot a = c.slot a') : a = a' := by
  unfold slot at h; exact Fin.castLE_injective _ h

/-- Average macro-pair error (from `macro_pair`). -/
theorem avg_merr {k l : ℕ} (r : ℕ) (hkl : k = l + r) (hr : r ≤ c.R)
    (a : Fin (c.nIn k)) (b : Fin (c.nIn l)) (hda : 0 ≤ (c.inp k a).ht) (hdb : 0 ≤ (c.inp l b).ht)
    (m m' : Fin (2 * c.L)) (hQn : (c.Q:ℝ) ≤ 2 * c.n ^ 2) (ε : ℝ) (hε : 0 ≤ ε)
    (hnon : ∀ i j : Fin c.tl, i ≠ j →
      ((((c.S i) ×ˢ (c.S j)).filter (fun p => ¬ Ret (c.S i) (c.S j) p.1 p.2)).card : ℝ) ≤ ε * c.n ^ 2) :
    avg (fun ω : c.Ω => c.merr ω a b m m') ≤
      (2 / c.t + 2 * ε + 16 * (3 ^ r + 1) / √(c.t:ℝ)) *
        ((c.mac a m).mass * (c.mac b m').mass) := by
  subst hkl
  have hL : (0:ℝ) < c.L := by exact_mod_cast c.hL
  have hQ : (0:ℝ) < c.Q := by exact_mod_cast c.hQ
  unfold merr
  apply macro_pair c.n r c.hn c.ht (c.mac a m) (c.mac b m') (c.wk_pos l)
  · simp only [mac, wk]; push_cast; ring
  · show c.xm (l + r) m + c.xm l m' = c.wk l * ((3 ^ r * (c.L * c.Q + m * c.Q) + (c.L * c.Q + m' * c.Q) : ℕ) : ℤ)
    simp only [xm, wk]; push_cast; field_simp; ring
  · exact c.three_pow_inv3 r l
  · exact c.inv3_pow_unit l
  · exact hda
  · exact hdb
  · intro j; exact c.hS _
  · intro j; exact c.hS _
  · exact hQn
  · exact c.cidx_inj a m
  · exact c.cidx_inj b m'
  · exact hε
  · intro j j' hne
    apply hnon
    intro hlab
    obtain ⟨h1, h2, h3, h4⟩ := c.lab_inj hlab
    apply hne
    have hP := c.hP
    have hr0 : r = 0 := by
      have h5 : Nat.ModEq c.P (l + r) (l + 0) := by simpa [Nat.ModEq] using h4
      have h6 := Nat.ModEq.add_left_cancel' l h5
      have h7 : r % c.P = 0 := by simpa [Nat.ModEq] using h6
      rw [Nat.mod_eq_of_lt (by omega)] at h7
      exact h7
    subst hr0
    show c.cidx a m j = c.cidx b m' j'
    simp only [cidx]
    rw [c.slot_inj h1, h2, h3]
    rfl

lemma sqrt3_pow_sq (k : ℕ) : (√3 : ℝ) ^ k * √3 ^ k = 3 ^ k := by
  rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]

lemma sqrt3_pow_pos (k : ℕ) : (0:ℝ) < √3 ^ k := by positivity

section GoodBounds
variable {β0 B0 : ℝ} {k : ℕ} {a : Fin (c.nIn k)} (hg : (c.inp k a).Good k β0 B0) (hβ : 0 < β0)
include hg hβ

lemma good_ht_nonneg : 0 ≤ (c.inp k a).ht := by
  obtain ⟨_, _, _, h1, _⟩ := hg
  have := sqrt3_pow_pos k
  by_contra h; push_neg at h
  have : (c.inp k a).ht * √3 ^ k < 0 := mul_neg_of_neg_of_pos h this
  linarith

lemma good_pow_ht : 3 ^ k * (c.inp k a).ht ≤ B0 * √3 ^ k := by
  obtain ⟨_, _, _, _, h2⟩ := hg
  rw [← sqrt3_pow_sq]
  have := sqrt3_pow_pos k
  nlinarith

lemma good_mass : (c.inp k a).mass ≤ 2 * B0 * √3 ^ k := by
  have hd := c.good_ht_nonneg hg hβ
  have hp := c.good_pow_ht hg hβ
  obtain ⟨h0, h1, h2, _, _⟩ := hg
  unfold Step.mass
  have : (c.inp k a).hi - (c.inp k a).lo ≤ 2 * 3 ^ k := by rw [pow_succ] at h2; linarith
  nlinarith

lemma good_mac_mass (m : Fin (2 * c.L)) : (c.mac a m).mass ≤ B0 * √3 ^ k / c.L := by
  have hp := c.good_pow_ht hg hβ
  have hL : (0:ℝ) < c.L := by exact_mod_cast c.hL
  have hQ : (0:ℝ) < c.Q := by exact_mod_cast c.hQ
  unfold Mac.mass mac wk
  dsimp only
  rw [le_div_iff₀ hL]
  have : (c.inp k a).ht * c.Q * (3 ^ k / (c.L * c.Q)) * c.L = 3 ^ k * (c.inp k a).ht := by
    field_simp
  linarith

lemma good_mac_mass_nonneg (m : Fin (2 * c.L)) : 0 ≤ (c.mac a m).mass := by
  have hd := c.good_ht_nonneg hg hβ
  unfold Mac.mass mac; dsimp only
  have := c.wk_pos k
  positivity

end GoodBounds

lemma usedSet_card (k : ℕ) (a : Fin (c.nIn k)) : ((c.usedSet k a).card : ℝ) ≤ 2 * c.L := by
  have : (c.usedSet k a).card ≤ 2 * c.L := (Finset.card_filter_le _ _).trans (by simp)
  exact_mod_cast this

/-- Annulus-pair convolution error. -/
def convK (ω : c.Ω) (k l : ℕ) : ℝ := ∑ a : Fin (c.nIn k), ∑ b : Fin (c.nIn l), c.perr ω a b

theorem avg_convK {β0 B0 : ℝ} (hβ : 0 < β0) (hB0 : 0 ≤ B0) (hgood : ∀ k a, (c.inp k a).Good k β0 B0)
    {k l : ℕ} (r : ℕ) (hkl : k = l + r) (hr : r ≤ c.R)
    (hQn : (c.Q:ℝ) ≤ 2 * c.n ^ 2) (ε : ℝ) (hε : 0 ≤ ε)
    (hnon : ∀ i j : Fin c.tl, i ≠ j →
      ((((c.S i) ×ˢ (c.S j)).filter (fun p => ¬ Ret (c.S i) (c.S j) p.1 p.2)).card : ℝ) ≤ ε * c.n ^ 2) :
    avg (fun ω => c.convK ω k l) ≤
      c.K ^ 2 * ((4 * B0 ^ 2) * (2 / c.L + (2 / c.t + 2 * ε + 16 * (3 ^ c.R + 1) / √(c.t:ℝ))) *
        (√3 ^ k * √3 ^ l)) := by
  have hL : (0:ℝ) < c.L := by exact_mod_cast c.hL
  have ht : (0:ℝ) < c.t := by exact_mod_cast c.ht
  set γ := 2 / (c.t:ℝ) + 2 * ε + 16 * (3 ^ c.R + 1) / √(c.t:ℝ)
  have hγr : 2 / (c.t:ℝ) + 2 * ε + 16 * (3 ^ r + 1) / √(c.t:ℝ) ≤ γ := by
    have : (3:ℝ) ^ r ≤ 3 ^ c.R := pow_le_pow_right₀ (by norm_num) hr
    have hs : 0 < √(c.t:ℝ) := Real.sqrt_pos.2 ht
    simp only [γ]; gcongr
  have hγ0 : 0 ≤ γ := by positivity
  have hk := sqrt3_pow_pos k
  have hl := sqrt3_pow_pos l
  set T := (4 * B0 ^ 2) * (2 / c.L + γ) * (√3 ^ k * √3 ^ l)
  have hpair : ∀ (a : Fin (c.nIn k)) (b : Fin (c.nIn l)), avg (fun ω => c.perr ω a b) ≤ T := by
    intro a b
    have ga := hgood k a; have gb := hgood l b
    obtain ⟨hka, hla, hha, -, -⟩ := ga
    obtain ⟨hkb, hlb, hhb, -, -⟩ := gb
    have hda := c.good_ht_nonneg (hgood k a) hβ
    have hdb := c.good_ht_nonneg (hgood l b) hβ
    have h1 := avg_mono (fun ω => c.perr_le ω a b hka hla.le hha hda hkb hlb.le hhb hdb)
    refine h1.trans ?_
    rw [avg_add', avg_const, avg_sum]
    simp_rw [avg_sum]
    have hmerr : ∀ m m', avg (fun ω => c.merr ω a b m m') ≤ γ * ((B0 * √3 ^ k / c.L) * (B0 * √3 ^ l / c.L)) := by
      intro m m'
      refine (c.avg_merr r hkl hr a b hda hdb m m' hQn ε hε hnon).trans ?_
      have hm1 := c.good_mac_mass (hgood k a) hβ m
      have hm2 := c.good_mac_mass (hgood l b) hβ m'
      have hm1' := c.good_mac_mass_nonneg (hgood k a) hβ m
      have hm2' := c.good_mac_mass_nonneg (hgood l b) hβ m'
      calc _ ≤ γ * ((c.mac a m).mass * (c.mac b m').mass) :=
            mul_le_mul_of_nonneg_right hγr (mul_nonneg hm1' hm2')
        _ ≤ _ := by gcongr
    have hsum : ∑ m ∈ c.usedSet k a, ∑ m' ∈ c.usedSet l b, avg (fun ω => c.merr ω a b m m') ≤
        (2 * c.L) * (2 * c.L) * (γ * ((B0 * √3 ^ k / c.L) * (B0 * √3 ^ l / c.L))) := by
      calc _ ≤ ∑ m ∈ c.usedSet k a, ∑ m' ∈ c.usedSet l b,
            γ * ((B0 * √3 ^ k / c.L) * (B0 * √3 ^ l / c.L)) :=
            Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun m' _ => hmerr m m'
        _ = (c.usedSet k a).card * ((c.usedSet l b).card *
            (γ * ((B0 * √3 ^ k / c.L) * (B0 * √3 ^ l / c.L)))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
            have u1 := c.usedSet_card k a; have u2 := c.usedSet_card l b
            have h0 : 0 ≤ γ * ((B0 * √3 ^ k / c.L) * (B0 * √3 ^ l / c.L)) := by positivity
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul u1 u2 (by positivity)
              (by positivity)) h0
    have hdet : 2 * (3 ^ k / c.L) * (c.inp k a).ht * (c.inp l b).mass +
        (c.inp k a).mass * (2 * (3 ^ l / c.L) * (c.inp l b).ht) ≤
        8 * B0 ^ 2 / c.L * (√3 ^ k * √3 ^ l) := by
      have p1 := c.good_pow_ht (hgood k a) hβ
      have p2 := c.good_pow_ht (hgood l b) hβ
      have m1 := c.good_mass (hgood k a) hβ
      have m2 := c.good_mass (hgood l b) hβ
      have m1' := Step.mass_nonneg _ hda hla.le
      have m2' := Step.mass_nonneg _ hdb hlb.le
      have e1 : 2 * (3 ^ k / c.L) * (c.inp k a).ht * (c.inp l b).mass =
          (2 / c.L) * (3 ^ k * (c.inp k a).ht) * (c.inp l b).mass := by ring
      have e2 : (c.inp k a).mass * (2 * (3 ^ l / c.L) * (c.inp l b).ht) =
          (2 / c.L) * (c.inp k a).mass * (3 ^ l * (c.inp l b).ht) := by ring
      rw [e1, e2]
      have hk3 : 0 ≤ 3 ^ k * (c.inp k a).ht := by positivity
      have hl3 : 0 ≤ 3 ^ l * (c.inp l b).ht := by positivity
      have q1 : (2 / c.L) * (3 ^ k * (c.inp k a).ht) * (c.inp l b).mass ≤
          (2 / c.L) * (B0 * √3 ^ k) * (2 * B0 * √3 ^ l) := by gcongr
      have q2 : (2 / c.L) * (c.inp k a).mass * (3 ^ l * (c.inp l b).ht) ≤
          (2 / c.L) * (2 * B0 * √3 ^ k) * (B0 * √3 ^ l) := by gcongr
      have e3 : 8 * B0 ^ 2 / c.L * (√3 ^ k * √3 ^ l) = (2 / c.L) * (B0 * √3 ^ k) * (2 * B0 * √3 ^ l) +
          (2 / c.L) * (2 * B0 * √3 ^ k) * (B0 * √3 ^ l) := by ring
      linarith
    have e4 : (2 * c.L) * (2 * c.L) * (γ * ((B0 * √3 ^ k / c.L) * (B0 * √3 ^ l / c.L))) =
        4 * B0 ^ 2 * γ * (√3 ^ k * √3 ^ l) := by field_simp; ring
    have e5 : T = 8 * B0 ^ 2 / c.L * (√3 ^ k * √3 ^ l) + 4 * B0 ^ 2 * γ * (√3 ^ k * √3 ^ l) := by
      simp only [T]; ring
    linarith
  unfold convK
  rw [avg_sum]
  simp_rw [avg_sum]
  have hT0 : 0 ≤ T := by positivity
  calc ∑ a : Fin (c.nIn k), ∑ b : Fin (c.nIn l), avg (fun ω => c.perr ω a b)
      ≤ ∑ _a : Fin (c.nIn k), ∑ _b : Fin (c.nIn l), T :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpair a b
    _ = (c.nIn k : ℝ) * ((c.nIn l : ℝ) * T) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ c.K * (c.K * T) := by
        have h1 : (c.nIn k : ℝ) ≤ c.K := by exact_mod_cast c.hnIn k
        have h2 : (c.nIn l : ℝ) ≤ c.K := by exact_mod_cast c.hnIn l
        gcongr
    _ = _ := by simp only [T]; ring

end Cfg
end RL
end Basis
