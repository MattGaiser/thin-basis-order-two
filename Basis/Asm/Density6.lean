import Basis.Asm.Density5

/-! # Density, part 6 (b2 helper): the four pair quantities of layer `i`
(`As` eligible outputs, `Bs` all outputs, `Cs` all inputs, `cv ψk ψk`), reindexing of `Gd`,
input sums for fresh/cut annuli, and the parent-nonedge bound. -/

namespace Basis
namespace Dens
open MeasureTheory Set Classical

variable {hRL : RLProp} {p : Par} {b : ℕ → ℕ}

/-- all layer-`i` input pairs on `D_k × D_l` -/
noncomputable def Cs (hRL : RLProp) (p : Par) (b : ℕ → ℕ) (i k l : ℕ) (s : ℝ) : ℝ :=
  ∑ a : Fin ((lay hRL p b i).nIn k), ∑ c : Fin ((lay hRL p b i).nIn l),
    ((lay hRL p b i).inp k a).conv ((lay hRL p b i).inp l c) s

/-- all layer-`i` output pairs on `D_k × D_l` -/
noncomputable def Bs (hRL : RLProp) (p : Par) (b : ℕ → ℕ) (i k l : ℕ) (s : ℝ) : ℝ :=
  ∑ x : Fin ((lay hRL p b i).o.nOut k), ∑ y : Fin ((lay hRL p b i).o.nOut l),
    ((lay hRL p b i).o.out k x).conv ((lay hRL p b i).o.out l y) s

/-- eligible layer-`i` output pairs on `D_k × D_l` -/
noncomputable def As (hRL : RLProp) (p : Par) (b : ℕ → ℕ) (i n k l : ℕ) (s : ℝ) : ℝ :=
  ∑ x : Fin ((lay hRL p b i).o.nOut k), ∑ y : Fin ((lay hRL p b i).o.nOut l),
    if Elig hRL p b i n ⟨k, x⟩ ⟨l, y⟩ then
      ((lay hRL p b i).o.out k x).conv ((lay hRL p b i).o.out l y) s else 0

lemma Cs_int (i k l : ℕ) : Integrable (Cs hRL p b i k l) :=
  integrable_finset_sum _ fun _ _ => integrable_finset_sum _ fun _ _ => Step.conv_integrable _ _

lemma Bs_int (i k l : ℕ) : Integrable (Bs hRL p b i k l) :=
  integrable_finset_sum _ fun _ _ => integrable_finset_sum _ fun _ _ => Step.conv_integrable _ _

lemma As_int (i n k l : ℕ) : Integrable (As hRL p b i n k l) := by
  refine integrable_finset_sum _ fun x _ => integrable_finset_sum _ fun y _ => ?_
  by_cases h : Elig hRL p b i n ⟨k, x⟩ ⟨l, y⟩
  · simp only [if_pos h]; exact Step.conv_integrable _ _
  · simp only [if_neg h]; exact integrable_zero _ _ _

lemma Cs_comm (i k l : ℕ) (s : ℝ) : Cs hRL p b i k l s = Cs hRL p b i l k s := by
  unfold Cs; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Step.conv_comm _ _ _

/-! ## Eligible pairs live in `pairs n I`; reindexing of `Gd` -/

lemma elig_pairs (hD : DensHyp hRL p b) {i n : ℕ} {v w : LV hRL p b i}
    (h : Elig hRL p b i n v w) : (v.1, w.1) ∈ pairs n (p.I i) := by
  obtain ⟨-, h1, h2, h3, h4, -⟩ := h
  have ov := out_ok hD i v.1 v.2
  have ow := out_ok hD i w.1 w.2
  change (3:ℝ) ^ n ≤ ((lay hRL p b i).o.out v.1 v.2).lo + ((lay hRL p b i).o.out w.1 w.2).lo at h1
  change ((lay hRL p b i).o.out v.1 v.2).hi + ((lay hRL p b i).o.out w.1 w.2).hi < 3 ^ (n + 1) at h2
  rw [mem_pairs]
  have hv0 : (0:ℝ) < 3 ^ w.1 := by positivity
  have hw0 : (0:ℝ) < 3 ^ v.1 := by positivity
  have hk : v.1 ≤ n := by
    have : (3:ℝ) ^ v.1 < 3 ^ (n + 1) := by linarith [ov.1, ov.2.1, ow.1, ow.2.1]
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 3)).1 this; omega
  have hl : w.1 ≤ n := by
    have : (3:ℝ) ^ w.1 < 3 ^ (n + 1) := by linarith [ov.1, ov.2.1, ow.1, ow.2.1]
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 3)).1 this; omega
  refine ⟨hk, hl, ?_, by omega, by omega⟩
  by_contra hc; push_neg at hc
  have a1 : (3:ℝ) ^ (v.1 + 1) ≤ 3 ^ (max v.1 w.1 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have a2 : (3:ℝ) ^ (w.1 + 1) ≤ 3 ^ (max v.1 w.1 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have a3 : (3:ℝ) ^ (max v.1 w.1 + 1 + 1) ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_succ _ (max v.1 w.1 + 1)] at a3
  linarith [ov.2.1, ov.2.2.1, ow.2.1, ow.2.2.1]

lemma Gd_eq (hD : DensHyp hRL p b) (i n : ℕ) (hn : n < b (i+1) + 30 * (p.I i + 1)) (s : ℝ) :
    Gd hRL p b i n s = (∑ q ∈ pairs n (p.I i), As hRL p b i n q.1 q.2 s) / 2 := by
  set N := b (i+1) + 30 * (p.I i + 1)
  unfold Gd vset
  rw [Finset.sum_sigma]
  simp_rw [Finset.sum_sigma]
  rw [Finset.sum_div]
  have e1 : ∀ k ∈ Finset.range N, (∑ x ∈ (Finset.univ : Finset (Fin ((lay hRL p b i).o.nOut k))),
      ∑ l ∈ Finset.range N, ∑ y ∈ (Finset.univ : Finset (Fin ((lay hRL p b i).o.nOut l))),
      if Elig hRL p b i n ⟨k, x⟩ ⟨l, y⟩ then
        ((lay hRL p b i).o.st ⟨k, x⟩).conv ((lay hRL p b i).o.st ⟨l, y⟩) s / 2 else 0) =
      ∑ l ∈ Finset.range N, As hRL p b i n k l s / 2 := by
    intro k _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold As; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp [RLOut.st]
  rw [Finset.sum_congr rfl e1, ← Finset.sum_product' (f := fun k l => As hRL p b i n k l s / 2)]
  symm
  refine Finset.sum_subset (fun q hq => ?_) (fun q _ hq => ?_)
  · rw [mem_pairs] at hq
    simp only [Finset.mem_product, Finset.mem_range]; omega
  · unfold As
    rw [Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => if_neg fun h =>
      hq (elig_pairs hD h)]
    simp

/-! ## Input sums -/

lemma C_ff (i k l : ℕ) (hk : inΛ p b i k) (hkn : ∀ j, i = j + 1 → ¬ inB p b j k)
    (hl : inΛ p b i l) (hln : ∀ j, i = j + 1 → ¬ inB p b j l) (s : ℝ) :
    Cs hRL p b i k l s = cv (H (p.φ i) k) (H (p.φ i) l) s := by
  obtain ⟨τk, hτk⟩ := inp_fresh (hRL := hRL) i k hk hkn
  obtain ⟨τl, hτl⟩ := inp_fresh (hRL := hRL) i l hl hln
  unfold Cs
  rw [Fintype.sum_equiv τk _ (fun m => ∑ c, (((p.φ i).st m).toAnn k).conv
    ((lay hRL p b i).inp l c) s) (fun a => by rw [hτk a])]
  refine Eq.trans ?_ (sum_conv_eq_cv Finset.univ Finset.univ (fun m => ((p.φ i).st m).toAnn k)
    (fun m => ((p.φ i).st m).toAnn l) s)
  exact Finset.sum_congr rfl fun m _ => Fintype.sum_equiv τl _ _ (fun c => by rw [hτl c])

lemma C_bf (hD : DensHyp hRL p b) (j k l : ℕ) (hk : inB p b j k) (hl : inΛ p b (j+1) l)
    (hln : ¬ inB p b j l) (s : ℝ) :
    Cs hRL p b (j+1) k l s =
      cv (fun y => ∑ X, ((lay hRL p b j).o.out k X).dens y) (H (p.φ (j+1)) l) s := by
  obtain ⟨σ, hσ⟩ := inp_B (hRL := hRL) j k hk
  obtain ⟨τl, hτl⟩ := inp_fresh (hRL := hRL) (j+1) l hl (fun j' h => by
    have : j' = j := by omega
    subst this; exact hln)
  unfold Cs
  rw [Fintype.sum_equiv σ _ (fun q => ∑ c, (((lay hRL p b j).o.out k q.1).piece (p.Kc j) q.2).conv
    ((lay hRL p b (j+1)).inp l c) s) (fun a => by rw [(hσ a).2]), Fintype.sum_prod_type]
  refine Eq.trans ?_ (sum_conv_eq_cv Finset.univ Finset.univ _
    (fun m => ((p.φ (j+1)).st m).toAnn l) s)
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv τl _ _ (fun c => ?_)
  rw [hτl c, piece_conv_sum _ (hD.Kc j) (out_ok hD j k X).2.1.le]

lemma C_bb (hD : DensHyp hRL p b) (j k l : ℕ) (hk : inB p b j k) (hl : inB p b j l) (s : ℝ) :
    Cs hRL p b (j+1) k l s = Bs hRL p b j k l s := by
  obtain ⟨σk, hσk⟩ := inp_B (hRL := hRL) j k hk
  obtain ⟨σl, hσl⟩ := inp_B (hRL := hRL) j l hl
  unfold Cs Bs
  rw [Fintype.sum_equiv σk _ (fun q => ∑ c, (((lay hRL p b j).o.out k q.1).piece (p.Kc j) q.2).conv
    ((lay hRL p b (j+1)).inp l c) s) (fun a => by rw [(hσk a).2]), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun X _ => ?_
  have e : ∀ r : Fin (p.Kc j), ∑ c, (((lay hRL p b j).o.out k X).piece (p.Kc j) r).conv
      ((lay hRL p b (j+1)).inp l c) s = ∑ Y, (((lay hRL p b j).o.out k X).piece (p.Kc j) r).conv
      ((lay hRL p b j).o.out l Y) s := by
    intro r
    rw [Fintype.sum_equiv σl _ (fun q => (((lay hRL p b j).o.out k X).piece (p.Kc j) r).conv
      (((lay hRL p b j).o.out l q.1).piece (p.Kc j) q.2) s) (fun c => by rw [(hσl c).2]),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun Y _ => ?_
    exact piece_conv_sum' _ (hD.Kc j) (out_ok hD j l Y).2.1.le _ _
  rw [Finset.sum_congr rfl fun r _ => e r, Finset.sum_comm]
  exact Finset.sum_congr rfl fun Y _ => piece_conv_sum _ (hD.Kc j) (out_ok hD j k X).2.1.le _ _

/-! ## Fibers -/

lemma fiber_prod {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq γ] [DecidableEq δ]
    (π1 : α → γ) (π2 : β → δ) (F : γ → δ → ℝ) (m1 : α → ℝ) (m2 : β → ℝ) :
    ∑ x, ∑ y, F (π1 x) (π2 y) * (m1 x * m2 y) = ∑ X, ∑ Y, F X Y *
      ((∑ x ∈ Finset.univ.filter (fun x => π1 x = X), m1 x) *
        (∑ y ∈ Finset.univ.filter (fun y => π2 y = Y), m2 y)) := by
  symm
  calc ∑ X, ∑ Y, F X Y * ((∑ x ∈ Finset.univ.filter (fun x => π1 x = X), m1 x) *
        (∑ y ∈ Finset.univ.filter (fun y => π2 y = Y), m2 y))
      = ∑ X, ∑ Y, ∑ x ∈ Finset.univ.filter (fun x => π1 x = X),
          ∑ y ∈ Finset.univ.filter (fun y => π2 y = Y), F (π1 x) (π2 y) * (m1 x * m2 y) := by
        refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y hy => ?_
        simp only [Finset.mem_filter] at hx hy; rw [hx.2, hy.2]
    _ = ∑ X, ∑ x ∈ Finset.univ.filter (fun x => π1 x = X), ∑ y,
          F (π1 x) (π2 y) * (m1 x * m2 y) := by
        refine Finset.sum_congr rfl fun X _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        exact Finset.sum_fiberwise Finset.univ π2 _
    _ = _ := Finset.sum_fiberwise Finset.univ π1 _

/-- children of a layer-`j` output on `B j` have total mass at most its mass -/
lemma child_mass (hD : DensHyp hRL p b) (j k : ℕ) (hk : inB p b j k)
    (σ : Fin ((lay hRL p b (j+1)).nIn k) ≃ Fin ((lay hRL p b j).o.nOut k) × Fin (p.Kc j))
    (hσ : ∀ a, ((σ a).1 : ℕ) = a / p.Kc j ∧ (lay hRL p b (j+1)).inp k a =
        ((lay hRL p b j).o.out k (σ a).1).piece (p.Kc j) (σ a).2)
    (X : Fin ((lay hRL p b j).o.nOut k)) :
    ∑ x ∈ Finset.univ.filter (fun x => (σ ((lay hRL p b (j+1)).o.par k x)).1 = X),
      ((lay hRL p b (j+1)).o.out k x).mass ≤ ((lay hRL p b j).o.out k X).mass := by
  have hS := (layOK hD (j+1)).spec
  rw [Finset.sum_filter]
  rw [fiber_sum (o := (lay hRL p b (j+1)).o) k]
  have e : ∀ a : Fin ((lay hRL p b (j+1)).nIn k),
      ∑ x ∈ Finset.univ.filter (fun x => (lay hRL p b (j+1)).o.par k x = a),
        (if (σ ((lay hRL p b (j+1)).o.par k x)).1 = X then
          ((lay hRL p b (j+1)).o.out k x).mass else 0) =
      if (σ a).1 = X then ∑ x ∈ Finset.univ.filter (fun x => (lay hRL p b (j+1)).o.par k x = a),
        ((lay hRL p b (j+1)).o.out k x).mass else 0 := by
    intro a
    split_ifs with h
    · refine Finset.sum_congr rfl fun x hx => ?_
      simp only [Finset.mem_filter] at hx; rw [hx.2, if_pos h]
    · refine Finset.sum_eq_zero fun x hx => ?_
      simp only [Finset.mem_filter] at hx; rw [hx.2, if_neg h]
  rw [Finset.sum_congr rfl fun a _ => e a]
  calc ∑ a, (if (σ a).1 = X then ∑ x ∈ Finset.univ.filter
        (fun x => (lay hRL p b (j+1)).o.par k x = a), ((lay hRL p b (j+1)).o.out k x).mass else 0)
      ≤ ∑ a, (if (σ a).1 = X then ((lay hRL p b (j+1)).inp k a).mass else 0) := by
        refine Finset.sum_le_sum fun a _ => ?_
        split_ifs
        · exact hS.mass k a
        · exact le_rfl
    _ = ∑ q : Fin ((lay hRL p b j).o.nOut k) × Fin (p.Kc j),
        (if q.1 = X then (((lay hRL p b j).o.out k q.1).piece (p.Kc j) q.2).mass else 0) :=
        Fintype.sum_equiv σ _ _ (fun a => by rw [(hσ a).2])
    _ = ((lay hRL p b j).o.out k X).mass := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single X]
        · simp only [if_true]; exact piece_mass_sum _ (hD.Kc j)
        · intro Y _ hY; exact Finset.sum_eq_zero fun r _ => if_neg hY
        · simp

/-- pairs failing the parent test (E3) have small total mass product -/
lemma parent_nonedge (hD : DensHyp hRL p b) (i k l : ℕ) (h1 : (k : ℤ) - l ≤ p.I i)
    (h2 : (l : ℤ) - k ≤ p.I i) :
    ∑ x : Fin ((lay hRL p b i).o.nOut k), ∑ y : Fin ((lay hRL p b i).o.nOut l),
      (if ParentOK hRL p b i ⟨k, x⟩ ⟨l, y⟩ then 0 else
        ((lay hRL p b i).o.out k x).mass * ((lay hRL p b i).o.out l y).mass) ≤
      p.ξ (i - 1) * √3 ^ (k + l) := by
  have hξ := hD.ξpos (i - 1)
  have h0 : 0 ≤ p.ξ (i - 1) * √3 ^ (k + l) := by positivity
  cases i with
  | zero =>
    rw [Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
      if_pos (show ParentOK hRL p b 0 ⟨k, x⟩ ⟨l, y⟩ from trivial)]
    exact h0
  | succ j =>
    simp only [Nat.add_sub_cancel]
    by_cases hk : inB p b j k
    · by_cases hl : inB p b j l
      · set o := (lay hRL p b (j+1)).o with ho
        set oj := (lay hRL p b j).o with hoj
        obtain ⟨σk, hσk⟩ := inp_B (hRL := hRL) j k hk
        obtain ⟨σl, hσl⟩ := inp_B (hRL := hRL) j l hl
        have hpv : ∀ (m : ℕ) (hm : inB p b j m) (σ : Fin ((lay hRL p b (j+1)).nIn m) ≃
            Fin (oj.nOut m) × Fin (p.Kc j))
            (_ : ∀ a, ((σ a).1 : ℕ) = a / p.Kc j) (x : Fin (o.nOut m)),
            parentV hRL p b j ⟨m, x⟩ hm = ⟨m, (σ (o.par m x)).1⟩ := by
          intro m hm σ hσ x
          unfold parentV; congr 1; ext; exact (hσ _).symm
        have e : ∀ x y, (if ParentOK hRL p b (j+1) ⟨k, x⟩ ⟨l, y⟩ then 0 else
            (o.out k x).mass * (o.out l y).mass) =
            (if oj.adj ⟨k, (σk (o.par k x)).1⟩ ⟨l, (σl (o.par l y)).1⟩ then 0 else 1) *
              ((o.out k x).mass * (o.out l y).mass) := by
          intro x y
          have : ParentOK hRL p b (j+1) ⟨k, x⟩ ⟨l, y⟩ ↔
              oj.adj ⟨k, (σk (o.par k x)).1⟩ ⟨l, (σl (o.par l y)).1⟩ := by
            change (∀ (hv : inB p b j k) (hw : inB p b j l),
              oj.adj (parentV hRL p b j ⟨k, x⟩ hv) (parentV hRL p b j ⟨l, y⟩ hw)) ↔ _
            constructor
            · intro h
              have := h hk hl
              rwa [hpv k hk σk (fun a => (hσk a).1) x, hpv l hl σl (fun a => (hσl a).1) y] at this
            · intro h hv hw
              rw [hpv k hv σk (fun a => (hσk a).1) x, hpv l hw σl (fun a => (hσl a).1) y]
              exact h
          by_cases hc : oj.adj ⟨k, (σk (o.par k x)).1⟩ ⟨l, (σl (o.par l y)).1⟩
          · rw [if_pos (this.2 hc), if_pos hc, zero_mul]
          · rw [if_neg (fun h => hc (this.1 h)), if_neg hc, one_mul]
        refine (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => e x y).trans_le ?_
        rw [fiber_prod (fun x => (σk (o.par k x)).1) (fun y => (σl (o.par l y)).1)
          (fun X Y => if oj.adj ⟨k, X⟩ ⟨l, Y⟩ then (0:ℝ) else 1)]
        refine le_trans ?_ ((layOK hD j).spec.nonedge k l (by simp only [Par.I] at h1; omega)
          (by simp only [Par.I] at h2; omega))
        refine Finset.sum_le_sum fun X _ => Finset.sum_le_sum fun Y _ => ?_
        have m1 := child_mass hD j k hk σk hσk X
        have m2 := child_mass hD j l hl σl hσl Y
        have n1 : 0 ≤ ∑ x ∈ Finset.univ.filter (fun x => (σk (o.par k x)).1 = X),
            (o.out k x).mass := Finset.sum_nonneg fun x _ =>
              Step.mass_nonneg _ (out_ok hD _ k x).2.2.2.le (out_ok hD _ k x).2.1.le
        have n2 : 0 ≤ ∑ y ∈ Finset.univ.filter (fun y => (σl (o.par l y)).1 = Y),
            (o.out l y).mass := Finset.sum_nonneg fun y _ =>
              Step.mass_nonneg _ (out_ok hD _ l y).2.2.2.le (out_ok hD _ l y).2.1.le
        split_ifs
        · simp
        · rw [one_mul]; exact mul_le_mul m1 m2 n2
            (Step.mass_nonneg _ (out_ok hD j k X).2.2.2.le (out_ok hD j k X).2.1.le)
      · have : ∀ x y, ParentOK hRL p b (j+1) ⟨k, x⟩ ⟨l, y⟩ := fun x y _ hw => absurd hw hl
        simp only [this, if_true, Finset.sum_const_zero]; exact h0
    · have : ∀ x y, ParentOK hRL p b (j+1) ⟨k, x⟩ ⟨l, y⟩ := fun x y hv _ => absurd hv hk
      rw [Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => if_pos (this x y)]
      exact h0

end Dens
end Basis
