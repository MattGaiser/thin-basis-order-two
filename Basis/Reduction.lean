import Mathlib

/-! # Reduction: coverage + asymptotic upper bound ⇒ asymptotic (Stöhr-type argument) -/

open Filter Topology Real

noncomputable section
namespace Basis

/-- Quarter-circle partial integral. -/
def Φ (s : ℝ) : ℝ := ∫ v in (0:ℝ)..s, √(1 - v ^ 2)

lemma sqrt_one_sub_sq_intInt (a b : ℝ) : IntervalIntegrable (fun v : ℝ => √(1 - v ^ 2)) MeasureTheory.volume a b :=
  (by fun_prop : Continuous (fun v : ℝ => √(1 - v ^ 2))).intervalIntegrable a b

lemma Φ_one : Φ 1 = π / 4 := by
  have h := integral_sqrt_one_sub_sq
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (sqrt_one_sub_sq_intInt (-1) 0) (sqrt_one_sub_sq_intInt 0 1)
  have hneg : ∫ x in (-1:ℝ)..0, √(1 - x ^ 2) = ∫ x in (0:ℝ)..1, √(1 - x ^ 2) := by
    have := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := 1) (fun x : ℝ => √(1 - x ^ 2))
    simp only [even_two, Even.neg_pow, neg_zero] at this
    exact this.symm
  unfold Φ
  linarith

lemma Φ_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : Φ s ≤ Φ t :=
  intervalIntegral.integral_mono_interval le_rfl hs hst
    (Filter.Eventually.of_forall (fun _ => Real.sqrt_nonneg _)) (sqrt_one_sub_sq_intInt 0 t)

lemma Φ_le {s : ℝ} (hs : 0 ≤ s) : Φ s ≤ π / 4 := by
  rcases le_total s 1 with h | h
  · rw [← Φ_one]; exact Φ_mono hs h
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (sqrt_one_sub_sq_intInt 0 1) (sqrt_one_sub_sq_intInt 1 s)
    have hz : ∫ x in (1:ℝ)..s, √(1 - x ^ 2) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
      · simp
      · intro x hx
        rw [Set.uIcc_of_le h] at hx
        have : 1 - x ^ 2 ≤ 0 := by nlinarith [hx.1]
        simp [Real.sqrt_eq_zero'.2 this]
    unfold Φ
    rw [← hsplit, hz, add_zero]
    exact Φ_one.le

/-- The loss from truncating at `1 - η`. -/
def κ (η : ℝ) : ℝ := ∫ v in (1 - η)..1, √(1 - v ^ 2)

lemma κ_pos {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) : 0 < κ η := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (sqrt_one_sub_sq_intInt _ _)
  · intro x hx
    apply Real.sqrt_pos.2
    have : 0 < x := by linarith [hx.1]
    nlinarith [hx.2]
  · linarith

lemma Φ_trunc {η s : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1 - η) :
    Φ s ≤ π / 4 - κ η := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (sqrt_one_sub_sq_intInt 0 (1 - η)) (sqrt_one_sub_sq_intInt (1 - η) 1)
  have := Φ_mono hs hs1
  have h1' := Φ_one
  unfold Φ at *; unfold κ
  linarith

/-- Riemann sum bound for the quarter circle. -/
lemma riemann_bound {X c : ℝ} (hX : 0 < X) (hc : 0 < c) (n : ℕ) :
    ∑ i ∈ Finset.range n, √(X - ((i + 1 : ℝ) / c) ^ 2) ≤ c * X * Φ (n / (c * √X)) := by
  set f : ℝ → ℝ := fun u => √(X - (u / c) ^ 2) with hf
  have hanti : AntitoneOn f (Set.Icc 0 (0 + n)) := by
    intro u hu v hv huv
    apply Real.sqrt_le_sqrt
    have : (u / c) ^ 2 ≤ (v / c) ^ 2 := by
      apply pow_le_pow_left₀ (div_nonneg hu.1 hc.le)
      exact div_le_div_of_nonneg_right huv hc.le
    linarith
  have hsum := hanti.sum_le_integral
  simp only [zero_add, Nat.cast_add, Nat.cast_one] at hsum
  refine hsum.trans (le_of_eq ?_)
  have hsX : 0 < √X := Real.sqrt_pos.2 hX
  set k : ℝ := 1 / (c * √X) with hk
  have hk0 : k ≠ 0 := by positivity
  have hfe : ∀ u, f u = √X * √(1 - (k * u) ^ 2) := by
    intro u
    rw [hf]; dsimp only
    rw [← Real.sqrt_mul hX.le]
    congr 1
    rw [hk]
    field_simp
    rw [Real.sq_sqrt hX.le]
    ring
  simp_rw [hfe]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun v => √(1 - v ^ 2)) hk0]
  unfold Φ
  simp only [mul_zero, smul_eq_mul]
  have : k * n = n / (c * √X) := by rw [hk]; ring
  rw [this, hk]
  field_simp
  rw [Real.sq_sqrt hX.le]
  ring

section Counting
open Classical

variable (A : Set ℕ)

/-- Elements of `A` in `[1, X]`. -/
def S (X : ℕ) : Finset ℕ := (Finset.Icc 1 X).filter (· ∈ A)

/-- Counting function `A(X)`. -/
def cnt (X : ℕ) : ℕ := (S A X).card

lemma mem_S {A : Set ℕ} {X a : ℕ} : a ∈ S A X ↔ 1 ≤ a ∧ a ≤ X ∧ a ∈ A := by
  simp [S, and_assoc]

lemma ncard_eq_cnt (X : ℕ) : (A ∩ Set.Icc 1 X).ncard = cnt A X := by
  rw [cnt, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp only [S, Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_Icc]
  tauto

/-- Ordered pairs with sum at most `X`. -/
def Pairs (X : ℕ) : Finset (ℕ × ℕ) := ((S A X) ×ˢ (S A X)).filter (fun p => p.1 + p.2 ≤ X)

lemma pairs_card (X : ℕ) : (Pairs A X).card = ∑ a ∈ S A X, cnt A (X - a) := by
  rw [Pairs, Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a ha
  rw [mem_S] at ha
  rw [cnt, ← Finset.card_filter]
  congr 1
  ext b
  simp only [Finset.mem_filter, mem_S]
  exact ⟨fun ⟨⟨h1, _, h3⟩, h4⟩ => ⟨h1, by omega, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, by omega, h3⟩, by omega⟩⟩

lemma pairs_lower (N₀ : ℕ) (hcov : ∀ n ≥ N₀, ∃ a ∈ A, ∃ b ∈ A, a + b = n) (h0 : 0 ∉ A) (X : ℕ) :
    2 * (Finset.Icc N₀ X).card ≤ (Pairs A X).card + cnt A X := by
  have hrep : ∀ n, ∃ p : ℕ × ℕ, n ≥ N₀ → (p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = n) := by
    intro n
    by_cases hn : n ≥ N₀
    · obtain ⟨a, ha, b, hb, hab⟩ := hcov n hn
      exact ⟨(a, b), fun _ => ⟨ha, hb, hab⟩⟩
    · exact ⟨(0, 0), fun h => absurd h hn⟩
  choose rep hrep using hrep
  set I := Finset.Icc N₀ X
  have hpos : ∀ a ∈ A, 1 ≤ a := fun a ha => Nat.one_le_iff_ne_zero.2 (fun h => h0 (h ▸ ha))
  have hinj1 : Set.InjOn rep I := by
    intro n hn n' hn' h
    have h1 := (hrep n (Finset.mem_Icc.1 hn).1).2.2
    have h2 := (hrep n' (Finset.mem_Icc.1 hn').1).2.2
    rw [← h1, ← h2, h]
  have hinj2 : Set.InjOn (Prod.swap ∘ rep) I := by
    intro n hn n' hn' h
    exact hinj1 hn hn' (Prod.swap_injective h)
  set T1 := I.image rep
  set T2 := I.image (Prod.swap ∘ rep)
  have hc1 : T1.card = I.card := Finset.card_image_of_injOn hinj1
  have hc2 : T2.card = I.card := Finset.card_image_of_injOn hinj2
  have hsub : T1 ∪ T2 ⊆ Pairs A X := by
    intro p hp
    rcases Finset.mem_union.1 hp with hp | hp <;>
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hp
      have hnI := Finset.mem_Icc.1 hn
      obtain ⟨ha, hb, hab⟩ := hrep n hnI.1
      have := hpos _ ha
      have := hpos _ hb
      simp only [Pairs, Finset.mem_filter, Finset.mem_product, mem_S, Function.comp_apply,
        Prod.fst_swap, Prod.snd_swap]
      refine ⟨⟨⟨by omega, by omega, by assumption⟩, ⟨by omega, by omega, by assumption⟩⟩, by omega⟩
  have hint : T1 ∩ T2 ⊆ (S A X).image (fun a => (a, a)) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_inter.1 hp
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hp1
    obtain ⟨n', hn', h'⟩ := Finset.mem_image.1 hp2
    have hnI := Finset.mem_Icc.1 hn
    have hnI' := Finset.mem_Icc.1 hn'
    obtain ⟨ha, hb, hab⟩ := hrep n hnI.1
    obtain ⟨ha', hb', hab'⟩ := hrep n' hnI'.1
    simp only [Function.comp_apply] at h'
    have e1 : (rep n').2 = (rep n).1 := by rw [← h']; rfl
    have e2 : (rep n').1 = (rep n).2 := by rw [← h']; rfl
    have hnn : n = n' := by omega
    subst hnn
    have := hpos _ ha
    refine Finset.mem_image.2 ⟨(rep n).1, mem_S.2 ⟨this, by omega, ha⟩, ?_⟩
    ext <;> simp <;> omega
  have hu := Finset.card_union_add_card_inter T1 T2
  have h1 := Finset.card_le_card hsub
  have h2 := (Finset.card_le_card hint).trans Finset.card_image_le
  rw [cnt]
  omega

lemma cnt_mono : Monotone (cnt A) := by
  intro X Y h
  apply Finset.card_le_card
  intro a ha
  simp only [mem_S] at ha ⊢
  exact ⟨ha.1, by omega, ha.2.2⟩

end Counting

section Main
open Classical

variable {A : Set ℕ}

lemma Φ_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ Φ s :=
  intervalIntegral.integral_nonneg hs (fun _ _ => Real.sqrt_nonneg _)

lemma κ_le {η : ℝ} (h1 : η ≤ 1) : κ η ≤ π / 4 := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (sqrt_one_sub_sq_intInt 0 (1 - η)) (sqrt_one_sub_sq_intInt (1 - η) 1)
  have h0 := Φ_nonneg (s := 1 - η) (by linarith)
  have h1' := Φ_one
  unfold Φ at *; unfold κ
  linarith

lemma sum_sqrt_bound {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (H : ∀ t : ℕ, (cnt A t : ℝ) ≤ c * √t + C) (X : ℕ) (hX : 1 ≤ X) :
    ∑ a ∈ S A X, √((X:ℝ) - a) ≤ ⌈C⌉₊ * √X + c * X * Φ (cnt A X / (c * √X)) := by
  set m := (S A X).card with hm
  set e := (S A X).orderEmbOfFin hm.symm with he
  have hsum : ∑ a ∈ S A X, √((X:ℝ) - a) = ∑ j : Fin m, √((X:ℝ) - e j) := by
    conv_lhs => rw [← Finset.image_orderEmbOfFin_univ (S A X) hm.symm]
    rw [Finset.sum_image (fun i _ j _ h => e.injective h)]
  set C' := ⌈C⌉₊ with hC'
  set ψ : ℕ → ℝ := fun j =>
    if j < C' then √X else √((X:ℝ) - ((((j - C' : ℕ) : ℝ) + 1) / c) ^ 2) with hψ
  have hmem : ∀ j : Fin m, e j ∈ S A X := fun j => Finset.orderEmbOfFin_mem _ _ j
  have hcnt : ∀ j : Fin m, ((j : ℕ) : ℝ) + 1 ≤ c * √(e j : ℝ) + C := by
    intro j
    have hsub : (Finset.Iic j).image e ⊆ S A (e j) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      have := mem_S.1 (hmem i)
      exact mem_S.2 ⟨this.1, e.le_iff_le.2 (Finset.mem_Iic.1 hi), this.2.2⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ e.injective, Fin.card_Iic] at hcard
    have : ((j : ℕ) + 1 : ℝ) ≤ cnt A (e j) := by exact_mod_cast hcard
    linarith [H (e j)]
  have hterm : ∀ j : Fin m, √((X:ℝ) - e j) ≤ ψ j := by
    intro j
    simp only [hψ]
    split_ifs with hj
    · exact Real.sqrt_le_sqrt (by linarith [(Nat.cast_nonneg (e j) : (0:ℝ) ≤ e j)])
    · apply Real.sqrt_le_sqrt
      have hj' : C' ≤ (j : ℕ) := by omega
      have hcast : (((j - C' : ℕ) : ℝ)) = (j : ℕ) - (C' : ℝ) := by
        rw [Nat.cast_sub hj']
      have hCC : C ≤ (C' : ℝ) := Nat.le_ceil C
      have h1 : ((j - C' : ℕ) : ℝ) + 1 ≤ c * √(e j : ℝ) := by
        rw [hcast]; linarith [hcnt j]
      have h2 : 0 ≤ ((j - C' : ℕ) : ℝ) + 1 := by positivity
      have h3 : (((j - C' : ℕ) : ℝ) + 1) / c ≤ √(e j : ℝ) := by
        rw [div_le_iff₀ hc]; linarith
      have h4 : ((((j - C' : ℕ) : ℝ) + 1) / c) ^ 2 ≤ (e j : ℝ) := by
        calc _ ≤ (√(e j : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
          _ = e j := Real.sq_sqrt (Nat.cast_nonneg _)
      linarith
  have hψle : ∀ j, ψ j ≤ √X := by
    intro j
    simp only [hψ]
    split_ifs
    · exact le_rfl
    · exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((((j - C' : ℕ) : ℝ) + 1) / c)])
  have hψnn : ∀ j, 0 ≤ ψ j := by
    intro j; simp only [hψ]; split_ifs <;> exact Real.sqrt_nonneg _
  have hXpos : (0:ℝ) < X := by exact_mod_cast hX
  have hR := riemann_bound hXpos hc m
  rw [hsum]
  calc ∑ j : Fin m, √((X:ℝ) - e j) ≤ ∑ j : Fin m, ψ j := Finset.sum_le_sum (fun j _ => hterm j)
    _ = ∑ j ∈ Finset.range m, ψ j := Fin.sum_univ_eq_sum_range ψ m
    _ ≤ ∑ j ∈ Finset.range (C' + m), ψ j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun j _ _ => hψnn j)
    _ = ∑ j ∈ Finset.range C', ψ j + ∑ i ∈ Finset.range m, ψ (C' + i) := Finset.sum_range_add _ _ _
    _ ≤ C' * √X + c * X * Φ (m / (c * √X)) := by
        gcongr
        · calc ∑ j ∈ Finset.range C', ψ j ≤ ∑ j ∈ Finset.range C', √(X:ℝ) :=
                Finset.sum_le_sum (fun j _ => hψle j)
            _ = C' * √X := by simp
        · refine le_of_eq_of_le (Finset.sum_congr rfl (fun i _ => ?_)) hR
          simp only [hψ]
          rw [if_neg (by omega), Nat.add_sub_cancel_left]

lemma key_ineq {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (H : ∀ t : ℕ, (cnt A t : ℝ) ≤ c * √t + C) (N₀ : ℕ)
    (hcov : ∀ n ≥ N₀, ∃ a ∈ A, ∃ b ∈ A, a + b = n) (h0 : 0 ∉ A) (X : ℕ) (hX : 1 ≤ X)
    (hXN : N₀ ≤ X) :
    2 * ((X:ℝ) + 1 - N₀) ≤
      c * (⌈C⌉₊ * √X + c * X * Φ (cnt A X / (c * √X))) + (C + 1) * cnt A X := by
  have hl := pairs_lower A N₀ hcov h0 X
  rw [Nat.card_Icc, pairs_card] at hl
  have hl' : (2 * ((X + 1 - N₀ : ℕ) : ℝ)) ≤ ∑ a ∈ S A X, (cnt A (X - a) : ℝ) + cnt A X := by
    exact_mod_cast hl
  rw [Nat.cast_sub (by omega)] at hl'
  push_cast at hl'
  have hs : ∑ a ∈ S A X, (cnt A (X - a) : ℝ) ≤ ∑ a ∈ S A X, (c * √((X:ℝ) - a) + C) := by
    apply Finset.sum_le_sum
    intro a ha
    have := H (X - a)
    rwa [Nat.cast_sub (mem_S.1 ha).2.1] at this
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hs
  have hb := sum_sqrt_bound hc hC H X hX
  have : c * ∑ a ∈ S A X, √((X:ℝ) - a) ≤ c * (⌈C⌉₊ * √X + c * X * Φ (cnt A X / (c * √X))) :=
    mul_le_mul_of_nonneg_left hb hc.le
  rw [cnt] at *
  nlinarith

end Main

section Final
open Classical

lemma c0_sq : √(8 / π) ^ 2 = 8 / π := Real.sq_sqrt (by positivity)

lemma c0_sq_pi : √(8 / π) ^ 2 * (π / 4) = 2 := by
  rw [c0_sq]; field_simp; ring

/-- Eventually `C < ε √X`. -/
lemma eventually_lt_sqrt (C ε : ℝ) (hε : 0 < ε) : ∀ᶠ X : ℕ in atTop, C < ε * √(X : ℝ) := by
  have hC' : 0 ≤ max C 0 / ε := by positivity
  filter_upwards [eventually_gt_atTop ⌈(max C 0 / ε) ^ 2⌉₊] with X hX
  have h1 : (max C 0 / ε) ^ 2 < X := by
    have := Nat.lt_of_ceil_lt hX
    exact this
  have h2 : max C 0 / ε < √(X : ℝ) := by
    rw [← Real.sqrt_sq hC']
    exact Real.sqrt_lt_sqrt (by positivity) h1
  rw [div_lt_iff₀ hε] at h2
  linarith [le_max_left C 0]

/-- **Reduction (Stöhr-type).** Coverage plus the asymptotic upper bound give the asymptotic. -/
theorem reduction (A : Set ℕ) (h0 : 0 ∉ A) (N₀ : ℕ)
    (hcov : ∀ n ≥ N₀, ∃ a ∈ A, ∃ b ∈ A, a + b = n)
    (hup : ∀ ε > 0, ∃ C : ℝ, ∀ X : ℕ,
      ((A ∩ Set.Icc 1 X).ncard : ℝ) ≤ (√(8 / π) + ε) * √(X : ℝ) + C) :
    Tendsto (fun X : ℕ => ((A ∩ Set.Icc 1 X).ncard : ℝ) / √(X : ℝ))
      atTop (𝓝 (√(8 / π))) := by
  set c0 := √(8 / π) with hc0
  have hc0pos : 0 < c0 := Real.sqrt_pos.2 (by positivity)
  -- upper bound in terms of `cnt` with nonnegative constant
  have hup' : ∀ ε > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, (cnt A X : ℝ) ≤ (c0 + ε) * √(X : ℝ) + C := by
    intro ε hε
    obtain ⟨C, hC⟩ := hup ε hε
    refine ⟨max C 0, le_max_right _ _, fun X => ?_⟩
    have := hC X
    rw [ncard_eq_cnt] at this
    linarith [le_max_left C 0]
  simp_rw [ncard_eq_cnt]
  rw [tendsto_order]
  constructor
  · -- lower bound
    intro a ha
    set a' := max a (c0 / 2) with ha'
    have ha'lt : a' < c0 := max_lt ha (by linarith)
    have ha'pos : 0 < a' := lt_max_of_lt_right (by linarith)
    set η := 1 - a' / c0 with hη
    have hη0 : 0 < η := by
      rw [hη, sub_pos, div_lt_one hc0pos]; exact ha'lt
    have hη1 : η ≤ 1 := by
      rw [hη]; have : 0 < a' / c0 := div_pos ha'pos hc0pos; linarith
    have hκ := κ_pos hη0 hη1
    have hκle := κ_le hη1
    set κ0 := κ η
    set ε := c0 * κ0 / 8 with hε
    have hεpos : 0 < ε := by positivity
    obtain ⟨C, hC0, hC⟩ := hup' ε hεpos
    set c := c0 + ε
    have hcpos : 0 < c := by positivity
    set K : ℝ := c * ⌈C⌉₊ + (C + 1) * c0
    have hK : 0 ≤ K := by positivity
    set β : ℝ := c0 ^ 2 * κ0 / 2
    have hβ : 0 < β := by positivity
    -- the main numeric inequality
    have hD : c ^ 2 * (π / 4 - κ0) ≤ 2 - β := by
      have hpi := c0_sq_pi
      have hD0 : 0 ≤ π / 4 - κ0 := by linarith
      have hεle : ε ≤ c0 := by
        rw [hε]; have : κ0 ≤ 1 := by linarith [Real.pi_lt_four]
        nlinarith
      have : c ^ 2 ≤ c0 ^ 2 + 3 * c0 * ε := by
        simp only [c]; nlinarith
      calc c ^ 2 * (π / 4 - κ0) ≤ (c0 ^ 2 + 3 * c0 * ε) * (π / 4 - κ0) :=
            mul_le_mul_of_nonneg_right this hD0
        _ = c0 ^ 2 * (π / 4) - c0 ^ 2 * κ0 + 3 * c0 * ε * (π / 4 - κ0) := by ring
        _ ≤ c0 ^ 2 * (π / 4) - c0 ^ 2 * κ0 + 3 * c0 * ε * (π / 4) := by
            have : 0 ≤ 3 * c0 * ε := by positivity
            nlinarith
        _ ≤ 2 - β := by
            rw [hpi, hε]
            have h4 : π ≤ 4 := Real.pi_lt_four.le
            have h0 : 0 ≤ c0 ^ 2 * κ0 := by positivity
            have h5 := mul_le_mul_of_nonneg_left h4 h0
            have e : 3 * c0 * (c0 * κ0 / 8) * (π / 4) = (3 / 32) * (c0 ^ 2 * κ0 * π) := by ring
            rw [e]
            simp only [β]
            linarith
    have hev := eventually_lt_sqrt (2 * N₀ + K) β hβ
    filter_upwards [hev, eventually_ge_atTop (max N₀ 1),
      eventually_lt_sqrt ((2 * N₀ + K) / β + 1) 1 one_pos] with X hX hXN hX2
    have hX1 : 1 ≤ X := le_of_max_le_right hXN
    have hXN0 : N₀ ≤ X := le_of_max_le_left hXN
    have hsX : 0 < √(X : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hX1)
    have hsX1 : 1 ≤ √(X : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hX1)
    rw [lt_div_iff₀ hsX]
    by_contra hcon
    replace hcon := not_lt.1 hcon
    -- cnt X ≤ a' √X
    have hcon' : (cnt A X : ℝ) ≤ a' * √(X : ℝ) := hcon.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hsX.le)
    have hkey := key_ineq hcpos hC0 hC N₀ hcov h0 X hX1 hXN0
    set s := (cnt A X : ℝ) / (c * √(X : ℝ))
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s ≤ 1 - η := by
      rw [hη, div_le_iff₀ (by positivity)]
      have : a' / c0 * (c * √(X:ℝ)) ≥ a' * √(X : ℝ) := by
        rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hc0pos]
        have : c0 ≤ c := by simp only [c]; linarith
        have : 0 ≤ a' * √(X:ℝ) := by positivity
        nlinarith
      linarith
    have hΦ := Φ_trunc hη0 hη1 hs0 hs1
    have hXr : (0:ℝ) ≤ X := Nat.cast_nonneg X
    have hsq : (X : ℝ) = √(X:ℝ) * √(X:ℝ) := (Real.mul_self_sqrt hXr).symm
    have hcnt_le : (cnt A X : ℝ) ≤ c0 * √(X : ℝ) := hcon'.trans
      (mul_le_mul_of_nonneg_right ha'lt.le hsX.le)
    have h3 : c * (c * X * Φ s) ≤ (2 - β) * X := by
      have : c * (c * X * Φ s) = c ^ 2 * Φ s * X := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_right _ hXr
      calc c ^ 2 * Φ s ≤ c ^ 2 * (π / 4 - κ0) := mul_le_mul_of_nonneg_left hΦ (by positivity)
        _ ≤ 2 - β := hD
    -- combine
    have h4 : β * X ≤ 2 * N₀ + K * √(X : ℝ) := by
      have : (C + 1) * (cnt A X : ℝ) ≤ (C + 1) * (c0 * √(X : ℝ)) :=
        mul_le_mul_of_nonneg_left hcnt_le (by positivity)
      have e1 : c * (↑⌈C⌉₊ * √(X:ℝ) + c * X * Φ s) = c * ⌈C⌉₊ * √(X:ℝ) + c * (c * X * Φ s) := by
        ring
      have eK : K * √(X:ℝ) = c * ⌈C⌉₊ * √(X:ℝ) + (C + 1) * (c0 * √(X:ℝ)) := by
        simp only [K]; ring
      rw [e1] at hkey
      have e2 : (2 - β) * (X:ℝ) = 2 * X - β * X := by ring
      linarith
    -- contradiction for large X
    have h5 : (2 * N₀ + K) < β * √(X : ℝ) := hX
    have h6 : β * √(X : ℝ) * √(X : ℝ) ≤ 2 * N₀ + K * √(X : ℝ) := by rw [mul_assoc, ← hsq]; exact h4
    have h7 : (2 * N₀ + K) * √(X:ℝ) < β * √(X : ℝ) * √(X : ℝ) :=
      mul_lt_mul_of_pos_right h5 hsX
    have h8 : (2 * (N₀:ℝ)) ≤ 2 * N₀ * √(X : ℝ) := by
      have : (0:ℝ) ≤ 2 * N₀ := by positivity
      nlinarith
    have e3 : (2 * N₀ + K) * √(X:ℝ) = 2 * N₀ * √(X:ℝ) + K * √(X:ℝ) := by ring
    linarith
  · -- upper bound
    intro b hb
    set ε := (b - c0) / 2 with hε
    have hεpos : 0 < ε := by rw [hε]; linarith
    obtain ⟨C, hC0, hC⟩ := hup' ε hεpos
    filter_upwards [eventually_lt_sqrt C ε hεpos, eventually_ge_atTop 1] with X hX hX1
    have hsX : 0 < √(X : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hX1)
    rw [div_lt_iff₀ hsX]
    have := hC X
    have e4 : b * √(X:ℝ) = (c0 + ε) * √(X:ℝ) + ε * √(X:ℝ) := by rw [hε]; ring
    linarith

end Final

end Basis
