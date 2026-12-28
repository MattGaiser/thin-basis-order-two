import Mathlib

/-! # Finite field lemmas for the sparse sets (proof.md §S): the special gadget `g^x`, `−g^{r−1−y}`.

* `spec_pos_inj`, `spec_neg_inj`, `spec_a` : recovery inside the special block (case (a));
* `sum_quad_shift` : `∑_w χ((w−a)(w−b)) = −1` (a ≠ b), via Jacobi sums;
* `good_count` : `#{w ≠ 0 : χ(w(w−α)) = χ(w(w−β)) = −1} ≥ (q−5)/4`;
* `shift_slice` : the local (S4) test fails for ≥ 1/8 of the digit pairs. -/

namespace Basis.Sparse
open Finset

section General
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

local notation "χ" => quadraticChar F

lemma quad_sq_mul {a b : F} (ha : a ≠ 0) : χ (a ^ 2 * b) = χ b := by
  rw [map_mul, quadraticChar_sq_one' ha, one_mul]

lemma quad_vals (a : F) : χ a = 0 ∨ χ a = 1 ∨ χ a = -1 := by
  by_cases ha : a = 0
  · left; rw [ha, quadraticChar_zero]
  · right; exact quadraticChar_dichotomy ha

theorem sum_quad_shift (hF : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    ∑ w : F, χ ((w - a) * (w - b)) = -1 := by
  have he : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  have hbij : Function.Bijective (fun x : F => a + (b - a) * x) := by
    constructor
    · intro x y hxy; simpa [he] using hxy
    · intro w; exact ⟨(w - a) / (b - a), by field_simp; ring⟩
  rw [← Function.Bijective.sum_comp hbij]
  have h1 : ∀ x : F, χ ((a + (b - a) * x - a) * (a + (b - a) * x - b)) =
      χ (-1) * (χ x * χ (1 - x)) := by
    intro x
    have : (a + (b - a) * x - a) * (a + (b - a) * x - b) = (b - a) ^ 2 * ((-1) * (x * (1 - x))) := by
      ring
    rw [this, quad_sq_mul he, map_mul, map_mul]
  simp_rw [h1]
  rw [← mul_sum]
  have hJ : ∑ x : F, χ x * χ (1 - x) = jacobiSum χ χ := rfl
  rw [hJ]
  have hinv : (χ)⁻¹ = χ := (quadraticChar_isQuadratic F).inv
  have := jacobiSum_nontrivial_inv (quadraticChar_ne_one hF)
  rw [hinv] at this
  rw [this]
  have h2 : χ (-1) ^ 2 = 1 := quadraticChar_sq_one (neg_ne_zero.2 one_ne_zero)
  linear_combination -h2

theorem good_count (hF : ringChar F ≠ 2) {α β : F} (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α ≠ β) :
    (Fintype.card F : ℤ) - 5 ≤
      4 * (#{w : F | w ≠ 0 ∧ χ (w * (w - α)) = -1 ∧ χ (w * (w - β)) = -1} : ℤ) := by
  set G := ({w : F | w ≠ 0 ∧ χ (w * (w - α)) = -1 ∧ χ (w * (w - β)) = -1} : Finset F) with hG
  let f : F → ℤ := fun w => (1 - χ (w * (w - α))) * (1 - χ (w * (w - β)))
  -- pointwise upper bound
  have hpt : ∀ w, f w ≤ 4 * (if w ∈ G then 1 else 0) + (if w = 0 then 1 else 0) +
      2 * (if w = α then 1 else 0) + 2 * (if w = β then 1 else 0) := by
    intro w
    have hnn : ∀ (P : Prop) [Decidable P], (0:ℤ) ≤ if P then 1 else 0 := fun P _ => by
      split_ifs <;> norm_num
    have h0 := hnn (w ∈ G); have h1 := hnn (w = 0); have h2 := hnn (w = α); have h3 := hnn (w = β)
    simp only [f]
    rcases quad_vals (w * (w - α)) with hA | hA | hA
    · have hA' := hA
      rw [quadraticChar_eq_zero_iff, mul_eq_zero] at hA'
      rcases hA' with hw | hw
      · have hB0 : χ (w * (w - β)) = 0 := by rw [hw]; simp
        rw [hA, hB0, if_pos hw]; linarith
      · have hw' : w = α := sub_eq_zero.1 hw
        have hBle : 1 - χ (w * (w - β)) ≤ 2 := by
          rcases quad_vals (w * (w - β)) with hB | hB | hB <;> rw [hB] <;> norm_num
        rw [hA, if_pos hw']; linarith
    · rw [hA]; simp only [sub_self, zero_mul]; linarith
    · have hw0 : w ≠ 0 := by rintro rfl; simp at hA
      rcases quad_vals (w * (w - β)) with hB | hB | hB
      · have hB' := hB
        rw [quadraticChar_eq_zero_iff, mul_eq_zero] at hB'
        rcases hB' with hw | hw
        · exact absurd hw hw0
        · have hw' : w = β := sub_eq_zero.1 hw
          rw [hA, hB, if_pos hw']; linarith
      · rw [hA, hB]; linarith
      · have : w ∈ G := by rw [hG]; exact mem_filter.2 ⟨mem_univ _, hw0, hA, hB⟩
        rw [hA, hB, if_pos this]; linarith
  -- the exact sum
  have hsum : ∑ w, f w = Fintype.card F + 2 + ∑ w : F, χ ((w - α) * (w - β)) - χ (α * β) := by
    have e1 : ∀ w, f w = 1 - χ ((w - 0) * (w - α)) - χ ((w - 0) * (w - β)) +
        (χ ((w - α) * (w - β)) - if w = 0 then χ (α * β) else 0) := by
      intro w
      simp only [f, sub_zero]
      by_cases hw : w = 0
      · subst hw; simp
      · rw [if_neg hw]
        have : χ (w * (w - α)) * χ (w * (w - β)) = χ ((w - α) * (w - β)) := by
          rw [← map_mul]
          have : w * (w - α) * (w * (w - β)) = w ^ 2 * ((w - α) * (w - β)) := by ring
          rw [this, quad_sq_mul hw]
        linear_combination this
    simp_rw [e1]
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib,
      sum_quad_shift hF (Ne.symm hα), sum_quad_shift hF (Ne.symm hβ)]
    simp
    ring
  have hle : ∑ w, f w ≤ 4 * (#G : ℤ) + 5 := by
    calc ∑ w, f w ≤ ∑ w : F, (4 * (if w ∈ G then 1 else 0) + (if w = 0 then 1 else 0) +
          2 * (if w = α then 1 else 0) + 2 * (if w = β then 1 else 0) : ℤ) := sum_le_sum fun w _ => hpt w
      _ = 4 * (#G : ℤ) + 5 := by
        simp only [sum_add_distrib, ← mul_sum, sum_ite_mem, univ_inter, sum_ite_eq', mem_univ,
          if_true]
        simp; ring
  rw [hsum, sum_quad_shift hF hαβ] at hle
  have := quad_vals (α * β)
  rcases this with h | h | h <;> rw [h] at hle <;> linarith

end General

/-- the local shift event of (S4) at one position (proof.md §S (S4)) -/
def shiftE {p : ℕ} (r : ℕ) (g Δ : ZMod p) (κ : ℤ) (a b : ℕ) : Prop :=
  ∃ a' < r, ∃ b' < r, ∃ e : ℤ, (e = 0 ∨ e = 1) ∧
    (r : ℤ) ∣ ((a' : ℤ) - b') - ((a : ℤ) - b + κ + e) ∧
    g ^ a' + g ^ (r - 1 - b') = g ^ a + g ^ (r - 1 - b) + Δ

section Prime
variable {p : ℕ} [Fact p.Prime] {g : ZMod p} {r : ℕ}

lemma zpow_congr_mod (hg : IsPrimitiveRoot g r) (hr : r ≠ 0) {A B : ℤ} (h : (r : ℤ) ∣ A - B) :
    g ^ A = g ^ B := by
  have hg0 : g ≠ 0 := hg.ne_zero hr
  have h1 : g ^ (A - B) = 1 := (hg.zpow_eq_one_iff_dvd _).2 h
  calc g ^ A = g ^ (A - B + B) := by ring_nf
    _ = g ^ (A - B) * g ^ B := zpow_add₀ hg0 _ _
    _ = g ^ B := by rw [h1, one_mul]

lemma spec_neg_inj (hg : IsPrimitiveRoot g r) {a a' : ℕ} (ha : a < r) (ha' : a' < r)
    (h : -(g ^ (r - 1 - a)) = -(g ^ (r - 1 - a'))) : a = a' := by
  have := hg.pow_inj (by omega : r - 1 - a < r) (by omega) (neg_inj.1 h); omega

/-- the positive/negative gadget `g^a − g^{r−1−b}` recovers `(a, b)` from `a + b mod r ≠ r − 1`. -/
theorem spec_a (hg : IsPrimitiveRoot g r) (hr : 0 < r) {a b a' b' : ℕ} (ha : a < r) (hb : b < r)
    (ha' : a' < r) (hb' : b' < r) (hs : (a + b) % r ≠ r - 1)
    (hmod : (r : ℤ) ∣ ((a : ℤ) + b) - (a' + b'))
    (h : g ^ a - g ^ (r - 1 - b) = g ^ a' - g ^ (r - 1 - b')) : a = a' ∧ b = b' := by
  have hss : (a + b) % r = (a' + b') % r := by
    have : a' + b' ≡ a + b [MOD r] := (Nat.modEq_iff_dvd).2 (by push_cast; exact hmod)
    exact this.symm
  set s := (a + b) % r with hsdef
  have hslt : s < r := Nat.mod_lt _ hr
  have key : ∀ a b : ℕ, b < r → (a + b) % r = s → g ^ (r - 1 - b) = g ^ a * g ^ (r - 1 - s) := by
    intro a b hb hab
    rw [← pow_add, ← zpow_natCast, ← zpow_natCast]
    apply zpow_congr_mod hg hr.ne'
    have e1 := Nat.div_add_mod (a + b) r
    rw [hab] at e1
    refine ⟨-((a + b) / r : ℕ), ?_⟩
    have e2 : ((a + b : ℕ) : ℤ) = r * ((a + b) / r : ℕ) + s := by exact_mod_cast e1.symm
    have e3 : ((r - 1 - b : ℕ) : ℤ) = r - 1 - b := by omega
    have e4 : ((r - 1 - s : ℕ) : ℤ) = r - 1 - s := by omega
    push_cast [e3, e4]
    push_cast at e2
    linarith
  rw [key a b hb rfl, key a' b' hb' hss.symm] at h
  have hc : g ^ (r - 1 - s) ≠ 1 := hg.pow_ne_one_of_pos_of_lt (by omega) (by omega)
  have h2 : (g ^ a - g ^ a') * (1 - g ^ (r - 1 - s)) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · have haa := hg.pow_inj ha ha' (sub_eq_zero.1 h3)
    subst haa
    refine ⟨rfl, ?_⟩
    have : a + b ≡ a + b' [MOD r] := hss
    have := Nat.ModEq.add_left_cancel' a this
    have := Nat.ModEq.eq_of_lt_of_lt this hb hb'
    exact this
  · exact absurd (sub_eq_zero.1 h3).symm hc

lemma card_roots_le_two (w : ZMod p) : #{m : ZMod p | m ^ 2 = w * (m - 1)} ≤ 2 := by
  by_contra hc
  push Not at hc
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := two_lt_card_iff.1 hc
  simp only [mem_filter, mem_univ, true_and] at hx hy hz
  have h1 : (x - y) * (x + y - w) = 0 := by linear_combination hx - hy
  have h2 : (x - z) * (x + z - w) = 0 := by linear_combination hx - hz
  rcases mul_eq_zero.1 h1 with h | h
  · exact hxy (sub_eq_zero.1 h)
  rcases mul_eq_zero.1 h2 with h' | h'
  · exact hxz (sub_eq_zero.1 h')
  exact hyz (by linear_combination h - h')

open Classical in
/-- **(S4) local bound**: the shift test succeeds for at most `7/8` of the digit pairs. -/
theorem shift_slice (hp : 13 ≤ p) (hrp : r + 1 = p) (hg : IsPrimitiveRoot g r) (κ : ℤ)
    {Δ : ZMod p} (hΔ : Δ ≠ 0) :
    #{ab ∈ range r ×ˢ range r | shiftE r g Δ κ ab.1 ab.2} * 8 ≤ 7 * #(range r ×ˢ range r) := by
  have hr0 : r ≠ 0 := by omega
  haveI : NeZero r := ⟨hr0⟩
  have hg0 : g ≠ 0 := hg.ne_zero hr0
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  set χ := quadraticChar (ZMod p)
  set c : ZMod p := g ^ κ with hc
  have hc0 : c ≠ 0 := zpow_ne_zero _ hg0
  have h4 : (4 : ZMod p) ≠ 0 := by
    have : ((4 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; intro h; have := Nat.le_of_dvd (by norm_num) h; omega
    exact_mod_cast this
  have hg1 : g ≠ 1 := by
    have := hg.pow_ne_one_of_pos_of_lt (l := 1) (by norm_num) (by omega); simpa using this
  set α := 4 * c with hα
  set β := 4 * c * g with hβ
  have hα0 : α ≠ 0 := mul_ne_zero h4 hc0
  have hβ0 : β ≠ 0 := mul_ne_zero hα0 hg0
  have hαβ : α ≠ β := by
    intro h; apply hg1
    have : α * (g - 1) = 0 := by rw [hβ] at h; linear_combination -h
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hα0
    · exact sub_eq_zero.1 h'
  set Gd := ({w : ZMod p | w ≠ 0 ∧ χ (w * (w - α)) = -1 ∧ χ (w * (w - β)) = -1} : Finset _)
    with hGd
  have hGc := good_count hchar hα0 hβ0 hαβ
  rw [hcard] at hGc
  set W := (Gd ×ˢ (univ : Finset (ZMod p))).filter
    (fun wm => wm.2 ≠ 0 ∧ wm.2 ^ 2 ≠ wm.1 * (wm.2 - 1)) with hW
  -- #W ≥ #Gd (p - 3)
  have hWc : #Gd * (p - 3) ≤ #W := by
    have e : #W = ∑ w ∈ Gd, #{m : ZMod p | m ≠ 0 ∧ m ^ 2 ≠ w * (m - 1)} := by
      rw [hW, card_filter, sum_product]
      exact sum_congr rfl fun w _ => (card_filter _ _).symm
    rw [e, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro w _
    have h1 := card_roots_le_two w
    have h2 : (univ : Finset (ZMod p)) ⊆ {0} ∪ ({m : ZMod p | m ^ 2 = w * (m - 1)} : Finset _) ∪
        ({m : ZMod p | m ≠ 0 ∧ m ^ 2 ≠ w * (m - 1)} : Finset _) := by
      intro m _
      by_cases h0 : m = 0
      · simp [h0]
      · by_cases h' : m ^ 2 = w * (m - 1) <;> simp [h0, h']
    have h3 := card_le_card h2
    rw [card_univ, hcard] at h3
    have h4 : #({0} ∪ ({m : ZMod p | m ^ 2 = w * (m - 1)} : Finset _) ∪
        ({m : ZMod p | m ≠ 0 ∧ m ^ 2 ≠ w * (m - 1)} : Finset _)) ≤
        1 + #({m : ZMod p | m ^ 2 = w * (m - 1)} : Finset _) +
        #({m : ZMod p | m ≠ 0 ∧ m ^ 2 ≠ w * (m - 1)} : Finset _) := by
      refine (card_union_le _ _).trans ?_
      have := card_union_le ({0} : Finset (ZMod p)) ({m : ZMod p | m ^ 2 = w * (m - 1)} : Finset _)
      rw [card_singleton] at this
      omega
    omega
  -- discrete logarithm
  have hlog : ∀ x : ZMod p, x ≠ 0 → ∃ i < r, g ^ i = x := fun x hx =>
    hg.eq_pow_of_pow_eq_one (by
      have := ZMod.pow_card_sub_one_eq_one hx
      have hr' : p - 1 = r := by omega
      rwa [hr'] at this)
  choose! L hL using hlog
  let Φ : ZMod p × ZMod p → ℕ × ℕ := fun wm =>
    (L (Δ * wm.1 / (wm.1 * (wm.2 - 1) - wm.2 ^ 2)),
     r - 1 - L (Δ * wm.2 ^ 2 / (wm.1 * (wm.2 - 1) - wm.2 ^ 2)))
  have hmem : ∀ wm ∈ W, wm.1 ≠ 0 ∧ wm.2 ≠ 0 ∧ wm.1 * (wm.2 - 1) - wm.2 ^ 2 ≠ 0 ∧
      χ (wm.1 * (wm.1 - α)) = -1 ∧ χ (wm.1 * (wm.1 - β)) = -1 := by
    intro wm hwm
    simp only [hW, hGd, mem_filter, mem_product, mem_univ, and_true] at hwm
    exact ⟨hwm.1.2.1, hwm.2.1, fun h => hwm.2.2 (by linear_combination -h), hwm.1.2.2.1,
      hwm.1.2.2.2⟩
  have hinj : Set.InjOn Φ W := by
    rintro ⟨w, m⟩ h1 ⟨w', m'⟩ h2 heq
    obtain ⟨hw, hm, hs, -, -⟩ := hmem _ h1
    obtain ⟨hw', hm', hs', -, -⟩ := hmem _ h2
    simp only at hw hm hs hw' hm' hs'
    simp only [Φ, Prod.mk.injEq] at heq
    have hU0 : Δ * w / (w * (m - 1) - m ^ 2) ≠ 0 := div_ne_zero (mul_ne_zero hΔ hw) hs
    have hU0' : Δ * w' / (w' * (m' - 1) - m' ^ 2) ≠ 0 := div_ne_zero (mul_ne_zero hΔ hw') hs'
    have hV0 : Δ * m ^ 2 / (w * (m - 1) - m ^ 2) ≠ 0 :=
      div_ne_zero (mul_ne_zero hΔ (pow_ne_zero _ hm)) hs
    have hV0' : Δ * m' ^ 2 / (w' * (m' - 1) - m' ^ 2) ≠ 0 :=
      div_ne_zero (mul_ne_zero hΔ (pow_ne_zero _ hm')) hs'
    have hU : Δ * w / (w * (m - 1) - m ^ 2) = Δ * w' / (w' * (m' - 1) - m' ^ 2) := by
      rw [← (hL _ hU0).2, ← (hL _ hU0').2, heq.1]
    have hV : Δ * m ^ 2 / (w * (m - 1) - m ^ 2) = Δ * m' ^ 2 / (w' * (m' - 1) - m' ^ 2) := by
      have e1 := (hL _ hV0).1; have e2 := (hL _ hV0').1
      have : L (Δ * m ^ 2 / (w * (m - 1) - m ^ 2)) = L (Δ * m' ^ 2 / (w' * (m' - 1) - m' ^ 2)) := by
        omega
      rw [← (hL _ hV0).2, ← (hL _ hV0').2, this]
    -- recover m and w
    have rm : ∀ w m : ZMod p, w ≠ 0 → m ≠ 0 → w * (m - 1) - m ^ 2 ≠ 0 →
        m = 1 + (Δ * m ^ 2 / (w * (m - 1) - m ^ 2)) / (Δ * w / (w * (m - 1) - m ^ 2)) +
          Δ / (Δ * w / (w * (m - 1) - m ^ 2)) := by
      intro w m hw hm hs; field_simp; ring
    have rw' : ∀ w m : ZMod p, w ≠ 0 → m ≠ 0 → w * (m - 1) - m ^ 2 ≠ 0 →
        w = m ^ 2 * (Δ * w / (w * (m - 1) - m ^ 2)) / (Δ * m ^ 2 / (w * (m - 1) - m ^ 2)) := by
      intro w m hw hm hs; field_simp
    have hmm : m = m' := by rw [rm w m hw hm hs, rm w' m' hw' hm' hs', hU, hV]
    have hww : w = w' := by rw [rw' w m hw hm hs, rw' w' m' hw' hm' hs', hU, hV, hmm]
    rw [hmm, hww]
  have hmaps : ∀ wm ∈ W, Φ wm ∈ (range r ×ˢ range r).filter
      (fun ab => ¬ shiftE r g Δ κ ab.1 ab.2) := by
    rintro ⟨w, m⟩ hwm
    obtain ⟨hw, hm, hs, hχ1, hχ2⟩ := hmem _ hwm
    simp only at hw hm hs hχ1 hχ2
    set s := w * (m - 1) - m ^ 2 with hsdef
    set U := Δ * w / s with hUdef
    set V := Δ * m ^ 2 / s with hVdef
    have hU0 : U ≠ 0 := div_ne_zero (mul_ne_zero hΔ hw) hs
    have hV0 : V ≠ 0 := div_ne_zero (mul_ne_zero hΔ (pow_ne_zero _ hm)) hs
    obtain ⟨ha, hga⟩ := hL U hU0
    obtain ⟨hb, hgb⟩ := hL V hV0
    simp only [Φ, mem_filter, mem_product, mem_range]
    refine ⟨⟨ha, by omega⟩, ?_⟩
    rintro ⟨a', ha', b', hb', e, he, hdvd, heq⟩
    have hbb : r - 1 - (r - 1 - L V) = L V := by omega
    rw [hbb, hga, hgb] at heq
    have hprod : g ^ a' * g ^ (r - 1 - b') = c * g ^ e * U * V := by
      rw [← hga, ← hgb, hc]
      have h1 : g ^ a' * g ^ (r - 1 - b') = g ^ ((a' : ℤ) + ((r - 1 - b' : ℕ) : ℤ)) := by
        rw [zpow_add₀ hg0, zpow_natCast, zpow_natCast]
      have h2 : g ^ κ * g ^ e * g ^ (L U) * g ^ (L V) = g ^ (κ + e + (L U : ℤ) + (L V : ℤ)) := by
        rw [zpow_add₀ hg0, zpow_add₀ hg0, zpow_add₀ hg0, zpow_natCast, zpow_natCast]
      rw [h1, h2]
      apply zpow_congr_mod hg hr0
      have e1 : ((r - 1 - b' : ℕ) : ℤ) = r - 1 - b' := by omega
      have e3 : ((r - 1 - L V : ℕ) : ℤ) = r - 1 - L V := by omega
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨k, ?_⟩
      rw [e3] at hk
      rw [e1]
      linarith
    have hD : (g ^ a' - g ^ (r - 1 - b')) ^ 2 = (Δ * m / s) ^ 2 * (w * (w - 4 * (c * g ^ e))) := by
      have : (g ^ a' - g ^ (r - 1 - b')) ^ 2 =
          (g ^ a' + g ^ (r - 1 - b')) ^ 2 - 4 * (g ^ a' * g ^ (r - 1 - b')) := by ring
      rw [this, heq, hprod, hUdef, hVdef]
      field_simp
      ring
    have hχD : χ ((g ^ a' - g ^ (r - 1 - b')) ^ 2) = -1 := by
      rw [hD, quad_sq_mul (div_ne_zero (mul_ne_zero hΔ hm) hs)]
      rcases he with rfl | rfl
      · rw [zpow_zero, mul_one]; exact hχ1
      · rw [zpow_one, ← mul_assoc]; exact hχ2
    by_cases h0 : g ^ a' - g ^ (r - 1 - b') = 0
    · rw [h0, zero_pow two_ne_zero, quadraticChar_zero] at hχD; norm_num at hχD
    · rw [quadraticChar_sq_one' h0] at hχD; norm_num at hχD
  have hWle := card_le_card_of_injOn Φ hmaps hinj
  have hsplit := card_filter_add_card_filter_not (s := range r ×ˢ range r)
    (fun ab : ℕ × ℕ => shiftE r g Δ κ ab.1 ab.2)
  rw [card_product, card_range] at hsplit ⊢
  -- arithmetic: r² ≤ 8 #NotE
  have hp' : (p : ℤ) = r + 1 := by omega
  have hA : (4 : ℤ) * #Gd ≥ (r : ℤ) - 4 := by rw [hp'] at hGc; linarith
  have hB : (#Gd : ℤ) * ((r : ℤ) - 2) ≤ #W := by
    have : ((#Gd * (p - 3) : ℕ) : ℤ) ≤ #W := by exact_mod_cast hWc
    push_cast [show 3 ≤ p by omega] at this
    rw [hp'] at this; linarith
  have hr12 : (12 : ℤ) ≤ r := by omega
  zify at hsplit hWle ⊢
  nlinarith

end Prime

end Basis.Sparse
