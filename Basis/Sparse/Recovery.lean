import Basis.Sparse.Elements
import Basis.Sparse.Field
import Basis.Sparse.Lattice
import Basis.Sparse.Blocks
import Basis.Sparse.Count

/-! # (S2): recovery of good pairs from their sums (proof.md §S (S2)). -/

namespace Basis.Sparse
open Finset Matrix

namespace Params
variable (S : Params)

lemma blk_add {n w : ℕ} (hw : w < S.L) : S.blk (n * S.L + w) = n := by
  unfold blk
  rw [show n * S.L + w = w + S.L * n by ring, Nat.add_mul_div_left _ _ S.L_pos,
    Nat.div_eq_of_lt hw, zero_add]

lemma prv_next {π : ℕ} (hπ : π < S.Np) : prv S.Np ((π + 1) % S.Np) = π := by
  by_cases h : π + 1 < S.Np
  · rw [Nat.mod_eq_of_lt h]; unfold prv
    rw [show π + 1 + S.Np - 1 = π + S.Np by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hπ]
  · have : π + 1 = S.Np := by omega
    rw [this, Nat.mod_self, prv_zero (by omega)]; omega

lemma np_pos : 0 < S.Np := by have := S.hNp; have := S.ht; omega

/-- injectivity of a special label's component -/
lemma spec_inj {s k : ℕ} (hk : k < S.D) (h1 : S.bk k ≠ S.bl k) (h2 : s = S.bk k ∨ s = S.bl k)
    (X X' : ℕ → ℕ) (hX : X k < S.r k) (hX' : X' k < S.r k)
    (h : S.pc s X k = S.pc s X' k) : X k = X' k := by
  haveI : Fact (S.p k).Prime := ⟨S.hprime k⟩
  have hg : IsPrimitiveRoot (S.g k) (S.r k) := S.hg k hk
  rcases h2 with h2 | h2
  · rw [pc_pos _ _ h1 h2, pc_pos _ _ h1 h2] at h
    exact hg.pow_inj hX hX' h
  · rw [pc_neg _ _ h1 h2, pc_neg _ _ h1 h2] at h
    exact spec_neg_inj hg hX hX' h

/-- an ordinary component only sees the previous packet -/
lemma pc_echo_congr {o k : ℕ} (h1 : ¬ S.spec o k) (Y Y' : ℕ → ℕ)
    (h : ∀ c' < S.d, Y (S.blk k * S.L + prv S.Np (S.pk k) * S.d + c') =
      Y' (S.blk k * S.L + prv S.Np (S.pk k) * S.d + c')) : S.pc o Y k = S.pc o Y' k := by
  by_cases hb : S.pk k = 2 * o ∨ S.pk k = 2 * o + 1
  · rw [pc_blank _ _ h1 hb, pc_blank _ _ h1 hb]
  · rw [pc_echo _ _ h1 hb, pc_echo _ _ h1 hb]
    exact sum_congr rfl fun c' hc' => by rw [h c' (mem_range.1 hc')]

/-- the ordinary component as an integer combination -/
lemma pc_ord_int {o k : ℕ} (ho : o < S.t) (h1 : ¬ S.spec o k) (X : ℕ → ℕ) :
    S.pc o X k = (((if S.pk k = 2 * o ∨ S.pk k = 2 * o + 1 then (0 : ℤ) else
      ∑ c' : Fin S.d, S.C ⟨o, ho⟩ ⟨S.cd k, S.cd_lt k⟩ c' *
        (X (S.blk k * S.L + prv S.Np (S.pk k) * S.d + c') : ℤ)) : ℤ) : ZMod (S.p k)) := by
  by_cases hb : S.pk k = 2 * o ∨ S.pk k = 2 * o + 1
  · rw [pc_blank _ _ h1 hb, if_pos hb]; simp
  · rw [pc_echo _ _ h1 hb, if_neg hb]
    rw [← Fin.sum_univ_eq_sum_range (fun c' => (S.Cn o (S.cd k) c' : ZMod (S.p k)) *
      (X (S.blk k * S.L + prv S.Np (S.pk k) * S.d + c') : ZMod (S.p k)))]
    push_cast
    refine sum_congr rfl fun c' _ => ?_
    simp [Cn, ho, S.cd_lt k, c'.2]

lemma pc_ord_int' {o k : ℕ} (ho : o < S.t) (h1 : ¬ S.spec o k) (X : ℕ → ℕ) (cc : Fin S.d)
    (hcd : S.cd k = cc) :
    S.pc o X k = (((if S.pk k = 2 * o ∨ S.pk k = 2 * o + 1 then (0 : ℤ) else
      ∑ c' : Fin S.d, S.C ⟨o, ho⟩ cc c' *
        (X (S.blk k * S.L + prv S.Np (S.pk k) * S.d + c') : ℤ)) : ℤ) : ZMod (S.p k)) := by
  by_cases hb : S.pk k = 2 * o ∨ S.pk k = 2 * o + 1
  · rw [pc_blank _ _ h1 hb, if_pos hb]; simp
  · rw [pc_echo _ _ h1 hb, if_neg hb]
    rw [← Fin.sum_univ_eq_sum_range (fun c' => (S.Cn o (S.cd k) c' : ZMod (S.p k)) *
      (X (S.blk k * S.L + prv S.Np (S.pk k) * S.d + c') : ZMod (S.p k)))]
    push_cast
    refine sum_congr rfl fun c' _ => ?_
    simp [Cn, ho, hcd, cc.2, c'.2]

/-- **Block claim**: inside one block, a zero incoming carry forces equal digits. -/
theorem block_claim {i j : ℕ} (hi : i < S.t) (hj : j < S.t) (hij : i ≠ j)
    (X Y X' Y' : ℕ → ℕ)
    (hX : ∀ k < S.D, S.m ≤ X k ∧ X k + S.m < S.r k) (hY : ∀ k < S.D, S.m ≤ Y k ∧ Y k + S.m < S.r k)
    (hX' : ∀ k < S.D, S.m ≤ X' k ∧ X' k + S.m < S.r k)
    (hY' : ∀ k < S.D, S.m ≤ Y' k ∧ Y' k + S.m < S.r k)
    (hs : ∀ k < S.D, (S.blk k = i * S.t + j ∨ S.blk k = j * S.t + i) →
      (X k + Y k) % S.r k ≠ S.r k - 1)
    (hpk : ∀ k < S.D, S.pc i X k + S.pc j Y k = S.pc i X' k + S.pc j Y' k)
    (c : ℕ → ℤ) (hcb : ∀ k ≤ S.D, |c k| ≤ 1)
    (hrec : ∀ k < S.D, ((X k : ℤ) - X' k) + ((Y k : ℤ) - Y' k) = S.r k * c (k + 1) - c k)
    {n : ℕ} (hn : n < S.t * S.t) (hcn : c (n * S.L) = 0) :
    ∀ w < S.L, X (n * S.L + w) = X' (n * S.L + w) ∧ Y (n * S.L + w) = Y' (n * S.L + w) := by
  have hLD : ∀ w < S.L, n * S.L + w < S.D := by
    intro w hw
    have : (n + 1) * S.L ≤ S.t * S.t * S.L := Nat.mul_le_mul_right _ hn
    rw [add_mul] at this; show _ < S.t * S.t * S.L; omega
  have hLD' : ∀ w ≤ S.L, n * S.L + w ≤ S.D := by
    intro w hw
    have : (n + 1) * S.L ≤ S.t * S.t * S.L := Nat.mul_le_mul_right _ hn
    rw [add_mul] at this; show _ ≤ S.t * S.t * S.L; omega
  set K := n / S.t with hK
  set Lb := n % S.t with hLb
  have hnKL : n = K * S.t + Lb := by rw [hK, hLb, mul_comm]; exact (Nat.div_add_mod n S.t).symm
  have hbk : ∀ w < S.L, S.bk (n * S.L + w) = K := fun w hw => by rw [bk, blk_add S hw]
  have hbl : ∀ w < S.L, S.bl (n * S.L + w) = Lb := fun w hw => by rw [bl, blk_add S hw]
  -- local sequences
  set DX : ℕ → ℤ := fun w => (X (n * S.L + w) : ℤ) - X' (n * S.L + w) with hDX
  set DY : ℕ → ℤ := fun w => (Y (n * S.L + w) : ℤ) - Y' (n * S.L + w) with hDY
  set cl : ℕ → ℤ := fun w => c (n * S.L + w) with hcl
  set rl : ℕ → ℤ := fun w => (S.r (n * S.L + w) : ℤ) with hrl
  have hrel : ∀ w < S.L, DX w + DY w = rl w * cl (w + 1) - cl w := fun w hw => by
    simp only [hDX, hDY, hcl, hrl]; rw [← add_assoc]; exact hrec _ (hLD w hw)
  have hclb : ∀ w ≤ S.L, |cl w| ≤ 1 := fun w hw => hcb _ (hLD' w hw)
  have hcl0 : cl 0 = 0 := by simp only [hcl, add_zero]; exact hcn
  have hfin : (∀ w < S.L, DX w = 0 ∧ DY w = 0) →
      ∀ w < S.L, X (n * S.L + w) = X' (n * S.L + w) ∧ Y (n * S.L + w) = Y' (n * S.L + w) := by
    intro h w hw
    have := h w hw; simp only [hDX, hDY] at this; omega
  have hmarg : ∀ w < S.L, |DX w| ≤ rl w - 1 - 2 * S.m ∧ |DY w| ≤ rl w - 1 - 2 * S.m := by
    intro w hw
    have := hX _ (hLD w hw); have := hX' _ (hLD w hw)
    have := hY _ (hLD w hw); have := hY' _ (hLD w hw)
    simp only [hDX, hDY, hrl]; constructor <;> rw [abs_le] <;> constructor <;> omega
  have hdig : ∀ w < S.L, X (n * S.L + w) < S.r (n * S.L + w) ∧
      X' (n * S.L + w) < S.r (n * S.L + w) ∧ Y (n * S.L + w) < S.r (n * S.L + w) ∧
      Y' (n * S.L + w) < S.r (n * S.L + w) := by
    intro w hw
    have := hX _ (hLD w hw); have := hX' _ (hLD w hw)
    have := hY _ (hLD w hw); have := hY' _ (hLD w hw)
    omega
  apply hfin
  by_cases ha : K ≠ Lb ∧ ((i = K ∧ j = Lb) ∨ (i = Lb ∧ j = K))
  · -- case (a)
    apply block_pos S.L hrel (fun w hw => by simp only [hrl]; have := S.r_pos (n * S.L + w); omega)
      hcl0
    intro w hw hclw
    set k := n * S.L + w with hk
    have hkD := hLD w hw
    haveI : Fact (S.p k).Prime := ⟨S.hprime k⟩
    have hg : IsPrimitiveRoot (S.g k) (S.r k) := S.hg k hkD
    have hr0 : 0 < S.r k := S.r_pos k
    obtain ⟨d1, d2, d3, d4⟩ := hdig w hw
    have hmod : (S.r k : ℤ) ∣ ((X k : ℤ) + Y k) - (X' k + Y' k) := by
      have := hrel w hw
      rw [hclw, sub_zero] at this
      exact ⟨cl (w + 1), by simp only [hDX, hDY, hrl] at this; linarith⟩
    have hpk' := hpk k hkD
    rcases ha with ⟨hKL, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hb' : S.bk k ≠ S.bl k := by rw [hbk w hw, hbl w hw]; exact hKL
      rw [S.pc_pos (i := i) X hb' (by rw [hbk w hw]; exact h1),
        S.pc_pos (i := i) X' hb' (by rw [hbk w hw]; exact h1),
        S.pc_neg (i := j) Y hb' (by rw [hbl w hw]; exact h2),
        S.pc_neg (i := j) Y' hb' (by rw [hbl w hw]; exact h2)] at hpk'
      have := spec_a hg hr0 d1 d3 d2 d4 (hs k hkD (Or.inl (by rw [blk_add S hw, hnKL, h1, h2])))
        hmod (by linear_combination hpk')
      simp only [hDX, hDY]; omega
    · have hb' : S.bk k ≠ S.bl k := by rw [hbk w hw, hbl w hw]; exact hKL
      rw [S.pc_neg (i := i) X hb' (by rw [hbl w hw]; exact h1),
        S.pc_neg (i := i) X' hb' (by rw [hbl w hw]; exact h1),
        S.pc_pos (i := j) Y hb' (by rw [hbk w hw]; exact h2),
        S.pc_pos (i := j) Y' hb' (by rw [hbk w hw]; exact h2)] at hpk'
      have hs' := hs k hkD (Or.inr (by rw [blk_add S hw, hnKL, h1, h2]))
      rw [add_comm] at hs'
      have := spec_a hg hr0 d3 d1 d4 d2 hs' (by
        obtain ⟨q, hq⟩ := hmod; exact ⟨q, by linarith⟩) (by linear_combination hpk')
      simp only [hDX, hDY]; omega
  by_cases hc : K = Lb ∨ (i ≠ K ∧ i ≠ Lb ∧ j ≠ K ∧ j ≠ Lb)
  · -- case (c)
    have hnsi : ∀ w < S.L, ¬ S.spec i (n * S.L + w) := fun w hw h => by
      unfold spec at h; rw [hbk w hw, hbl w hw] at h; omega
    have hnsj : ∀ w < S.L, ¬ S.spec j (n * S.L + w) := fun w hw h => by
      unfold spec at h; rw [hbk w hw, hbl w hw] at h; omega
    apply block_packets S.Np S.d hcl0
    intro π hπ hclπ
    set π' := (π + 1) % S.Np with hπ'
    have hπ'lt : π' < S.Np := Nat.mod_lt _ S.np_pos
    have hpv : prv S.Np π' = π := S.prv_next hπ
    have hdπ : (π + 1) * S.d ≤ S.L := Nat.mul_le_mul_right _ hπ
    have hdπ' : (π' + 1) * S.d ≤ S.L := Nat.mul_le_mul_right _ hπ'lt
    have hwl : ∀ cc < S.d, π * S.d + cc < S.L := fun cc hcc => by rw [add_mul] at hdπ; omega
    have hwl' : ∀ cc < S.d, π' * S.d + cc < S.L := fun cc hcc => by rw [add_mul] at hdπ'; omega
    -- matrices
    let A : Matrix (Fin S.d) (Fin S.d) ℤ :=
      if π' = 2 * i ∨ π' = 2 * i + 1 then 0 else S.C ⟨i, hi⟩
    let B : Matrix (Fin S.d) (Fin S.d) ℤ :=
      if π' = 2 * j ∨ π' = 2 * j + 1 then 0 else S.C ⟨j, hj⟩
    have hij' : (⟨i, hi⟩ : Fin S.t) ≠ ⟨j, hj⟩ := fun h => hij (Fin.ext_iff.1 h)
    obtain ⟨N, hN, hNinv⟩ : ∃ N : Matrix (Fin S.d) (Fin S.d) ℤ, (∀ a b, |N a b| ≤ S.M) ∧
        N * (A - B) = 1 := by
      by_cases hbi : π' = 2 * i ∨ π' = 2 * i + 1
      · have hbj : ¬ (π' = 2 * j ∨ π' = 2 * j + 1) := by omega
        refine ⟨-(S.C ⟨j, hj⟩)⁻¹, fun a b => by simpa using (S.hM _ a b).2, ?_⟩
        simp only [A, B, if_pos hbi, if_neg hbj, zero_sub, neg_mul_neg]
        exact Matrix.nonsing_inv_mul _ (S.hCdet _)
      · by_cases hbj : π' = 2 * j ∨ π' = 2 * j + 1
        · refine ⟨(S.C ⟨i, hi⟩)⁻¹, fun a b => (S.hM _ a b).2, ?_⟩
          simp only [A, B, if_neg hbi, if_pos hbj, sub_zero]
          exact Matrix.nonsing_inv_mul _ (S.hCdet _)
        · refine ⟨(S.C ⟨i, hi⟩ - S.C ⟨j, hj⟩)⁻¹, fun a b => S.hM' _ _ a b, ?_⟩
          simp only [A, B, if_neg hbi, if_neg hbj]
          exact Matrix.nonsing_inv_mul _ (S.hCdiff _ _ hij')
    have hAb : ∀ a b, |A a b| ≤ S.M := fun a b => by
      simp only [A]; split_ifs
      · simp
      · exact (S.hM _ a b).1
    have hBb : ∀ a b, |B a b| ≤ S.M := fun a b => by
      simp only [B]; split_ifs
      · simp
      · exact (S.hM _ a b).1
    let dx : Fin S.d → ℤ := fun cc => DX (π * S.d + cc)
    let dy : Fin S.d → ℤ := fun cc => DY (π * S.d + cc)
    let cloc : ℕ → ℤ := fun k => cl (π * S.d + k)
    let rr : Fin S.d → ℤ := fun cc => rl (π * S.d + cc)
    let pp : Fin S.d → ℤ := fun cc => (S.p (n * S.L + (π' * S.d + cc)) : ℤ)
    have key := lattice A B N S.M S.P S.W S.m hAb hBb hN hNinv rr pp
      (fun cc => by
        simp only [rr, hrl]; have := S.hP1 _ (hLD _ (hwl cc cc.2)); have := S.r_add_one (n * S.L + (π * S.d + cc))
        omega)
      (fun cc => by
        simp only [rr, hrl]; have := S.hP2 _ (hLD _ (hwl cc cc.2)); have := S.r_add_one (n * S.L + (π * S.d + cc))
        omega)
      (fun cc => by simp only [pp]; exact_mod_cast S.hP1 _ (hLD _ (hwl' cc cc.2)))
      (fun cc => by simp only [pp]; exact_mod_cast S.hP2 _ (hLD _ (hwl' cc cc.2)))
      (by exact_mod_cast S.hW1) (by exact_mod_cast S.hWP) (by positivity) (by positivity)
      S.hm S.hPM dx dy cloc (by simp only [cloc, add_zero]; exact hclπ)
      (fun k hk => hclb _ (by rw [add_mul] at hdπ; omega))
      (fun cc => by
        simp only [dx, dy, cloc, rr]
        rw [hrel _ (hwl cc cc.2), add_assoc])
      (fun cc => (hmarg _ (hwl cc cc.2)).1) (fun cc => (hmarg _ (hwl cc cc.2)).2)
      (fun cc => by
        set k' := n * S.L + (π' * S.d + cc) with hk'
        have hk'D := hLD _ (hwl' cc cc.2)
        have hdec := S.decode (n := n) hπ'lt cc.2
        rw [← add_assoc] at hk'
        rw [← hk'] at hdec
        obtain ⟨e1, e2, e3⟩ := hdec
        have hpk' := hpk k' hk'D
        rw [S.pc_ord_int' hi (hnsi _ (hwl' cc cc.2)) X cc e3,
          S.pc_ord_int' hi (hnsi _ (hwl' cc cc.2)) X' cc e3,
          S.pc_ord_int' hj (hnsj _ (hwl' cc cc.2)) Y cc e3,
          S.pc_ord_int' hj (hnsj _ (hwl' cc cc.2)) Y' cc e3] at hpk'
        rw [e1, e2, hpv] at hpk'
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hgoal : ((A *ᵥ dx + B *ᵥ dy) cc : ℤ) =
            ((if π' = 2 * i ∨ π' = 2 * i + 1 then (0 : ℤ) else
              ∑ c' : Fin S.d, S.C ⟨i, hi⟩ cc c' * (X (n * S.L + π * S.d + c') : ℤ)) +
            (if π' = 2 * j ∨ π' = 2 * j + 1 then (0 : ℤ) else
              ∑ c' : Fin S.d, S.C ⟨j, hj⟩ cc c' * (Y (n * S.L + π * S.d + c') : ℤ))) -
            ((if π' = 2 * i ∨ π' = 2 * i + 1 then (0 : ℤ) else
              ∑ c' : Fin S.d, S.C ⟨i, hi⟩ cc c' * (X' (n * S.L + π * S.d + c') : ℤ)) +
            (if π' = 2 * j ∨ π' = 2 * j + 1 then (0 : ℤ) else
              ∑ c' : Fin S.d, S.C ⟨j, hj⟩ cc c' * (Y' (n * S.L + π * S.d + c') : ℤ))) := by
          simp only [Pi.add_apply, Matrix.mulVec, dotProduct, A, B, dx, dy, hDX, hDY]
          split_ifs <;> simp [mul_sub, sum_sub_distrib, add_assoc] <;> ring
        rw [hgoal, Int.cast_sub, Int.cast_add, Int.cast_add, hpk', sub_self])
    refine ⟨fun cc hcc => key.1 ⟨cc, hcc⟩, ?_⟩
    have := key.2 S.d le_rfl
    simp only [cloc, hcl] at this ⊢
    rw [add_mul, one_mul]; simpa [add_assoc] using this
  · -- case (b): exactly one special label
    have hKL : K ≠ Lb := fun h => hc (Or.inl h)
    have hbs : ∀ w < S.L, S.bk (n * S.L + w) ≠ S.bl (n * S.L + w) := fun w hw => by
      rw [hbk w hw, hbl w hw]; exact hKL
    have hd : 0 < S.d := by have := S.hd; omega
    rcases (show ((i = K ∨ i = Lb) ∧ j ≠ K ∧ j ≠ Lb) ∨ ((j = K ∨ j = Lb) ∧ i ≠ K ∧ i ≠ Lb) by
      omega) with ⟨hi1, hj1, hj2⟩ | ⟨hj1, hi1, hi2⟩
    · have hnsj : ∀ w < S.L, ¬ S.spec j (n * S.L + w) := fun w hw h => by
        unfold spec at h; rw [hbk w hw, hbl w hw] at h; omega
      have hspi : ∀ w < S.L, i = S.bk (n * S.L + w) ∨ i = S.bl (n * S.L + w) := fun w hw => by
        rw [hbk w hw, hbl w hw]; exact hi1
      apply block_b S.Np S.d j hd (by have := S.hNp; omega) hrel hclb hcl0
        (fun w hw => by have := hmarg w hw; have := S.hm1; omega)
      · intro cc hcc
        constructor
        · have hw : 2 * j * S.d + cc < S.L := by
            have : (2 * j + 1) * S.d ≤ S.L := Nat.mul_le_mul_right _ (by have := S.hNp; omega)
            rw [add_mul] at this; omega
          have hdec := (S.decode (n := n) (π := 2 * j) (by have := S.hNp; omega) hcc).2.1
          rw [add_assoc] at hdec
          have hpk' := hpk _ (hLD _ hw)
          rw [pc_blank _ _ (hnsj _ hw) (Or.inl hdec), pc_blank _ _ (hnsj _ hw) (Or.inl hdec),
            add_zero, add_zero] at hpk'
          have := S.spec_inj (hLD _ hw) (hbs _ hw) (hspi _ hw) X X' (hdig _ hw).1 (hdig _ hw).2.1 hpk'
          simp only [hDX]; omega
        · have hw : (2 * j + 1) * S.d + cc < S.L := by
            have : (2 * j + 1 + 1) * S.d ≤ S.L := Nat.mul_le_mul_right _ (by have := S.hNp; omega)
            rw [add_mul] at this; omega
          have hdec := (S.decode (n := n) (π := 2 * j + 1) (by have := S.hNp; omega) hcc).2.1
          rw [add_assoc] at hdec
          have hpk' := hpk _ (hLD _ hw)
          rw [pc_blank _ _ (hnsj _ hw) (Or.inr hdec), pc_blank _ _ (hnsj _ hw) (Or.inr hdec),
            add_zero, add_zero] at hpk'
          have := S.spec_inj (hLD _ hw) (hbs _ hw) (hspi _ hw) X X' (hdig _ hw).1 (hdig _ hw).2.1 hpk'
          simp only [hDX]; omega
      · intro π hπ _ _ hzero cc hcc
        have hw : π * S.d + cc < S.L := by
          have : (π + 1) * S.d ≤ S.L := Nat.mul_le_mul_right _ hπ
          rw [add_mul] at this; omega
        obtain ⟨e1, e2, -⟩ := S.decode (n := n) hπ hcc
        rw [add_assoc] at e1 e2
        have hpk' := hpk _ (hLD _ hw)
        rw [S.pc_echo_congr (hnsj _ hw) Y Y' (fun c' hc' => by
          rw [e1, e2]
          have := hzero c' hc'; simp only [hDY] at this; simp only [add_assoc]; omega)] at hpk'
        have := S.spec_inj (hLD _ hw) (hbs _ hw) (hspi _ hw) X X' (hdig _ hw).1 (hdig _ hw).2.1
          (add_right_cancel hpk')
        simp only [hDX]; omega
    · have hnsi : ∀ w < S.L, ¬ S.spec i (n * S.L + w) := fun w hw h => by
        unfold spec at h; rw [hbk w hw, hbl w hw] at h; omega
      have hspj : ∀ w < S.L, j = S.bk (n * S.L + w) ∨ j = S.bl (n * S.L + w) := fun w hw => by
        rw [hbk w hw, hbl w hw]; exact hj1
      have hrel' : ∀ w < S.L, DY w + DX w = rl w * cl (w + 1) - cl w := fun w hw => by
        rw [add_comm]; exact hrel w hw
      have := block_b S.Np S.d i hd (by have := S.hNp; omega) hrel' hclb hcl0
        (fun w hw => by have := hmarg w hw; have := S.hm1; omega) ?_ ?_
      · exact fun w hw => (this w hw).symm
      · intro cc hcc
        constructor
        · have hw : 2 * i * S.d + cc < S.L := by
            have : (2 * i + 1) * S.d ≤ S.L := Nat.mul_le_mul_right _ (by have := S.hNp; omega)
            rw [add_mul] at this; omega
          have hdec := (S.decode (n := n) (π := 2 * i) (by have := S.hNp; omega) hcc).2.1
          rw [add_assoc] at hdec
          have hpk' := hpk _ (hLD _ hw)
          rw [pc_blank _ _ (hnsi _ hw) (Or.inl hdec), pc_blank _ _ (hnsi _ hw) (Or.inl hdec),
            zero_add, zero_add] at hpk'
          have := S.spec_inj (hLD _ hw) (hbs _ hw) (hspj _ hw) Y Y' (hdig _ hw).2.2.1
            (hdig _ hw).2.2.2 hpk'
          simp only [hDY]; omega
        · have hw : (2 * i + 1) * S.d + cc < S.L := by
            have : (2 * i + 1 + 1) * S.d ≤ S.L := Nat.mul_le_mul_right _ (by have := S.hNp; omega)
            rw [add_mul] at this; omega
          have hdec := (S.decode (n := n) (π := 2 * i + 1) (by have := S.hNp; omega) hcc).2.1
          rw [add_assoc] at hdec
          have hpk' := hpk _ (hLD _ hw)
          rw [pc_blank _ _ (hnsi _ hw) (Or.inr hdec), pc_blank _ _ (hnsi _ hw) (Or.inr hdec),
            zero_add, zero_add] at hpk'
          have := S.spec_inj (hLD _ hw) (hbs _ hw) (hspj _ hw) Y Y' (hdig _ hw).2.2.1
            (hdig _ hw).2.2.2 hpk'
          simp only [hDY]; omega
      · intro π hπ _ _ hzero cc hcc
        have hw : π * S.d + cc < S.L := by
          have : (π + 1) * S.d ≤ S.L := Nat.mul_le_mul_right _ hπ
          rw [add_mul] at this; omega
        obtain ⟨e1, e2, -⟩ := S.decode (n := n) hπ hcc
        rw [add_assoc] at e1 e2
        have hpk' := hpk _ (hLD _ hw)
        rw [S.pc_echo_congr (hnsi _ hw) X X' (fun c' hc' => by
          rw [e1, e2]
          have := hzero c' hc'; simp only [hDX] at this; simp only [add_assoc]; omega)] at hpk'
        have := S.spec_inj (hLD _ hw) (hbs _ hw) (hspj _ hw) Y Y' (hdig _ hw).2.2.1
          (hdig _ hw).2.2.2 (add_left_cancel hpk')
        simp only [hDY]; omega

end Params

end Basis.Sparse
