import Mathlib

/-! # Carry propagation through one block (proof.md §S (S2) cases (a), (b), (c)), abstractly.

Local positions `w < Np*d` (`w = π*d + c`: packet `π`, coordinate `c`), digit differences
`DA, DB` of the two labels, local carries `cl` with `DA w + DB w = r w * cl (w+1) − cl w`. -/

namespace Basis.Sparse

/-- previous packet, cyclically -/
def prv (Np π : ℕ) : ℕ := (π + Np - 1) % Np

lemma prv_succ {Np π : ℕ} (h : π + 1 < Np) : prv Np (π + 1) = π := by
  unfold prv
  rw [show π + 1 + Np - 1 = π + Np by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma prv_zero {Np : ℕ} (h : 0 < Np) : prv Np 0 = Np - 1 := by
  unfold prv; rw [zero_add, Nat.mod_eq_of_lt (by omega)]

lemma prv_lt {Np π : ℕ} (h : 0 < Np) : prv Np π < Np := Nat.mod_lt _ h

section
variable {r DA DB cl : ℕ → ℤ}

/-- a zero `DA` and a margin on `DB` kill the outgoing carry -/
lemma step_A {w : ℕ} (hrel : DA w + DB w = r w * cl (w + 1) - cl w) (hcl : |cl w| ≤ 1)
    (hcl' : |cl (w + 1)| ≤ 1) (hB : |DB w| + 2 ≤ r w) (hA : DA w = 0) :
    cl (w + 1) = 0 ∧ DB w = - cl w := by
  rw [hA, zero_add] at hrel
  have h1 : |r w * cl (w + 1)| ≤ r w - 1 := by
    rw [show r w * cl (w + 1) = DB w + cl w by linarith]
    have := abs_add_le (DB w) (cl w); linarith
  have hr : 0 < r w := by linarith [abs_nonneg (DB w)]
  have : cl (w + 1) = 0 := by
    by_contra hne
    have : 1 ≤ |cl (w + 1)| := Int.one_le_abs hne
    rw [abs_mul, abs_of_pos hr] at h1
    nlinarith
  refine ⟨this, ?_⟩
  rw [this, mul_zero] at hrel; linarith

/-- run through positions `[a, b)` with zero `DA` and zero incoming carry -/
lemma run_A {a b : ℕ} (hrel : ∀ w, a ≤ w → w < b → DA w + DB w = r w * cl (w + 1) - cl w)
    (hcl : ∀ w, a ≤ w → w ≤ b → |cl w| ≤ 1) (hr : ∀ w, a ≤ w → w < b → |DB w| < r w)
    (hA : ∀ w, a ≤ w → w < b → DA w = 0) (hca : cl a = 0) (hab : a ≤ b) :
    (∀ w, a ≤ w → w < b → DB w = 0) ∧ cl b = 0 := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨fun w h1 h2 => absurd h2 (by omega), hca⟩
  | succ b hab ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun w h1 h2 => hrel w h1 (by omega)) (fun w h1 h2 => hcl w h1 (by omega))
      (fun w h1 h2 => hr w h1 (by omega)) (fun w h1 h2 => hA w h1 (by omega))
    have e := hrel b hab (by omega)
    rw [hA b hab (by omega), ih2, zero_add, sub_zero] at e
    have hrb := hr b hab (by omega)
    have hrpos : 0 < r b := lt_of_le_of_lt (abs_nonneg _) hrb
    have hc1 := hcl (b + 1) (by omega) le_rfl
    have : cl (b + 1) = 0 := by
      by_contra hne
      have : 1 ≤ |cl (b + 1)| := Int.one_le_abs hne
      rw [e, abs_mul, abs_of_pos hrpos] at hrb
      nlinarith
    refine ⟨fun w h1 h2 => ?_, this⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
    · exact ih1 w h1 h
    · subst h; rw [e, this, mul_zero]

/-- case (a): position by position -/
theorem block_pos (L : ℕ) (hrel : ∀ w < L, DA w + DB w = r w * cl (w + 1) - cl w)
    (hr : ∀ w < L, 0 < r w) (hc0 : cl 0 = 0)
    (hstep : ∀ w < L, cl w = 0 → DA w = 0 ∧ DB w = 0) : ∀ w < L, DA w = 0 ∧ DB w = 0 := by
  have key : ∀ w ≤ L, cl w = 0 ∧ ∀ v < w, DA v = 0 ∧ DB v = 0 := by
    intro w
    induction w with
    | zero => exact fun _ => ⟨hc0, fun v hv => absurd hv (by omega)⟩
    | succ w ih =>
      intro hw
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨h3, h4⟩ := hstep w (by omega) h1
      have e := hrel w (by omega)
      rw [h3, h4, h1] at e
      have : cl (w + 1) = 0 := by
        rcases mul_eq_zero.1 (by linarith : r w * cl (w + 1) = 0) with h | h
        · exact absurd h (hr w (by omega)).ne'
        · exact h
      refine ⟨this, fun v hv => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hv with h | h
      · exact h2 v h
      · subst h; exact ⟨h3, h4⟩
  exact (key L le_rfl).2

/-- case (c): packet by packet -/
theorem block_packets (Np d : ℕ) (hc0 : cl 0 = 0)
    (hstep : ∀ π < Np, cl (π * d) = 0 →
      (∀ c < d, DA (π * d + c) = 0 ∧ DB (π * d + c) = 0) ∧ cl ((π + 1) * d) = 0) :
    ∀ w < Np * d, DA w = 0 ∧ DB w = 0 := by
  have key : ∀ π ≤ Np, cl (π * d) = 0 ∧ ∀ ρ < π, ∀ c < d, DA (ρ * d + c) = 0 ∧ DB (ρ * d + c) = 0 := by
    intro π
    induction π with
    | zero => exact fun _ => ⟨by simpa using hc0, fun ρ hρ => absurd hρ (by omega)⟩
    | succ π ih =>
      intro hπ
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨h3, h4⟩ := hstep π (by omega) h1
      refine ⟨h4, fun ρ hρ => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hρ with h | h
      · exact h2 ρ h
      · subst h; exact h3
  intro w hw
  have hd : 0 < d := by rcases Nat.eq_zero_or_pos d with h | h <;> [simp [h] at hw; exact h]
  have := (key Np le_rfl).2 (w / d) (by
    rw [Nat.div_lt_iff_lt_mul hd]; exact hw) (w % d) (Nat.mod_lt _ hd)
  rwa [mul_comm, Nat.div_add_mod] at this

/-- case (b): special label `A`, ordinary label `B` blank on packets `2o, 2o+1`. -/
theorem block_b (Np d o : ℕ) (hd : 0 < d) (ho : 2 * o + 1 < Np)
    (hrel : ∀ w < Np * d, DA w + DB w = r w * cl (w + 1) - cl w)
    (hcl : ∀ w ≤ Np * d, |cl w| ≤ 1) (hc0 : cl 0 = 0)
    (hB : ∀ w < Np * d, |DB w| + 2 ≤ r w)
    (hblank : ∀ c < d, DA (2 * o * d + c) = 0 ∧ DA ((2 * o + 1) * d + c) = 0)
    (hecho : ∀ π < Np, π ≠ 2 * o → π ≠ 2 * o + 1 →
      (∀ c < d, DB (prv Np π * d + c) = 0) → ∀ c < d, DA (π * d + c) = 0) :
    ∀ w < Np * d, DA w = 0 ∧ DB w = 0 := by
  have hNd : ∀ π < Np, (π + 1) * d ≤ Np * d := fun π hπ => Nat.mul_le_mul_right _ hπ
  have hr' : ∀ w < Np * d, |DB w| < r w := fun w hw => by linarith [hB w hw]
  -- packet step: zero DA on packet π and zero incoming carry
  have pstep : ∀ π < Np, cl (π * d) = 0 → (∀ c < d, DA (π * d + c) = 0) →
      (∀ c < d, DA (π * d + c) = 0 ∧ DB (π * d + c) = 0) ∧ cl ((π + 1) * d) = 0 := by
    intro π hπ h0 hA
    have hle := hNd π hπ
    have := run_A (a := π * d) (b := (π + 1) * d) (DA := DA) (DB := DB) (r := r) (cl := cl)
      (fun w h1 h2 => hrel w (by omega)) (fun w h1 h2 => hcl w (by omega))
      (fun w h1 h2 => hr' w (by omega))
      (fun w h1 h2 => by
        have := hA (w - π * d) (by rw [add_mul] at h2; omega)
        rwa [Nat.add_sub_cancel' h1] at this) h0 (by nlinarith)
    refine ⟨fun c hc => ⟨hA c hc, this.1 _ (by omega) (by rw [add_mul]; omega)⟩, this.2⟩
  -- blank packets: outgoing carries vanish
  have hblankA : ∀ w, 2 * o * d ≤ w → w < (2 * o + 2) * d → DA w = 0 := by
    intro w h1 h2
    have e1 : (2 * o + 1) * d = 2 * o * d + d := by ring
    have e2 : (2 * o + 2) * d = (2 * o + 1) * d + d := by ring
    by_cases hw : w < (2 * o + 1) * d
    · have h3 : w - 2 * o * d < d := by omega
      have := (hblank _ h3).1
      rwa [Nat.add_sub_cancel' h1] at this
    · have h3 : w - (2 * o + 1) * d < d := by omega
      have := (hblank _ h3).2
      rwa [Nat.add_sub_cancel' (by omega)] at this
  have hlast : (2 * o + 2) * d ≤ Np * d := hNd (2 * o + 1) ho
  have hcar : ∀ w, 2 * o * d ≤ w → w < (2 * o + 2) * d → cl (w + 1) = 0 :=
    fun w h1 h2 => (step_A (hrel w (by omega)) (hcl w (by omega)) (hcl (w + 1) (by omega))
      (hB w (by omega)) (hblankA w h1 h2)).1
  have hDB : ∀ w, 2 * o * d < w → w < (2 * o + 2) * d → DB w = 0 := by
    intro w h1 h2
    have := step_A (hrel w (by omega)) (hcl w (by omega)) (hcl (w + 1) (by omega))
      (hB w (by omega)) (hblankA w (by omega) h2)
    rw [this.2, show w = (w - 1) + 1 by omega, hcar (w - 1) (by omega) (by omega), neg_zero]
  have hZ1 : ∀ c < d, DA ((2 * o + 1) * d + c) = 0 ∧ DB ((2 * o + 1) * d + c) = 0 := by
    intro c hc
    refine ⟨(hblank c hc).2, hDB _ (by rw [add_mul]; omega) (by
      rw [show 2 * o + 2 = 2 * o + 1 + 1 by ring, add_mul (2 * o + 1)]; omega)⟩
  have hc2 : cl ((2 * o + 2) * d) = 0 := by
    have := hcar ((2 * o + 2) * d - 1) (by rw [add_mul]; omega) (by rw [add_mul]; omega)
    rwa [Nat.sub_add_cancel (by rw [add_mul]; omega)] at this
  -- forward through packets 2o+2 .. Np-1
  have fwd : ∀ π, 2 * o + 2 ≤ π → π < Np →
      (∀ c < d, DA (π * d + c) = 0 ∧ DB (π * d + c) = 0) ∧ cl ((π + 1) * d) = 0 := by
    intro π hπ
    induction π, hπ using Nat.le_induction with
    | base =>
      intro hN
      apply pstep _ hN hc2
      apply hecho _ hN (by omega) (by omega)
      rw [show 2 * o + 2 = 2 * o + 1 + 1 by ring, prv_succ (by omega)]
      exact fun c hc => (hZ1 c hc).2
    | succ π hπ ih =>
      intro hN
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      apply pstep _ hN ih2
      apply hecho _ hN (by omega) (by omega)
      rw [prv_succ hN]
      exact fun c hc => (ih1 c hc).2
  have hZlast : ∀ c < d, DB ((Np - 1) * d + c) = 0 := by
    intro c hc
    by_cases h : Np - 1 = 2 * o + 1
    · rw [h]; exact (hZ1 c hc).2
    · exact ((fwd (Np - 1) (by omega) (by omega)).1 c hc).2
  -- backward segment 0 .. 2o-1
  have bwd : ∀ π < 2 * o,
      (∀ c < d, DA (π * d + c) = 0 ∧ DB (π * d + c) = 0) ∧ cl ((π + 1) * d) = 0 := by
    intro π
    induction π with
    | zero =>
      intro h
      apply pstep 0 (by omega) (by simpa using hc0)
      apply hecho 0 (by omega) (by omega) (by omega)
      rw [prv_zero (by omega)]; exact hZlast
    | succ π ih =>
      intro h
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      apply pstep _ (by omega) ih2
      apply hecho _ (by omega) (by omega) (by omega)
      rw [prv_succ (by omega)]
      exact fun c hc => (ih1 c hc).2
  have hc2o : cl (2 * o * d) = 0 := by
    rcases Nat.eq_zero_or_pos o with h | h
    · subst h; simpa using hc0
    · have := (bwd (2 * o - 1) (by omega)).2
      rwa [Nat.sub_add_cancel (by omega)] at this
  have hZ0 : ∀ c < d, DA (2 * o * d + c) = 0 ∧ DB (2 * o * d + c) = 0 := by
    intro c hc
    refine ⟨(hblank c hc).1, ?_⟩
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h
      have := step_A (hrel (2 * o * d) (by nlinarith)) (hcl _ (by nlinarith))
        (hcl _ (by rw [add_mul] at hlast; omega)) (hB _ (by nlinarith))
        (by simpa using (hblank 0 hd).1)
      rw [add_zero, this.2, hc2o, neg_zero]
    · exact hDB _ (by omega) (by rw [add_mul]; omega)
  intro w hw
  have hdec : w = w / d * d + w % d := by rw [mul_comm, Nat.div_add_mod]
  have hπ : w / d < Np := by rw [Nat.div_lt_iff_lt_mul hd]; exact hw
  have hc := Nat.mod_lt w hd
  rw [hdec]
  rcases lt_trichotomy (w / d) (2 * o) with h | h | h
  · exact (bwd _ h).1 _ hc
  · rw [h]; exact hZ0 _ hc
  · rcases (show w / d = 2 * o + 1 ∨ 2 * o + 2 ≤ w / d by omega) with h' | h'
    · rw [h']; exact hZ1 _ hc
    · exact (fwd _ h' hπ).1 _ hc

end

end Basis.Sparse
