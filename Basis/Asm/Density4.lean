import Basis.Asm.Density3
import Basis.Asm.LayersSpec

/-! # Density, part 4 (b2 helper): pieces, reindexing, fresh masses, and the abstract
assembly of the four error terms. -/

namespace Basis
namespace Dens
open MeasureTheory Set

/-! ## Pieces -/

lemma piece_eq (a : Step) (K r : ℕ) : a.piece K r =
    ⟨a.lo + r * ((a.hi - a.lo) / K), a.lo + r * ((a.hi - a.lo) / K) + (a.hi - a.lo) / K, a.ht⟩ := by
  simp only [Step.piece, Step.mk.injEq]; refine ⟨by ring, by ring, trivial⟩

lemma piece_conv_sum (a : Step) {K : ℕ} (hK : 1 ≤ K) (h : a.lo ≤ a.hi) (b : Step) (s : ℝ) :
    ∑ r : Fin K, (a.piece K r).conv b s = a.conv b s := by
  rw [Fin.sum_univ_eq_sum_range (fun r => (a.piece K r).conv b s)]
  simp_rw [piece_eq]
  rw [Step.conv_cells _ _ _ (div_nonneg (by linarith) (Nat.cast_nonneg _))]
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have e : a.lo + (K : ℝ) * ((a.hi - a.lo) / K) = a.hi := by field_simp; ring
  rw [e]

lemma piece_conv_sum' (a : Step) {K : ℕ} (hK : 1 ≤ K) (h : a.lo ≤ a.hi) (b : Step) (s : ℝ) :
    ∑ r : Fin K, b.conv (a.piece K r) s = b.conv a s := by
  simp_rw [Step.conv_comm b]; exact piece_conv_sum a hK h b s

lemma piece_cdf_sum (a : Step) {K : ℕ} (hK : 1 ≤ K) (h : a.lo ≤ a.hi) (c : ℝ) :
    ∑ r : Fin K, (a.piece K r).cdf c = a.cdf c := by
  rw [Fin.sum_univ_eq_sum_range (fun r => (a.piece K r).cdf c)]
  exact Step.sum_piece_cdf a hK h c

lemma piece_mass_sum (a : Step) {K : ℕ} (hK : 1 ≤ K) :
    ∑ r : Fin K, (a.piece K r).mass = a.mass := by
  rw [Fin.sum_univ_eq_sum_range (fun r => (a.piece K r).mass)]
  exact Step.sum_piece_mass a hK

/-! ## Fresh masses -/

lemma fresh_mass {F : Fresh} {ξ : ℝ} (hG : Grid F ξ) (hξ : ξ ≤ 1) (k : ℕ) :
    ∑ m, ((F.st m).toAnn k).mass ≤ 4 * √3 ^ k := by
  have hn0 : (0:ℝ) < F.n := by exact_mod_cast hG.1
  have hk := sqrt3_pos k
  have hb : ∀ m : Fin F.n, ((F.st m).toAnn k).mass ≤ 4 * √3 ^ k / F.n := by
    intro m
    obtain ⟨hl, hh, h0, hap⟩ := hG.2 m
    have hlh := grid_cell hG m
    have hht : (F.st m).ht ≤ 2 := by
      have := (abs_le.1 (hap _ le_rfl hlh.2.2.le)).2
      have := psiLoc_le hlh.1
      linarith
    have e : ((F.st m).toAnn k).mass = (F.st m).ht * (2 / F.n) * √3 ^ k := by
      simp only [Step.mass, Step.toAnn]
      rw [three_pow_eq, hl, hh]; field_simp; ring
    rw [e]
    calc (F.st m).ht * (2 / F.n) * √3 ^ k ≤ 2 * (2 / F.n) * √3 ^ k := by gcongr
      _ = 4 * √3 ^ k / F.n := by ring
  calc ∑ m, ((F.st m).toAnn k).mass ≤ ∑ _m : Fin F.n, 4 * √3 ^ k / F.n :=
        Finset.sum_le_sum fun m _ => hb m
    _ = 4 * √3 ^ k := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

/-! ## Reindexing -/

lemma sum_finCongr {N1 N2 : ℕ} (e : N1 = N2) {M : Type*} [AddCommMonoid M] (f : Fin N1 → M)
    (g : Fin N2 → M) (h : ∀ m : Fin N1, f m = g ⟨m, e ▸ m.2⟩) : ∑ m, f m = ∑ m, g m :=
  Fintype.sum_equiv (finCongr e) _ _ (fun m => by rw [h]; rfl)

/-! ## Assembly of the four error terms -/

theorem assemble {P : Finset (ℕ × ℕ)} {n : ℕ} {A B C Ψ : ℕ × ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hA : ∀ q, Integrable (A q)) (hB : ∀ q, Integrable (B q)) (hC : ∀ q, Integrable (C q))
    (hΨ : ∀ q, Integrable (Ψ q)) (hG : ∀ s, G s = (∑ q ∈ P, A q s) / 2) {e1 e2 e3 e4 : ℝ}
    (h1 : ∀ q ∈ P, ∫ s in Ico ((3:ℝ) ^ n) (3 ^ (n + 1)), |A q s - B q s| ≤ e1)
    (h2 : ∀ q ∈ P, ∫ s in Ico ((3:ℝ) ^ n) (3 ^ (n + 1)), |B q s - C q s| ≤ e2)
    (h3 : ∀ q ∈ P, ∫ s in Ico ((3:ℝ) ^ n) (3 ^ (n + 1)), |C q s - Ψ q s| ≤ e3)
    (h4 : ∀ s ∈ Ico ((3:ℝ) ^ n) (3 ^ (n + 1)), |(∑ q ∈ P, Ψ q s) / 2 - 1| ≤ e4) :
    ∫ s in Ico ((3:ℝ) ^ n) (3 ^ (n + 1)), |G s - 1| ≤
      P.card * (e1 + e2 + e3) / 2 + 2 * 3 ^ n * e4 := by
  set D := Ico ((3:ℝ) ^ n) (3 ^ (n + 1)) with hD
  have hDf : volume D ≠ ⊤ := by rw [hD, Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  have h3n : (3:ℝ) ^ n ≤ 3 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hvol : volume.real D = 2 * 3 ^ n := by
    rw [hD, Real.volume_real_Ico_of_le h3n, pow_succ]; ring
  have iT : ∀ q, Integrable (fun s => |A q s - B q s| + |B q s - C q s| + |C q s - Ψ q s|) :=
    fun q => ((((hA q).sub (hB q)).abs.add ((hB q).sub (hC q)).abs)).add ((hC q).sub (hΨ q)).abs
  have iS : IntegrableOn (fun s => |(∑ q ∈ P, Ψ q s) / 2 - 1|) D :=
    (((integrable_finset_sum P fun q _ => hΨ q).div_const 2).integrableOn.sub
      (integrableOn_const hDf)).abs
  have iR : IntegrableOn (fun s => (∑ q ∈ P, (|A q s - B q s| + |B q s - C q s| +
      |C q s - Ψ q s|)) / 2 + |(∑ q ∈ P, Ψ q s) / 2 - 1|) D :=
    ((integrable_finset_sum P fun q _ => iT q).div_const 2).integrableOn.add iS
  have iG : IntegrableOn (fun s => |G s - 1|) D := by
    have : (fun s => |G s - 1|) = fun s => |(∑ q ∈ P, A q s) / 2 - 1| := by
      funext s; rw [hG]
    rw [this]
    exact (((integrable_finset_sum P fun q _ => hA q).div_const 2).integrableOn.sub
      (integrableOn_const hDf)).abs
  have ptw : ∀ s, |G s - 1| ≤ (∑ q ∈ P, (|A q s - B q s| + |B q s - C q s| +
      |C q s - Ψ q s|)) / 2 + |(∑ q ∈ P, Ψ q s) / 2 - 1| := by
    intro s; rw [hG]
    have hs : ∑ q ∈ P, ((A q s - B q s) + (B q s - C q s) + (C q s - Ψ q s)) =
        ∑ q ∈ P, A q s - ∑ q ∈ P, Ψ q s := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun q _ => by ring
    have e : (∑ q ∈ P, A q s) / 2 - 1 =
        (∑ q ∈ P, ((A q s - B q s) + (B q s - C q s) + (C q s - Ψ q s))) / 2 +
          ((∑ q ∈ P, Ψ q s) / 2 - 1) := by rw [hs]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
    rw [abs_div, abs_of_pos (two_pos : (0:ℝ) < 2)]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    exact abs_add_three _ _ _
  calc ∫ s in D, |G s - 1| ≤ ∫ s in D, ((∑ q ∈ P, (|A q s - B q s| + |B q s - C q s| +
        |C q s - Ψ q s|)) / 2 + |(∑ q ∈ P, Ψ q s) / 2 - 1|) :=
        setIntegral_mono_on iG iR measurableSet_Ico fun s _ => ptw s
    _ = (∑ q ∈ P, ((∫ s in D, |A q s - B q s|) + (∫ s in D, |B q s - C q s|) +
        ∫ s in D, |C q s - Ψ q s|)) / 2 + ∫ s in D, |(∑ q ∈ P, Ψ q s) / 2 - 1| := by
        rw [integral_add ((integrable_finset_sum P fun q _ => iT q).div_const 2).integrableOn iS,
          integral_div, integral_finsetSum _ fun q _ => (iT q).integrableOn]
        congr 2
        refine Finset.sum_congr rfl fun q _ => ?_
        have a1 : IntegrableOn (fun s => |A q s - B q s|) D := ((hA q).sub (hB q)).abs.integrableOn
        have a2 : IntegrableOn (fun s => |B q s - C q s|) D := ((hB q).sub (hC q)).abs.integrableOn
        have a3 : IntegrableOn (fun s => |C q s - Ψ q s|) D := ((hC q).sub (hΨ q)).abs.integrableOn
        have a12 : IntegrableOn (fun s => |A q s - B q s| + |B q s - C q s|) D := a1.add a2
        rw [integral_add a12 a3, integral_add a1 a2]
    _ ≤ (∑ _q ∈ P, (e1 + e2 + e3)) / 2 + ∫ _s in D, e4 := by
        refine add_le_add (div_le_div_of_nonneg_right (Finset.sum_le_sum fun q hq => ?_)
          (by norm_num)) (setIntegral_mono_on iS (integrableOn_const hDf) measurableSet_Ico h4)
        exact add_le_add (add_le_add (h1 q hq) (h2 q hq)) (h3 q hq)
    _ = P.card * (e1 + e2 + e3) / 2 + 2 * 3 ^ n * e4 := by
        rw [Finset.sum_const, nsmul_eq_mul, setIntegral_const, hvol, smul_eq_mul]

end Dens
end Basis
