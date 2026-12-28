import Basis.RLEdge4
import Basis.RLCdf

/-! # Dependence of the bad events on few coordinates (b1). -/

noncomputable section
namespace Basis
namespace RL
namespace Cfg
open Classical
variable (c : Cfg)

/-- coordinates of copies with annulus in `[k - 2R, k + R]` -/
def Sw (k : ℕ) : Finset c.ι := Finset.univ.filter (fun C => k ≤ c.ann C + 2 * c.R ∧ c.ann C ≤ k + c.R)

lemma pre_dep (ω ω' : c.Ω) (v w : c.GV) (hv : ω (c.vci v.2) = ω' (c.vci v.2))
    (hw : ω (c.vci w.2) = ω' (c.vci w.2)) : c.pre ω v w ↔ c.pre ω' v w := by
  unfold pre
  rw [c.vstep_dep ω ω' v.2 hv, c.vstep_dep ω ω' w.2 hw]

lemma ebk_dep (ω ω' : c.Ω) (v w : c.GV) (hv : ω (c.vci v.2) = ω' (c.vci v.2))
    (hw : ω (c.vci w.2) = ω' (c.vci w.2)) : c.ebk ω v w = c.ebk ω' v w := by
  unfold ebk
  rw [c.vstep_dep ω ω' v.2 hv, c.vstep_dep ω ω' w.2 hw]

lemma mem_Sw {k k' : ℕ} (z : c.Vtx k') (h1 : k ≤ k' + 2 * c.R) (h2 : k' ≤ k + c.R) :
    c.vci z ∈ c.Sw k := by
  simp only [Sw, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨h1, h2⟩

lemma adj_dep_aux (ω ω' : c.Ω) {k l : ℕ} (x : c.Vtx k) (y : c.Vtx l) (hlk : l ≤ k)
    (hkl : k ≤ l + c.R) (h : ∀ i ∈ c.Sw k, ω i = ω' i) (ha : c.adj ω ⟨k, x⟩ ⟨l, y⟩) :
    c.adj ω' ⟨k, x⟩ ⟨l, y⟩ := by
  have hx : ω (c.vci x) = ω' (c.vci x) := h _ (c.mem_Sw x (by omega) (by omega))
  have hy : ω (c.vci y) = ω' (c.vci y) := h _ (c.mem_Sw y (by omega) (by omega))
  refine ⟨(c.pre_dep ω ω' ⟨k, x⟩ ⟨l, y⟩ hx hy).1 ha.1, fun v' w' h1 h2 h3 => ?_⟩
  have hw' : ω (c.vci w'.2) = ω' (c.vci w'.2) := by
    have := h1.2.1; have := h1.2.2.1; simp only at *
    exact h _ (c.mem_Sw w'.2 (by omega) (by omega))
  have hv' : ω (c.vci v'.2) = ω' (c.vci v'.2) := by
    have := h2.2.1; have := h2.2.2.1; simp only at *
    exact h _ (c.mem_Sw v'.2 (by omega) (by omega))
  exact ha.2 v' w' ((c.pre_dep ω ω' _ _ hx hw').2 h1) ((c.pre_dep ω ω' _ _ hv' hy).2 h2)
    (by rw [c.ebk_dep ω ω' _ _ hx hw', c.ebk_dep ω ω' _ _ hv' hy]; exact h3)

lemma adj_dep (ω ω' : c.Ω) {k l : ℕ} (x : c.Vtx k) (y : c.Vtx l) (hlk : l ≤ k)
    (hkl : k ≤ l + c.R) (h : ∀ i ∈ c.Sw k, ω i = ω' i) :
    c.adj ω ⟨k, x⟩ ⟨l, y⟩ ↔ c.adj ω' ⟨k, x⟩ ⟨l, y⟩ :=
  ⟨c.adj_dep_aux ω ω' x y hlk hkl h, c.adj_dep_aux ω' ω x y hlk hkl (fun i hi => (h i hi).symm)⟩

lemma NE_dep (ω ω' : c.Ω) {k l : ℕ} (hlk : l ≤ k) (hkl : k ≤ l + c.R)
    (h : ∀ i ∈ c.Sw k, ω i = ω' i) : c.NE ω k l = c.NE ω' k l := by
  unfold NE
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  have hx : ω (c.vci x) = ω' (c.vci x) := h _ (c.mem_Sw x (by omega) (by omega))
  have hy : ω (c.vci y) = ω' (c.vci y) := h _ (c.mem_Sw y (by omega) (by omega))
  rw [c.adj_dep ω ω' x y hlk hkl h, c.vstep_dep ω ω' x hx, c.vstep_dep ω ω' y hy]

lemma convK_dep (ω ω' : c.Ω) {k l : ℕ} (hlk : l ≤ k) (hkl : k ≤ l + c.R)
    (h : ∀ i ∈ c.Sw k, ω i = ω' i) : c.convK ω k l = c.convK ω' k l := by
  unfold convK perr
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  congr 1; funext s; congr 2
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  have hx : ω (c.vci x) = ω' (c.vci x) := h _ (c.mem_Sw x (by omega) (by omega))
  have hy : ω (c.vci y) = ω' (c.vci y) := h _ (c.mem_Sw y (by omega) (by omega))
  rw [c.vstep_dep ω ω' x hx, c.vstep_dep ω ω' y hy]

lemma Sw_inter {k k' : ℕ} (h : (c.Sw k ∩ c.Sw k').Nonempty) : k ≤ k' + 3 * c.R ∧ k' ≤ k + 3 * c.R := by
  obtain ⟨C, hC⟩ := h
  simp only [Sw, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hC
  omega

end Cfg
end RL
end Basis
