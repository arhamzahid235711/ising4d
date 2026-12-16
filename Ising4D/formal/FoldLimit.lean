import Ising4D.formal.FoldMinimum

/-!
# A single-face comparison valid also at the critical point

The minimizing set is fixed before taking the free limit. In particular,
no continuity of an infinite reflected connectivity event is needed.
-/

namespace IsingLattice.FoldCut
open IsingCurrent Finset Filter
open scoped Topology
noncomputable section

variable {β : ℝ} {B : Finset Site} (R : LatticeMirror)

def reflected (β : ℝ) (x y : Site) :=
  (G β x - G β (R.reflect x)) * G β (R.reflect y - y)

def price (β : ℝ) (B : Finset Site) :=
  ∑ e ∈ arcs B, reflected R β e.1 e.2

theorem free_min (hs : R.Separates) (hβ : 0 ≤ β) (hB : (0 : Site) ∈ B)
    (hside : ∀ x ∈ B, 0 ≤ R.height x) {m : ℝ}
    (hm : ∀ A, Admissible R B A → m ≤ cost β B A) :
    m * (1 - G β (R.reflect 0)) ≤ price R β B := by
  choose T hT hc using R.close
  let V := fun S : Finset Site => T (B ∪ S)
  have hv : Tendsto V atTop atTop := tendsto_atTop_mono
    (fun S => (subset_union_right : S ⊆ B ∪ S).trans (hT _)) tendsto_id
  have hf (x y : Site) : Tendsto (fun S => finiteCorr (V S) β (pair x y)) atTop
      (𝓝 (G β (y-x))) := by
    rw [← freeCorr_pair hβ]
    exact (finiteCorr_tendsto hβ _).comp hv
  have hz (x : Site) : Tendsto (fun S => finiteCorr (V S) β (pair 0 x)) atTop
      (𝓝 (G β x)) := (finiteCorr_tendsto hβ _).comp hv
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.mul
    (tendsto_const_nhds.sub (hz _)))
    (tendsto_finset_sum (arcs B) (fun e _ => ((hz e.1).sub (hz (R.reflect e.1))).mul
      (hf e.2 (R.reflect e.2)))) ?_
  exact Eventually.of_forall fun S => finite_min R hs hβ hB hside
    (subset_union_left.trans (hT (B ∪ S))) (hc _) hm

theorem free_cut (hs : R.Separates) (hβ : 0 ≤ β) (hB : (0 : Site) ∈ B)
    (hside : ∀ x ∈ B, 0 ≤ R.height x) (h₀ : 0 < R.height 0)
    (hhalf : G β (R.reflect 0) ≤ 1/2) :
    ∃ A, Admissible R B A ∧ cost β B A ≤ 2 * price R β B := by
  obtain ⟨A,hA,h⟩ := minimizer R hB h₀ β
  refine ⟨A,hA,?_⟩
  have hn : 0 ≤ cost β B A := sum_nonneg fun e _ => exitWeight_nonneg hβ _ _ _
  have hm := free_min R hs hβ hB hside h
  linarith only [hm,mul_le_mul_of_nonneg_left hhalf hn]

end
end IsingLattice.FoldCut
