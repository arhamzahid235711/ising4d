import Ising4D.formal.PinVisitPoint
import Ising4D.formal.PinCostSum

/-!
# Averaging a local obstruction with the original pin weight

Enlarge the indicator of a point of the pinned cluster near v by
the number of points in the whole translated window. Points outside
the finite volume have zero contribution. The remaining convolution
still contains one complete factor G(v).
-/

namespace IsingLattice.Charges

noncomputable section

open Finset IsingCurrent Ordered
open scoped Classical

variable {S : Finset Site} {γ : ℝ}

def pinKernel (γ : ℝ) (x v : Site) : ℝ := G γ v * ratioCost γ x v

theorem pinKernel_nonneg (hγ : 0 ≤ γ) (x v : Site) : 0 ≤ pinKernel γ x v :=
  mul_nonneg (G_nonneg hγ _) (le_trans (by norm_num) (ratioCost_ge hγ _ _))

theorem shiftedPair_kernel (γ : ℝ) (x v : Site) :
    shiftedPair γ x v = G γ v * pinKernel γ x v := by
  rw [shiftedPair,pinKernel,sq,mul_assoc]

def noticed (S : Finset Site) (u : Site) (P : Set S) : ℝ :=
  if h : u ∈ S then if (⟨u,h⟩ : S) ∈ P then 1 else 0 else 0

theorem noticed_nonneg (u : Site) (P : Set S) : 0 ≤ noticed S u P := by
  unfold noticed
  split_ifs <;> simp

theorem noticed_bound (hγ : 0 ≤ γ) (hs : Summable (G γ)) (z a : S) (hz : z.val = 0)
    (u : Site) : integral (pinVisit γ z a) (noticed S u) ≤ pinKernel γ a.val u := by
  by_cases hu : u ∈ S
  · simp only [integral,noticed,dif_pos hu]
    refine (pinVisit_point hγ hs z a (⟨u,hu⟩ : S) hz).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add_right (by norm_num : (1:ℝ) ≤ 2) _)
      (G_nonneg hγ _)
  simpa only [integral,noticed,dif_neg hu,mul_zero,sum_const_zero] using pinKernel_nonneg hγ a.val u

theorem obstacle_union (P : Set S) (v : Site) (N : ℕ) :
    (if pinObstacle P v N then (1:ℝ) else 0) ≤ ∑ u ∈ box N, noticed S (v+u) P := by
  split
  next h =>
    obtain ⟨y,hy,hs⟩ := h
    refine le_trans ?_ (single_le_sum (f := fun u => noticed S (v+u) P)
      (fun _ _ => noticed_nonneg _ _) (maxRadius_le.mp hs))
    simp [noticed,show v+(y.val-v) = y.val by abel,y.property,hy]
  exact sum_nonneg fun _ _ => noticed_nonneg _ _

theorem obstacle_bound (hγ : 0 ≤ γ) (hs : Summable (G γ)) (z a : S) (hz : z.val = 0)
    (v : Site) (N : ℕ) :
    integral (pinVisit γ z a) (fun P => if pinObstacle P v N then 1 else 0) ≤
      ∑ u ∈ box N, pinKernel γ a.val (v+u) := by
  calc
    _ ≤ ∑ P, pinVisit γ z a P * ∑ u ∈ box N, noticed S (v+u) P :=
      sum_le_sum fun P _ => mul_le_mul_of_nonneg_left (obstacle_union P v N) (pinVisit_nonneg hγ hs z a P)
    _ ≤ _ := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_le_sum fun _ _ => noticed_bound hγ hs z a hz _

theorem obstacles_bound (hγ : 0 ≤ γ) (hs : Summable (G γ)) (z a : S) (hz : z.val = 0)
    (b : Site) (l N : ℕ) :
    integral (pinVisit γ z a) (shiftedObstacles γ b l N) ≤
      ∑ u ∈ box N, ∑ v ∈ beyond S l,
        G γ v * (pinKernel γ b v * pinKernel γ a.val (v+u)) := by
  simp only [integral,obstacles_sum,mul_sum]
  rw [sum_comm, sum_comm (s:=box N)]
  refine sum_le_sum fun v _ => ?_
  simp only [mul_left_comm (pinVisit γ z a _) (shiftedPair γ b v),← mul_sum]
  simp only [← mul_assoc,← shiftedPair_kernel]
  exact mul_le_mul_of_nonneg_left (obstacle_bound hγ hs z a hz v N)
    (shiftedPair_nonneg hγ b v)

end
end IsingLattice.Charges
