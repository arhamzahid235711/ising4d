import Ising4D.formal.ObstacleWindow

/-!
# Tail with two independent pinned kernel factors

The two displaced-to-ambient ratios are both kept inside the sum.
Subcritical summability at fixed endpoints justifies finite truncation
before using any of the estimates that are uniform in those endpoints.
-/

namespace IsingLattice.Charges

noncomputable section
open IsingCurrent CurrentSwitch Finset Filter Ordered Price Detector ConnectedHit HitProduct
open scoped Classical Topology

variable {S : Finset Site} {β C ξ η ε : ℝ} {z a v : S} {m r M N : ℕ}

variable {γ : ℝ}

def dualTail (γ : ℝ) (x y : Site) (l : ℕ) :=
  ∑' v : Site, if v ∈ box l then 0 else pinKernel γ x v * pinKernel γ y v

theorem dualTail_nonneg (hγ : 0 ≤ γ) (x y : Site) (l : ℕ) : 0 ≤ dualTail γ x y l := by
  refine tsum_nonneg fun v => ?_
  split
  · exact le_rfl
  · exact mul_nonneg (pinKernel_nonneg hγ _ _) (pinKernel_nonneg hγ _ _)

theorem dualTail_comm (γ : ℝ) (x y : Site) (l : ℕ) :
    dualTail γ x y l = dualTail γ y x l := by
  refine tsum_congr fun v => ?_
  rw [mul_comm]

theorem summable_dualTail (hγ : 0 ≤ γ) (hs : Summable (G γ)) (x y : Site) (l : ℕ) :
    Summable (fun v => if v ∈ box l then 0 else pinKernel γ x v * pinKernel γ y v) := by
  have h₁ (v) := mul_nonneg (pinKernel_nonneg hγ x v) (pinKernel_nonneg hγ y v)
  apply Summable.of_nonneg_of_le (fun v => ite_nonneg le_rfl (h₁ v)) _
    ((shiftedPair_summable hγ hs x).mul_right (2 + 1/G γ y))
  intro v
  refine le_trans (b:=pinKernel γ x v * pinKernel γ y v) ?_ ?_
  · split
    · exact h₁ v
    · exact le_rfl
  rw [shiftedPair_kernel,mul_comm (G γ v),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_div_of_nonneg_right (G_le_one hγ _) (G_nonneg hγ _)))
      (G_nonneg hγ _)) (pinKernel_nonneg hγ _ _)

theorem shiftedTail_le_dualTail (hγ : 0 ≤ γ) (hs : Summable (G γ)) (x y : Site) (l : ℕ) :
    shiftedTail γ x l ≤ dualTail γ x y l := by
  have hx : Summable (fun v => if v ∈ box l then 0 else shiftedPair γ x v) :=
    Summable.of_nonneg_of_le (fun v => by split <;> simp [shiftedPair_nonneg hγ]) (fun v => by
      split <;> simp [shiftedPair_nonneg hγ]) (shiftedPair_summable hγ hs x)
  refine hx.tsum_le_tsum (fun v => ?_) (summable_dualTail hγ hs x y l)
  split
  · exact le_rfl
  · rw [shiftedPair_kernel,mul_comm]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (G_nonneg hγ _)
      ((by norm_num : (1:ℝ) ≤ 2).trans (ratioCost_ge hγ y v))) (pinKernel_nonneg hγ _ _)

theorem dualTail_finite (hγ : 0 ≤ γ) (hs : Summable (G γ)) (x y : Site) (l : ℕ)
    (V : Finset Site) (hV : ∀ v ∈ V, l < maxRadius v) :
    ∑ v ∈ V, pinKernel γ x v * pinKernel γ y v ≤ dualTail γ x y l := by
  refine le_trans ?_ ((summable_dualTail hγ hs x y l).sum_le_tsum V
    (fun v _ => ite_nonneg le_rfl (mul_nonneg (pinKernel_nonneg hγ _ _)
      (pinKernel_nonneg hγ _ _))))
  exact sum_le_sum fun v hv => le_of_eq (if_neg (fun h => not_le_of_gt (hV v hv)
    (maxRadius_le.mpr h))).symm

end
end IsingLattice.Charges
