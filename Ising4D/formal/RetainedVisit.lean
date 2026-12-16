import Ising4D.formal.DualTail
import Ising4D.formal.PinVisitLocal
import Ising4D.formal.ShiftedSingle
import Ising4D.formal.ShiftedDouble

/-!
# Retaining the point factor at a displaced inverse

Only a rejected shifted endpoint loses the inverse. Its two raw
terms have exactly the shapes in the single and double shifted sums.
A finite set of marks can be selected before the integration.
-/

namespace IsingLattice.Charges

noncomputable section
open IsingCurrent CurrentSwitch Finset Filter Ordered Price Detector ConnectedHit HitProduct
open scoped Classical Topology

variable {S : Finset Site} {β C ξ η ε : ℝ} {z a v : S} {m r M N : ℕ}

variable {x y p : Site} {A l : ℕ}

def singleDrop (β η : ℝ) (x : Site) (r A : ℕ) (p : Site) :=
  if shiftedGood β η x x 0 0 r A p then 0
  else G β p * G β p * (G β (p-x)/G β x)

def doubleDrop (β η : ℝ) (x y : Site) (r A : ℕ) (p : Site) :=
  if shiftedGood β η x y 0 0 r A p then 0
  else G β p * G β p * (G β (p-x)/G β x) * (G β (p-y)/G β y)

theorem drop_bound (hβ : 0 ≤ β) (hC : 0 ≤ C) {X : ℝ}
    (h : X ≤ G β p * (C + if eligible β η r A (p-x)
      then G β (p-x)/G β x*C else G β (p-x)/G β x)) (y : Site) :
    pinKernel β y p * X ≤ C * (pinKernel β x p * pinKernel β y p) +
      (2 * singleDrop β η x r A p + doubleDrop β η x y r A p) := by
  have hx := div_nonneg (G_nonneg hβ (p-x)) (G_nonneg hβ x)
  have hy := div_nonneg (G_nonneg hβ (p-y)) (G_nonneg hβ y)
  have hp := G_nonneg hβ p
  have hk := pinKernel_nonneg hβ y p
  refine (mul_le_mul_of_nonneg_left h hk).trans ?_
  by_cases ha : eligible β η r A (p-x)
  · rw [if_pos ha]
    refine le_add_of_le_of_nonneg ?_ ?_
    · rw [mul_comm,← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hk
      rw [pinKernel,ratioCost]
      linarith only [mul_nonneg hp hC]
    · unfold singleDrop doubleDrop
      split_ifs <;> positivity
  · have h₁ : ¬ shiftedGood β η x x 0 0 r A p := fun g => ha g.2.2.1
    have h₂ : ¬ shiftedGood β η x y 0 0 r A p := fun g => ha g.2.2.1
    rw [if_neg ha,singleDrop,doubleDrop,if_neg h₁,if_neg h₂]
    have he : pinKernel β y p * (G β p * (C + G β (p-x)/G β x)) =
        C * G β p * pinKernel β y p +
          (2 * (G β p * G β p * (G β (p-x)/G β x)) +
            G β p * G β p * (G β (p-x)/G β x) * (G β (p-y)/G β y)) := by
      unfold pinKernel ratioCost
      ring
    rw [he,← mul_assoc C]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hp
        ((by norm_num : (1:ℝ) ≤ 2).trans (ratioCost_ge hβ x p))) hC) hk) le_rfl

theorem pin_sum (β : ℝ) (z a b : S) (m : ℕ) (V : Finset S) :
    integral (pinVisit β z a) (fun P => ∑ v ∈ V, pinKernel β b.val v.val *
      if v ∈ P then singleInverse (markRef S β v m) (P ∩ hitRegion S v.val m) else 0) =
    ∑ v ∈ V, pinKernel β b.val v.val * pinReciprocal β z a v m := by
  simp only [integral,pinReciprocal,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem retained_sum (hβ : 0 ≤ β) (hs : Summable (G β)) (hC : 0 ≤ C)
    (z a b : S) (V : Finset S) (hV : ∀ v ∈ V, l < maxRadius v.val)
    (h : ∀ v ∈ V, pinReciprocal β z a v m ≤ G β v.val *
      (C + if eligible β η r A (v.val-a.val)
        then G β (v.val-a.val)/G β a.val*C else G β (v.val-a.val)/G β a.val)) :
    integral (pinVisit β z a) (fun P => ∑ v ∈ V, pinKernel β b.val v.val *
      if v ∈ P then singleInverse (markRef S β v m) (P ∩ hitRegion S v.val m) else 0) ≤
    C*dualTail β a.val b.val l +
      (2*(∑ v ∈ V.map (embedSites S), singleDrop β η a.val r A v) +
        ∑ v ∈ V.map (embedSites S), doubleDrop β η a.val b.val r A v) := by
  have hH : ∀ p ∈ V.map (embedSites S), l < maxRadius p := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hp
    exact hV v hv
  have h₁ := dualTail_finite hβ hs a.val b.val l _ hH
  rw [sum_map] at h₁
  rw [pin_sum,sum_map,sum_map]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h₁ hC) le_rfl)
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun v hv => drop_bound hβ hC (h v hv) b.val

end
end IsingLattice.Charges
