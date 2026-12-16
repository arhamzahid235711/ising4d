import Ising4D.formal.PinAveraged
import Ising4D.formal.DualTail
import Ising4D.formal.RateMark

/-!
# Combining the extension and the ordered removal

The two shifted normalizers are cancelled only after the common mark
has been charged. The bound is in full lattice units for a translated
mark. In particular the deterministic ratio never has to be bounded
uniformly at every displaced site.
-/

namespace IsingLattice.Charges
noncomputable section
open Filter Finset Real Narrow PalmEstimate IsingCurrent Price Ordered
open scoped Classical Topology

variable {S : Finset Site} {β L D U : ℝ} {z a b : S} {r d l : ℕ}

def RemovalAt (β : ℝ) (z a b : S) (r l : ℕ) (L D : ℝ) : Prop :=
  integral (pinVisit β z a) (fun P => pinMiddle β z b r P - pinGlobal β z b P) ≤
    L * dualTail β a.val b.val l + D

theorem shifted_leg (hβ : 0 ≤ β) (c z v : Site) :
    G β (z-c) * pinKernel β (c-z) v ≤ 2*G β v*(G β (z-c)+G β (z+v-c)) := by
  have hh := ratioCost_cancel hβ (c-z) v
  rw [show G β (c-z)=G β (z-c) by rw [← neg_sub z c,G_neg hβ],show v-(c-z)=z+v-c by abel] at hh
  rw [pinKernel,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (hh.trans
    (show 2*G β (z-c)+G β (z+v-c) ≤ 2*(G β (z-c)+G β (z+v-c)) by
      linarith only [G_nonneg hβ (z+v-c)])) (G_nonneg hβ _)).trans_eq (by ring)

theorem dualTail_charge (hβ : 0 ≤ β) (hs : Summable (G β)) (c y z : Site) (l : ℕ) :
    poleWeight β c y z * dualTail β (c-z) (y-z) l ≤ 4 * lossWeight β c y l z := by
  have hu := (summable_dualTail hβ hs (c-z) (y-z) l).mul_left (poleWeight β c y z)
  have hv := (lossTerm_summable hβ hs c y l z).mul_left 4
  rw [dualTail,lossWeight,← tsum_mul_left,← tsum_mul_left]
  refine hu.tsum_le_tsum (fun v => ?_) hv
  split
  · simp
  rw [poleWeight,mul_mul_mul_comm]
  refine (mul_le_mul (shifted_leg hβ c z v) (shifted_leg hβ y z v)
    (mul_nonneg (G_nonneg hβ _) (pinKernel_nonneg hβ _ _))
    (mul_nonneg (mul_nonneg zero_le_two (G_nonneg hβ _))
      (add_nonneg (G_nonneg hβ _) (G_nonneg hβ _)))).trans_eq ?_
  ring

theorem RemovalAt.combined (h : RemovalAt β z a b r l L D)
    (hβ : 0 ≤ β) (hs : Summable (G β)) (hU : 0 ≤ U)
    (he : integral (pinVisit β z a) (fun P => pinLocal β z b d r P - pinMiddle β z b r P) ≤
      U * shiftedTail β b.val l + D) :
    integral (pinVisit β z a) (fun P => pinLocal β z b d r P - pinGlobal β z b P) ≤
      (U+L)*dualTail β a.val b.val l + 2*D := by
  have hh := shiftedTail_le_dualTail hβ hs b.val a.val l
  rw [dualTail_comm] at hh
  have hu := he.trans (add_le_add (mul_le_mul_of_nonneg_left hh hU) le_rfl)
  unfold RemovalAt at h
  simp only [integral,mul_sub,sum_sub_distrib] at h hu ⊢
  linarith only [h,hu]

end
end IsingLattice.Charges
