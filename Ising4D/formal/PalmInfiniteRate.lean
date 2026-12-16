import Ising4D.formal.PalmTransformRate

/-!
# Uniform transforms for the whole lattice

The spin tail pays for all common sites omitted at the finite cutoff.
For the annulus the inner radius can itself exceed that cutoff. The
denominator of the final error is the full visit clock.
-/

namespace IsingLattice.PalmEstimate

open Finset Filter Real
open scoped Classical Topology
noncomputable section

variable {β A C K a d ε : ℝ} {L r U n : ℕ}
open Thermal
variable {t : ℝ}

variable {s H M b u x y : ℝ}

def infiniteCost (H : ℝ) := 2 * (42200+3*H)

theorem infiniteCost_pos (hH : 0 ≤ H) : 0 < infiniteCost H := by
  unfold infiniteCost
  positivity

theorem combined_cost (hs : 0 ≤ s) (hu : s ≤ u)
    (ht : 4*y ≤ H*x) (hw : d ≤ 2*x) (hy : 0 ≤ y) :
    12*s*y + 21100*d*u ≤ (42200+3*H)*x*u := by
  have ht' := mul_le_mul_of_nonneg_right ht (hs.trans hu)
  have hs' := mul_le_mul_of_nonneg_right hu hy
  have hw' := mul_le_mul_of_nonneg_right hw (hs.trans hu)
  linarith only [ht',hs',hw']

theorem infinite_budget (h : Inputs β A C M ε U) (hε : 0 < ε) (hε' : ε < 1)
    (ha : Ample A (growthCost A C) M ε (mass β U)) (hH : 0 ≤ H)
    (hl : 4*(infiniteBubble β - bubble (G β) U) ≤ mass β U)
    (ht : 4*(infiniteBubble β - bubble (G β) U)/mass β U ≤ H*(mass β U)^(-1+ε)) :
    InfiniteRates β ε (infiniteCost H) := by
  obtain ⟨n,d,R,hd,hda,hn,hR,hU,hi,hf,ho,hw⟩ :=
    exists_mesh h.1 h.2.1 h.2.2.1 h.growth h.mix hε hε'.le ha
  have hp : 0 < mass β U := zero_lt_one.trans_le ha.1
  have hb : mass β U ≤ fullClock β := clock_upper h.1 h.2.1 U
  have hb' := hp.trans_le hb
  have hb'' : fullClock β ≤ 2*mass β U := by
    have h' := clock_tail h.1 h.2.1 U
    unfold mass
    unfold mass at hl
    linarith only [h',hl]
  have hc := decay_transfer hb' hb'' (by linarith : -1 ≤ -1+ε) (by linarith)
  have hy : 0 ≤ infiniteBubble β - bubble (G β) U :=
    sub_nonneg.mpr ((G_sq_summable h.1 h.2.1).sum_le_tsum _ fun _ _ => sq_nonneg _)
  have hy' := div_nonneg hy hp.le
  rw [mul_div_assoc] at ht
  have hu : weightSum β (box (R (n+1))) = mass β U := by rw [hU]; rfl
  have hc' : (42200+3*H)*(mass β U)^(-1+ε) ≤ infiniteCost H*(fullClock β)^(-1+ε) := by
    apply (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 42200+3*H)).trans
    exact le_of_eq (by unfold infiniteCost; ring)
  intro s hs
  constructor
  · have hm := full_mesh_transform h.1 h.2.1 hp hd hda hs hn hR hu hi hf
    rw [hU] at hm
    have he := combined_cost hs (by nlinarith : s ≤ (1+s)^2) ht hw hy'
    apply hm.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hc' (sq_nonneg _))
    linarith only [he,mul_nonneg hs hy',mul_nonneg (div_nonneg hd.le hp.le) (sq_nonneg (1+s))]
  · intro r
    have hs' : 0 ≤ 2*s := by positivity
    have hm := full_mesh_annular h.1 h.2.1 hp hd hda hs' hn hR hu hi hf ho r
    obtain ⟨he,hv⟩ := visit_parameters hb' (show 4*fullVisitBubble β = fullClock β by
      rw [fullVisitBubble,mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]) β r s
    rw [hU,he,hv] at hm
    have hsl : 2*s ≤ (1+2*s)^4 := by
      have h₁ : 1 ≤ 1+2*s := by linarith
      exact (show 2*s ≤ 1+2*s by linarith).trans (le_self_pow₀ h₁ (by norm_num))
    have he' := combined_cost hs' hsl ht hw hy'
    have hv' := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hy hp hb)
      (by positivity : 0 ≤ 12*(2*s))
    apply hm.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hc' (by positivity))
    linarith only [hv',he']


end
end IsingLattice.PalmEstimate
