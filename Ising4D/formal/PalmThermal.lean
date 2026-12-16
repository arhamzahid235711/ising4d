import Ising4D.formal.PalmActual
import Ising4D.formal.PalmInfiniteRate
import Ising4D.formal.ReciprocalUpper

/-!
# Quantitative transforms and reciprocal for the actual Ising lattice

The constants precede the temperature limit. Each transform bound
holds simultaneously at every indicated radius and all s ≥ 0.
The inverse moment uses the separate lower-tail estimate.
-/

namespace IsingLattice.PalmEstimate

open Finset Filter Real
open scoped Classical Topology
noncomputable section

variable {β A C K a d ε : ℝ} {L r U n : ℕ}
open Thermal
variable {t : ℝ}


theorem laplace_lattice (hε : 0 < ε) (hε' : ε < 1) :
    ∃ K J : ℝ, 0 ≤ K ∧ 0 ≤ J ∧ ∀ᶠ t in 𝓝[>] 0,
      (∀ U : ℕ, U ≤ rho t → BoxRates (betaC-t) ε K U) ∧
      InfiniteRates (betaC-t) ε J := by
  obtain ⟨M,hM⟩ := actual_inputs hε
  obtain ⟨K,hK,hU⟩ := uniform_boxes irCost relativeCost M hε hε'
  have hp := (show (0:ℝ) ≤ 2 by norm_num).trans (tailCost_ge hε)
  refine ⟨K,_,hK,(infiniteCost_pos hp).le,?_⟩
  filter_upwards [hM,reciprocal_inputs hε hε'.le,
    outerMass_atTop.eventually (Ample.eventually irCost
      (growthCost irCost relativeCost) M hε hε')] with t h he ha
  exact ⟨hU h,infinite_budget h hε hε' ha hp he.1 he.2.1⟩

theorem reciprocal_lattice (hε : 0 < ε) (hε' : ε < 1/4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] 0,
      |2*fullVisitBubble (betaC-t) * reciprocal (betaC-t) - 1| ≤
        K*(B t)^(-1/4+ε) := by
  have he : ε < 1 := by linarith
  obtain ⟨M,hM⟩ := actual_inputs hε
  obtain ⟨K,hK,hU⟩ := power_full_reciprocal irCost relativeCost M hε he (tailCost_ge hε)
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [hM,reciprocal_inputs hε he.le,CutoffRange.eventually,
    outerMass_atTop.eventually (Ample.eventually irCost
      (growthCost irCost relativeCost) M hε he)] with t h ht hc ha
  have hp := zero_lt_one.trans_le (hc.clock_bounds.1.trans hc.clock_bounds.2.1)
  have hb := decay_transfer hp ht.2.2 (by linarith : -1 ≤ -1/4+ε) (by linarith)
  apply (hU h ha ht.1 ht.2.1).trans
  exact (mul_le_mul_of_nonneg_left hb hK).trans_eq (by ring)

theorem error_limit {f g : ℝ → ℝ} {y : ℝ} (hg : Tendsto g (𝓝[>] 0) atTop)
    (hd : d < 0) (h : ∀ᶠ t in 𝓝[>] 0, |f t - y| ≤ K*(g t)^d) :
    Tendsto f (𝓝[>] 0) (𝓝 y) := by
  have ht := (tendsto_rpow_neg_atTop (neg_pos.mpr hd)).comp hg
  have hs : Tendsto (fun t => K*(g t)^d) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def,neg_neg,mul_zero] using ht.const_mul K
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
    dist_nonneg) (by simpa only [Real.dist_eq] using h) hs)

theorem reciprocal_limit :
    Tendsto (fun t => 2*fullVisitBubble (betaC-t) * reciprocal (betaC-t))
      (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨K,_,hK⟩ := reciprocal_lattice (show (0:ℝ) < 1/8 by norm_num) (by norm_num)
  exact error_limit bubble_atTop (by norm_num : -(1:ℝ)/4+1/8 < 0) hK

theorem transform_limit (s : ℝ) (hs : 0 ≤ s) :
    Tendsto (fun t => fullTransform (betaC-t) (s/(2*fullVisitBubble (betaC-t))))
      (𝓝[>] 0) (𝓝 (1/(1+s)^2)) := by
  obtain ⟨_,K,_,_,hK⟩ := laplace_lattice (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  apply error_limit (K := K*(1+2*s)^2) fullClock_atTop (by norm_num : -(1:ℝ)+1/2 < 0)
  filter_upwards [hK] with t h
  have hh := (h.2 (2*s) (by positivity)).1
  have he : 2*s/fullClock (betaC-t) = s/(2*fullVisitBubble (betaC-t)) := by
    rw [fullVisitBubble]
    ring
  rw [he,show 2*s/2 = s by ring,mul_right_comm] at hh
  exact hh

theorem g_upper_rate (hε : 0 < ε) (hε' : ε < 1/4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] 0,
      0 ≤ g (betaC-t) ∧ g (betaC-t) ≤
        (1+K*(B t)^(-1/4+ε))/(2*fullVisitBubble (betaC-t)) := by
  obtain ⟨K,hK,h⟩ := reciprocal_lattice hε hε'
  refine ⟨K,hK,?_⟩
  filter_upwards [CutoffRange.eventually,h] with t hc ht
  obtain ⟨hβ,_,hs⟩ := hc.subcritical
  have hp := zero_lt_one.trans_le ((clock_lower hβ hs 0).trans (clock_upper hβ hs _))
  refine ⟨g_nonneg hβ hs,(g_le_reciprocal hβ hs).trans ?_⟩
  rw [le_div_iff₀ (by unfold fullVisitBubble; positivity),mul_comm]
  linarith only [(abs_le.mp ht).2]

theorem g_bubble_upper :
    ∀ᶠ t in 𝓝[>] 0, 0 ≤ g (betaC-t) ∧ g (betaC-t) ≤ 4/B t := by
  filter_upwards [CutoffRange.eventually,
    reciprocal_limit.eventually_lt_const (show (1:ℝ)<2 by norm_num)] with t hc ht
  obtain ⟨hβ,_,hs⟩ := hc.subcritical
  have hp := zero_lt_one.trans_le (hc.clock_bounds.1.trans hc.clock_bounds.2.1)
  have hv : B t ≤ fullClock (betaC-t) := (fullClock_bounds hβ hs).1
  have hg := g_nonneg hβ hs
  have he := hg.trans (g_le_reciprocal hβ hs)
  refine ⟨hg,(g_le_reciprocal hβ hs).trans ((le_div_iff₀ hp).mpr ?_)⟩
  unfold fullVisitBubble at ht
  linarith only [ht,mul_le_mul_of_nonneg_right hv he]


end
end IsingLattice.PalmEstimate
