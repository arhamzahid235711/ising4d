import Ising4D.formal.PalmLower

/-!
# Root translation and uniform annular convergence

For bounded transform parameters the outer radius threshold is
independent of the inside radius, root and temperature.
-/

namespace IsingLattice.PalmEstimate

open Finset Filter Real
open scoped Classical Topology
noncomputable section

variable {β A C K a d ε : ℝ} {L r U n : ℕ}
open Thermal
variable {t : ℝ}


theorem fullCount_shift (z : Site) (P : PalmPair) :
    fullCount (shiftPair z P) = fullCount P := by
  change (((P.1.map (shift z) ∩ P.2.map (shift z)).card : ℕ) : ℝ) =
    (((P.1 ∩ P.2).card : ℕ) : ℝ)
  rw [← map_inter,card_map]

theorem rooted_counts (hβ : 0 ≤ β) (z : Site) (D : Finset Site) (f : ℝ → ℝ → ℝ) :
    (∑' P, commonLaw β z P * f (fullCount P) (commonCount (D.map (shift z)) P)) =
      mean β (fun P => f (fullCount P) (commonCount D P)) := by
  rw [← (shiftPair z).tsum_eq,mean]
  refine tsum_congr fun P => ?_
  have hh := commonLaw_shift hβ 0 z P
  rw [zero_add] at hh
  rw [hh,fullCount_shift,← commonCount_shift,Equiv.symm_apply_apply]

theorem rooted_reciprocal (hβ : 0 ≤ β) (z : Site) :
    (∑' P, commonLaw β z P * (1/fullCount P)) = reciprocal β :=
  rooted_counts hβ z ∅ (fun x _ => 1/x)

theorem rooted_reciprocal_limit (z : Site) :
    Tendsto (fun t => 2*fullVisitBubble (betaC-t) *
      (∑' P, commonLaw (betaC-t) z P * (1/fullCount P))) (𝓝[>] 0) (𝓝 1) := by
  refine reciprocal_limit.congr' ?_
  filter_upwards [CutoffRange.eventually] with t ht
  rw [rooted_reciprocal ht.subcritical.1]

theorem rooted_transform (hβ : 0 ≤ β) (z : Site) (s : ℝ) :
    (∑' P, commonLaw β z P * palmExp s (fullCount P)) = fullTransform β s :=
  rooted_counts hβ z ∅ (fun x _ => palmExp s x)

theorem annular_uniform {s₀ η : ℝ} (he : 0 < η) :
    ∃ R₀ : ℕ, ∀ᶠ t in 𝓝[>] 0, ∀ R : ℕ, R₀ ≤ R → R ≤ rho t →
      ∀ r : ℕ, r ≤ R → ∀ s : ℝ, 0 ≤ s → s ≤ s₀ → ∀ z : Site,
      |(∑' P, commonLaw (betaC-t) z P *
        palmExp (s/(2*visitBubble (betaC-t) R))
          (commonCount ((radialBand r R).map (shift z)) P)) -
        ((1+s*visitBubble (betaC-t) r/visitBubble (betaC-t) R)/(1+s))^2| < η := by
  obtain ⟨K,_,hK,_,hu⟩ := laplace_lattice (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  have hv : Tendsto (fun a : ℝ => K*a^(-(1:ℝ)+1/2)*(1+2*s₀)^4) atTop (𝓝 0) := by
    rw [show -(1:ℝ)+1/2 = -(1/2) by ring]
    simpa only [mul_zero,zero_mul] using
      ((tendsto_rpow_neg_atTop (show (0:ℝ)<1/2 by norm_num)).const_mul K).mul_const ((1+2*s₀)^4)
  obtain ⟨a,ha⟩ := eventually_atTop.mp (hv.eventually_lt_const he)
  obtain ⟨R₀,hR⟩ := visitClock_large a
  refine ⟨R₀,?_⟩
  filter_upwards [hu,hR,CutoffRange.eventually] with t h ht hc
  intro R hr hρ r hsmall s hs hs' z
  have hβ := hc.subcritical.1
  have heq := rooted_counts hβ z (radialBand r R)
    (fun _ q => palmExp (s/(2*visitBubble (betaC-t) R)) q)
  rw [heq]
  apply lt_of_le_of_lt ((h.1 R hρ s hs).2 r hsmall)
  apply lt_of_le_of_lt _ (ha _ (ht R hr))
  have hp : 0 < mass (betaC-t) R :=
    zero_lt_one.trans_le (clock_lower hβ hc.subcritical.2.2 _)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith : 1+2*s ≤ 1+2*s₀) 4) (by positivity)


end
end IsingLattice.PalmEstimate
