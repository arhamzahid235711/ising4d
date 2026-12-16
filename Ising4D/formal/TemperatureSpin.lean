import Ising4D.formal.RoughUpper
import Ising4D.formal.EndpointReduction

/-!
# Uniform temperature comparison for free two-point functions

The subcritical size of the bubble bounds each individual bond response
after summation over bond locations. Integrating its logarithmic bound
from the actual free critical point gives the additive comparison
in (temperatureG). This argument does not use the proposed spin limit.
-/

namespace IsingLattice
noncomputable section
open Filter Finset Endpoint Real
open scoped Topology
variable {β A : ℝ}

theorem translated_square_sum (hβ : 0 ≤ β) (hs : Summable (G β))
    (x : Site) (S : Finset Site) :
    ∑ a ∈ S, G β (x-a)^2 ≤ infiniteBubble β := by
  let e : Site ↪ Site := ⟨fun a => x-a, fun _ _ h => sub_right_inj.mp h⟩
  have h := (G_sq_summable hβ hs).sum_le_tsum (S.map e) (fun _ _ => sq_nonneg _)
  rw [sum_map] at h
  exact h

theorem shifted_product_sum (hβ : 0 ≤ β) (hs : Summable (G β))
    (x y d : Site) (S : Finset Site) :
    ∑ a ∈ S, G β (x-a) * G β (y-(a+d)) ≤ infiniteBubble β := by
  have h₁ := translated_square_sum hβ hs x S
  have h₂ := translated_square_sum hβ hs (y-d) S
  have h : ∑ a ∈ S, 2 * (G β (x-a) * G β (y-(a+d))) ≤
      ∑ a ∈ S, (G β (x-a)^2 + G β (y-d-a)^2) := by
    apply sum_le_sum
    intro a _
    rw [show y-(a+d) = y-d-a by abel]
    linarith only [sq_nonneg (G β (x-a) - G β (y-d-a))]
  rw [← mul_sum, sum_add_distrib] at h
  linarith only [h₁,h₂,h]

theorem site_response_le_bubble (hβ : 0 ≤ β) (hs : Summable (G β)) (v : Site) :
    siteResponse (J β) v ≤ 8 * infiniteBubble β := by
  apply le_trans (site_le_majorant (J_nonneg hβ) (J_majorant hβ le_rfl)
    (G_nonneg hβ) hs v)
  have h := (tested_bonds_summable (majorant (G β)) (fun _ => 1)
    (majorant_translate _) (majorant_exchange _) (majorant_one (G_nonneg hβ) hs)).prod_factor v
  simp only [one_mul] at h
  apply le_of_tendsto h.hasSum
  apply Eventually.of_forall
  intro S
  rw [sum_comm]
  calc
    _ ≤ ∑ _i : Fin 4, (infiniteBubble β + infiniteBubble β) := by
      apply sum_le_sum
      intro i _
      rw [sum_add_distrib]
      exact add_le_add (shifted_product_sum hβ hs 0 v (step i) S)
        (shifted_product_sum hβ hs v 0 (step i) S)
    _ = _ := by simp; ring

namespace Thermal

def integratedLog (t : ℝ) := t * (1 + T t)

theorem integratedLog_zero : Tendsto integratedLog (𝓝[>] 0) (𝓝 0) := by
  have hi : Tendsto (fun t => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  unfold integratedLog
  simpa only [mul_add, mul_one, add_zero] using hi.add gap_mul_T

theorem integratedLog_slope {t : ℝ} (ht : 0 < t) :
    HasDerivAt integratedLog (T t) t := by
  apply ((hasDerivAt_id' t).mul ((T_hasDerivAt ht).const_add 1)).congr_deriv
  rw [mul_neg, mul_inv_cancel₀ ht.ne']
  ring

theorem temperature_spin (hIR : InfraredMajorant betaC A) :
    ∀ᶠ t in 𝓝[>] 0, ∀ x : Site, 0 ≤ G betaC x - G (betaC-t) x ∧
      G betaC x - G (betaC-t) x ≤ 24 * bubbleBudget A * (t * (1 + T t)) := by
  filter_upwards [eventual_logSize_lower ordered_nonempty,
    eventually_prefix (coarse_upper hIR)] with t ho he x
  obtain ⟨ht,hc,_⟩ := ho
  refine ⟨sub_nonneg.mpr (G_mono (sub_nonneg.mpr hc.le) (sub_le_self _ ht.le) _), ?_⟩
  have hlim : Tendsto (fun s => 24 * bubbleBudget A * integratedLog s -
       (G betaC x - G (betaC-s) x)) (𝓝[>] 0) (𝓝 0) := by
    have hG := (G_tendsto_left critical_point_bounds.1 x).comp (gap_tendsto_left betaC)
    simpa only [Function.comp_def, sub_self, mul_zero, sub_zero] using
      (integratedLog_zero.const_mul (24 * bubbleBudget A)).sub (hG.const_sub (G betaC x))
  apply sub_nonneg.mp
  refine nonneg_of_slope
    (f := fun s => 24 * bubbleBudget A * integratedLog s - (G betaC x - G (betaC-s) x))
    (d := fun s => 24 * bubbleBudget A * T s - siteResponse (J (betaC-s)) x) ht hlim ?_ ?_
  · intro s hs
    have hβ := sub_pos.mpr (hs.2.trans_lt hc)
    have hG := G_hasDerivAt_of_summable hβ
      (summable_of_lt_betaC hβ.le (sub_lt_self _ hs.1)) x
    have hg := (hG.comp s ((hasDerivAt_id' s).const_sub betaC)).const_sub (G betaC x)
    exact ((integratedLog_slope hs.1).const_mul _).sub (by simpa using hg)
  · intro s hs
    have hβ := sub_nonneg.mpr (hs.2.trans hc.le)
    have h := site_response_le_bubble hβ
      (summable_of_lt_betaC hβ (sub_lt_self _ hs.1)) x
    change _ ≤ 8 * B s at h
    dsimp only
    linarith only [h,(he s hs).2.1]

end Thermal
end
end IsingLattice
