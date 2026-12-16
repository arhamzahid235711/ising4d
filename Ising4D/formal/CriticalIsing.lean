import Ising4D.formal.Peierls
import Ising4D.formal.BubbleTransfer
import Ising4D.formal.LocalQ
import Ising4D.formal.LatticeAG

/-!
# Critical and subcritical results for the four-dimensional spin law

Here the finite-temperature witness discharges the nonempty-phase
hypothesis. The final implication remains conditional on two asymptotic
estimates, in exactly the fixed-direction normalisation of the paper.
-/

namespace IsingLattice
noncomputable section
open Filter Thermal
open scoped Topology ENNReal

theorem critical_point_bounds : 0 < betaC ∧ betaC ≤ 164 :=
  ⟨betaC_pos ordered_nonempty,betaC_upper⟩

theorem free_summability {β : ℝ} (hβ : 0 ≤ β) :
    Summable (G β) ↔ β < betaC := summable_iff_lt_betaC ordered_nonempty hβ

theorem susceptibility_finite {β : ℝ} (hβ : 0 ≤ β) :
    susceptibility β ≠ ⊤ ↔ β < betaC := by
  rw [← free_summability hβ]
  constructor
  · intro hf
    have hs := ENNReal.summable_toReal (f := fun x => ENNReal.ofReal (G β x)) hf
    simpa only [ENNReal.toReal_ofReal (G_nonneg hβ _)] using hs
  · intro hs
    rw [susceptibility_eq hβ hs]
    exact ENNReal.ofReal_ne_top

theorem susceptibility_critical : susceptibility betaC = ⊤ := by
  by_contra h
  exact lt_irrefl _ ((susceptibility_finite critical_point_bounds.1.le).mp h)

theorem subcritical_exponential {β : ℝ} (hβ : 0 ≤ β) (hlt : β < betaC) :
    ∃ p, 0 < p ∧ Summable (fun x => expWeight p x * G β x) :=
  G_exponential hβ ((free_summability hβ).mpr hlt)

theorem critical_limits :
    Tendsto chi (𝓝[<] betaC) atTop ∧ Tendsto thermalInverse (𝓝[>] 0) (𝓝 0) :=
  ⟨critical_chi_limit ordered_nonempty,critical_thermal_limit ordered_nonempty⟩

theorem thermal_derivative_fixed {t : ℝ} (ht : 0 < t) (htc : t < betaC)
    {e : Site} (he : l1 e = 1) :
    HasDerivAt (fun s => (chi (betaC-s))⁻¹) (8 * qInfinity (betaC-t) e) t := by
  have hβ := sub_nonneg.mpr htc.le
  rw [qInfinity_eq hβ (summable_of_lt_betaC hβ (sub_lt_self _ ht)) e he]
  exact critical_derivative ht htc

theorem ag_subcritical {β : ℝ} (hβ : 0 ≤ β) (hlt : β < betaC)
    {e : Site} (he : l1 e = 1) :
    1 ≤ infiniteBubble β / chi β + 8 * Real.tanh β * infiniteBubble β * qInfinity β e := by
  have hs := summable_of_lt_betaC hβ hlt
  rw [qInfinity_eq hβ hs e he]
  exact (ag_bound hβ hs).1

/-- The two remaining inputs are limits for the actual spin bubble
and the disconnection mass. Neither rate is assumed in this implication. -/
theorem main_reduction {e : Site} (he : l1 e = 1) {b Q : ℝ} (hb : 0 < b) (hQ : 0 < Q)
    (hB : Tendsto (fun t : ℝ => infiniteBubble (betaC-t) / Real.log (1/t))
      (𝓝[>] 0) (𝓝 b))
    (hq : Tendsto (fun t : ℝ => qInfinity (betaC-t) e *
        infiniteBubble (betaC-t)^((1 : ℝ)/3)) (𝓝[>] 0) (𝓝 Q)) :
    MainLaw ∧ Tendsto (fun t : ℝ =>
      t * Real.log (1/t)^(-(1 : ℝ)/3) * chi (betaC-t)) (𝓝[>] 0)
        (𝓝 (b ^ ((1 : ℝ)/3) / (8*Q))) := by
  have hi : Tendsto bubbleQ (𝓝[>] 0) (𝓝 Q) := by
    refine hq.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds critical_point_bounds.1).filter_mono nhdsWithin_le_nhds]
      with t ht htc
    have hβ := sub_nonneg.mpr htc.le
    rw [qInfinity_eq hβ (summable_of_lt_betaC hβ (sub_lt_self _ ht)) e he]
    rfl
  exact ⟨mainLaw_of_bubble ordered_nonempty hb hQ hB hi,
    susceptibility_of_bubble ordered_nonempty hb hQ hB hi⟩

end
end IsingLattice
