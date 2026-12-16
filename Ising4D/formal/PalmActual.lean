import Ising4D.formal.PalmDetections
import Ising4D.formal.DPLattice
import Ising4D.formal.GridPalm

/-!
# Discharging all spin, current and mesh inputs for the Palm proof

This file specialises the finite comparisons and lower bounds to
the ordinary free Ising lattice, eliminates the uniformity parameters
before choosing t and proves divergence of the actual visit clocks.
-/

namespace IsingLattice.PalmEstimate

open Finset Filter Real
open scoped Classical Topology
noncomputable section

variable {β A C K a d ε : ℝ} {L r U n : ℕ}
open Thermal
variable {t : ℝ}


theorem grid_cutoff : ∀ᶠ t in 𝓝[>] 0, Grid.Cutoff t (rho t) := by
  filter_upwards [CutoffRange.eventually,
    T_atTop.eventually (eventually_gt_atTop (3856*irCost*64^2))] with t h ht
  have hp : (1:ℝ) ≤ rho t := by exact_mod_cast (show 1 ≤ rho t by have := h.logs.1; omega)
  have hq := pow_le_pow_left₀ (by positivity : 0 ≤ 32*((rho t:ℝ)+1))
    (show 32*((rho t:ℝ)+1) ≤ 64*rho t by linarith) 2
  have hi := irCost_pos
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 3856*irCost)) h.1.le
  have h₂ := mul_le_mul_of_nonneg_left h.near (by positivity : 0 ≤ 3856*irCost*64^2)
  rw [← mul_div_assoc,mul_one] at h₂
  apply h₁.trans_lt
  apply lt_of_eq_of_lt _ (h₂.trans_lt ((div_lt_one h.pos).mpr ht))
  ring

theorem actual_inputs (hε : 0 < ε) :
    ∃ M : ℝ, ∀ᶠ t in 𝓝[>] 0,
      Inputs (betaC-t) irCost relativeCost M ε (rho t) := by
  have hk : 0 ≤ growthCost irCost relativeCost := by
    linarith only [(growthCost_bounds irCost relativeCost).1]
  obtain ⟨H₀,J₀,hD⟩ := detectors_uniform dp_lattice dpStart_pos dpConstant_pos
  obtain ⟨B₀,hA⟩ := Grid.exp_arm dp_lattice dpStart_pos dpConstant_pos hε hk
  let H := max 8 H₀
  let J := max J₀ B₀
  have hH : 8 ≤ H := le_max_left _ _
  obtain ⟨M,hM⟩ := local_to_inputs irCost J relativeCost_nonneg
    (show 0 ≤ H by linarith) (show 0 ≤ ((16:ℕ):ℝ) by norm_num) Grid.decayRate_pos hε
  refine ⟨M,?_⟩
  filter_upwards [CutoffRange.eventually,near_critical_interval,grid_cutoff] with t h hc hg
  obtain ⟨hβ,ht,hs⟩ := h.subcritical
  have hd := hD H J (le_max_right _ _) (le_max_left _ _) hβ hs ht (rho t)
  have he := hA h.1 (by linarith only [hc.1]) hg (show 1 ≤ H by linarith)
    (show B₀ ≤ J from le_max_right _ _) hβ hs
  exact hM ⟨hβ,hs,Sliding.infrared_at hβ ht,Sliding.slide hβ ht,
    h.terminal.trans (mul_le_mul_of_nonneg_right hH (chi_pos hβ hs).le),hd,he⟩

theorem outerSpin_atTop : Tendsto outerSpin (𝓝[>] 0) atTop :=
  (clock_divergence dp_lattice dpStart_pos dpConstant_pos).1

theorem outerMass_atTop : Tendsto outerMass (𝓝[>] 0) atTop :=
  (clock_divergence dp_lattice dpStart_pos dpConstant_pos).2

theorem bubble_atTop : Tendsto B (𝓝[>] 0) atTop := by
  apply tendsto_atTop_mono' _ _ outerSpin_atTop
  exact CutoffRange.eventually.mono fun _ h => h.clock_bounds.2.1

theorem fullClock_atTop : Tendsto (fun t => fullClock (betaC-t)) (𝓝[>] 0) atTop := by
  apply tendsto_atTop_mono' _ _ outerMass_atTop
  exact CutoffRange.eventually.mono fun _ h =>
    clock_upper h.subcritical.1 h.subcritical.2.2 _

theorem visitClock_large (a : ℝ) :
    ∃ R₀ : ℕ, ∀ᶠ t in 𝓝[>] 0, ∀ R : ℕ, R₀ ≤ R → a ≤ mass (betaC-t) R := by
  obtain ⟨v,hv,ha⟩ := (CutoffRange.eventually.and (outerSpin_atTop.eventually_ge_atTop a)).exists
  refine ⟨rho v,?_⟩
  filter_upwards [CutoffRange.eventually,
    (eventually_lt_nhds hv.1).filter_mono nhdsWithin_le_nhds] with t h ht
  intro R hR
  apply le_trans _ (mass_mono (betaC-t) hR)
  apply le_trans _ (bubble_le_clock h.subcritical.1 h.subcritical.2.2 _)
  apply ha.trans
  exact sum_le_sum fun x _ => pow_le_pow_left₀ (G_nonneg hv.subcritical.1 x)
    (G_mono hv.subcritical.1 (by linarith only [ht]) x) 2


end
end IsingLattice.PalmEstimate
