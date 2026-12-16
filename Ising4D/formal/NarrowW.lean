import Ising4D.formal.NarrowWStep
import Ising4D.formal.PalmThermal

/-!
# The integrated narrow-window price on the actual Ising lattice

The upper bound g ≤ 4/B controls the first iteration. Three fixed
steps suffice since the square of the relative error is eventually
at most 1/B. Neither a logarithmic bubble slope nor the susceptibility
logarithmic correction enters this argument.
-/

namespace IsingLattice.Narrow
noncomputable section

open Filter Real Thermal PalmEstimate Charges
open scoped Topology

variable {a b : ℝ}

/-- For any two fixed positive offsets with the test radius smaller
than the hole cutoff, w has an inverse-bubble upper bound and differs
from the full interaction g by O(T^(-99/100)/B). -/
theorem narrow_w_at (ha : 0 < a) (hab : a < b) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝[>] 0,
      w (betaC-t) (radius b t) (radius a t) ≤ K / infiniteBubble (betaC-t) ∧
      |w (betaC-t) (radius b t) (radius a t) - g (betaC-t)| ≤
        K * relative t / infiniteBubble (betaC-t) := by
  obtain ⟨K₀,hK₀,h₀⟩ := charge_step ha hab
  obtain ⟨K₁,_,h₁⟩ := charge_step (show 0 < b+50 by linarith) (show b+50 < b+60 by linarith)
  obtain ⟨K₂,_,h₂⟩ := charge_step (show 0 < b+60+50 by linarith)
    (show b+60+50 < b+60+60 by linarith)
  let C := max K₀ (max K₁ K₂)
  have hC : 1 ≤ C := hK₀.trans (le_max_left _ _)
  have hp := zero_lt_one.trans_le hC
  have hβ := critical_point_bounds.1
  have htend : Tendsto (fun t => C*relative t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using relative_zero.const_mul C
  refine ⟨(11+16*betaC)*C,by positivity,?_⟩
  filter_upwards [h₀,h₁,h₂,CutoffRange.eventually,relative_square C,
    htend.eventually_lt_const zero_lt_one,g_bubble_upper,g_le_local ha hab]
    with t h0 h1 h2 ht hsq hu hg hw
  obtain ⟨hγ,hub,hs⟩ := ht.subcritical
  have hB : 0 ≤ infiniteBubble (betaC-t) :=
    zero_le_one.trans (ht.clock_bounds.1.trans ht.clock_bounds.2.1)
  have hr : 0 ≤ relative t := by have := ht.pos; unfold relative width; positivity
  have hle {x : ℝ} (hx : x ≤ C) := mul_le_mul_of_nonneg_right hx hr
  have hz := charge_step_mono hγ hs h0 (hle (le_max_left _ _))
  have hz' := charge_step_mono hγ hs h1 (hle ((le_max_left _ _).trans (le_max_right _ _)))
  have hz'' := charge_step_mono hγ hs h2 (hle ((le_max_right _ _).trans (le_max_right _ _)))
  have hw' := hw.trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right (le_mul_of_one_le_left hr hC) hB))
  have h := WStep.chain hγ hs hz hz' hz'' (mul_nonneg hp.le hr) hu.le hsq hg.2 hw'
  have hcost : 11+16*(betaC-t) ≤ 11+16*betaC := by linarith only [hub]
  refine ⟨h.1.trans (div_le_div_of_nonneg_right ?_ hB),
    h.2.trans (div_le_div_of_nonneg_right ?_ hB)⟩
  · exact (show 10+16*(betaC-t) ≤ 11+16*betaC by linarith only [hcost]).trans
      (le_mul_of_one_le_right (by positivity) hC)
  · rw [mul_assoc (11+16*betaC)]
    exact mul_le_mul_of_nonneg_right hcost (mul_nonneg hp.le hr)

theorem narrow_w (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝[>] 0,
      w (betaC-t) (radius (a+10) t) (radius a t) ≤ K / infiniteBubble (betaC-t) ∧
      |w (betaC-t) (radius (a+10) t) (radius a t) - g (betaC-t)| ≤
        K * relative t / infiniteBubble (betaC-t) :=
  narrow_w_at ha (by linarith)

end
end IsingLattice.Narrow
