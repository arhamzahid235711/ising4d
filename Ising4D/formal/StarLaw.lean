import Ising4D.formal.GlobalDisconnection
import Ising4D.formal.LocalQ

/-!
# The starred free-current probability law and its survival event

The endpoint law is G(x-a) / χ. Conditional on a positive-weight endpoint
x the count law is normalised by G(x-a). Products with zero endpoint
weight vanish without conditioning. Summing all source masses first and
dividing by χ gives the same probability measure. Two independent draws
with roots 0 and e give the manuscript's Q.
-/

namespace IsingLattice.Cylinder

noncomputable section

open IsingCurrent MeasureTheory
open scoped ENNReal Classical

variable {β : ℝ}

theorem measure_as_probability (hβ : 0 ≤ β) (A : CurrentSwitch.Bits Site) :
    ENNReal.ofReal (freeCorr β A) • probability β A = measure β A := by
  by_cases h : ENNReal.ofReal (freeCorr β A) = 0
  · have hz : measure β A = 0 :=
      Measure.measure_univ_eq_zero.mp ((measure_total hβ A).trans h)
    rw [h,zero_smul,hz]
  rw [probability,smul_smul,ENNReal.mul_inv_cancel h ENNReal.ofReal_ne_top,one_smul]

def terminalSum (β : ℝ) (a : Site) : Measure (Counts Edge) :=
  Measure.sum fun x => measure β (pair a x)

def starCurrent (β : ℝ) (a : Site) : Measure (Counts Edge) :=
  (ENNReal.ofReal (chi β))⁻¹ • terminalSum β a

theorem terminalSum_total (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) :
    terminalSum β a Set.univ = ENNReal.ofReal (chi β) := by
  rw [terminalSum,Measure.sum_apply _ MeasurableSet.univ,← G_row_tsum β a,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => G_nonneg hβ _) (G_row_summable hs a)]
  exact tsum_congr fun x => by rw [measure_total hβ,freeCorr_pair hβ]

theorem terminalSum_finite (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) :
    IsFiniteMeasure (terminalSum β a) :=
  ⟨by rw [terminalSum_total hβ hs]; exact ENNReal.ofReal_lt_top⟩

theorem starCurrent_isProbability (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) :
    IsProbabilityMeasure (starCurrent β a) := by
  constructor
  rw [starCurrent,Measure.smul_apply,smul_eq_mul,terminalSum_total hβ hs]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (chi_pos hβ hs)).ne'
    ENNReal.ofReal_ne_top

/-- The weights in the explicit mixture sum to one. -/
theorem terminal_weights (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) :
    HasSum (fun x => G β (x-a) / chi β) 1 := by
  have h := (G_row_summable hs a).hasSum.div_const (chi β)
  rwa [G_row_tsum,div_self (chi_pos hβ hs).ne'] at h

theorem starCurrent_mixture (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) :
    starCurrent β a =
      Measure.sum fun x => ENNReal.ofReal (G β (x-a) / chi β) • probability β (pair a x) := by
  ext U hU
  rw [starCurrent,terminalSum,Measure.smul_apply,Measure.sum_apply _ hU,
    Measure.sum_apply _ hU,smul_eq_mul,← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [ENNReal.ofReal_div_of_pos (chi_pos hβ hs),← freeCorr_pair hβ a x,div_eq_mul_inv,
    mul_comm _ (ENNReal.ofReal (chi β))⁻¹,← smul_smul,measure_as_probability hβ,Measure.smul_apply]
  rfl

theorem star_pair_eq (hβ : 0 ≤ β) (hs : Summable (G β)) (a b : Site) :
    (starCurrent β a).prod (starCurrent β b) =
      (ENNReal.ofReal ((chi β)^2))⁻¹ • ((terminalSum β a).prod (terminalSum β b)) := by
  letI := starCurrent_isProbability hβ hs a
  letI := starCurrent_isProbability hβ hs b
  letI := terminalSum_finite hβ hs b
  apply Measure.prod_eq
  intro U V _ _
  rw [Measure.smul_apply,Measure.prod_prod,starCurrent,starCurrent,
    Measure.smul_apply,Measure.smul_apply,ENNReal.ofReal_pow (chi_pos hβ hs).le,ENNReal.inv_pow]
  simp only [smul_eq_mul,sq]
  ac_rfl

/-- A joint event expressed as an endpoint sum, using the full
susceptibility twice. -/
theorem star_pair_apply (hβ : 0 ≤ β) (hs : Summable (G β)) (a b : Site)
    (U : Set (Counts Edge × Counts Edge)) (hU : MeasurableSet U) :
    ((starCurrent β a).prod (starCurrent β b)) U =
      (∑' p : Site × Site, ((measure β (pair a p.1)).prod (measure β (pair b p.2))) U) /
        ENNReal.ofReal ((chi β)^2) := by
  rw [star_pair_eq hβ hs,terminalSum,terminalSum,Measure.prod_sum,Measure.smul_apply,
    smul_eq_mul,Measure.sum_apply _ hU,div_eq_mul_inv,mul_comm]

theorem star_avoidWindow (hβ : 0 ≤ β) (hs : Summable (G β)) (D : Finset Site) (e : Site) :
    ((starCurrent β 0).prod (starCurrent β e)) (avoidWindow D 0 e) =
      ENNReal.ofReal (localQ β e D) := by
  rw [star_pair_apply hβ hs _ _ _ (avoidWindow_measurable D 0 e),localQ,
    ENNReal.ofReal_div_of_pos (sq_pos_of_pos (chi_pos hβ hs)),
    ENNReal.ofReal_tsum_of_nonneg (fun _ => localJ_nonneg hβ _ _ _ _ _)
      (localJ_summable hβ hs D 0 e)]
  exact congrArg (· / _) (tsum_congr fun p => measure_avoidWindow hβ D 0 p.1 e p.2)

/-- The full disconnection event under the independent starred
probabilities equals q on each of the eight choices of oriented edge. -/
theorem star_avoid (hβ : 0 ≤ β) (hs : Summable (G β)) (e : Site) (he : l1 e = 1) :
    ((starCurrent β 0).prod (starCurrent β e)) (avoid 0 e) = ENNReal.ofReal (q β) := by
  have hm : Summable (fun p : Site × Site => J β 0 p.1 e p.2) :=
    Summable.of_nonneg_of_le (fun _ => J_nonneg hβ _ _ _ _)
      (fun _ => J_le hβ _ _ _ _) (AG.mass_majorant hs 0 e)
  rw [star_pair_apply hβ hs _ _ _ (avoid_measurable 0 e),q_eq_endpoint_sum hβ hs e he,
    ENNReal.ofReal_div_of_pos (sq_pos_of_pos (chi_pos hβ hs)),
    ENNReal.ofReal_tsum_of_nonneg (fun _ => J_nonneg hβ _ _ _ _) hm]
  exact congrArg (· / _) (tsum_congr fun p => measure_avoid hβ hs 0 p.1 e p.2)

end
end IsingLattice.Cylinder
