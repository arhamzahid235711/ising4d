import Ising4D.formal.BubbleProfile
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The four-dimensional radial integral in the bubble coefficient

The substitution is made directly at the actual susceptibility. The
radial primitive tends to D⁻² independently of χ. The area factor is
four times the volume π²/2 of the Euclidean unit ball.
-/

namespace IsingLattice.Spectral
noncomputable section
open Filter MeasureTheory
open scoped Topology Real

abbrev Euclidean4 := EuclideanSpace ℝ (Fin 4)

def radialPrimitive (a D r : ℝ) := (a*r^2 / (2 + D * a * r^2))^2

def radialDensity (a D r : ℝ) := a^2 * profile D (r^2*a)^3

def modelTotal (D : ℝ) := 2*π^2 / D^2

def bubbleCoeff (D : ℝ) := 1 / (4*π^2*D^2)

variable {a D β : ℝ}

theorem modelTotal_pos (hD : 0 < D) : 0 < modelTotal D := by
  have h := Real.pi_pos
  unfold modelTotal
  positivity

theorem bubbleCoeff_pos (hD : 0 < D) : 0 < bubbleCoeff D := by
  have h := Real.pi_pos
  unfold bubbleCoeff
  positivity

theorem bubbleCoeff_identity (hD : 0 < D) :
    (2 / cellVolume) * modelTotal D = bubbleCoeff D := by
  have h := Real.pi_pos
  unfold cellVolume modelTotal bubbleCoeff
  field_simp
  ring

theorem radial_derivative (ha : 0 < a) (hD : 0 < D) (r : ℝ) :
    HasDerivAt (radialPrimitive a D) (r^3 * radialDensity a D r) r := by
  have hp : 0 < 2 + D*a*r^2 := by positivity
  have hd := (hasDerivAt_id' r).pow 2
  have hg := (hd.const_mul (D*a)).const_add 2
  convert ((hd.const_mul a).div hg hp.ne').pow 2 using 1
  unfold radialDensity profile
  rw [show 1+D*(r^2*a)/2 = (2+D*a*r^2)/2 by ring]
  field_simp
  ring

theorem radial_limit (ha : 0 < a) (hD : 0 < D) :
    Tendsto (radialPrimitive a D) atTop (𝓝 (1 / D^2)) := by
  have h0 := (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).const_div_atTop (2/a : ℝ)
  have h : Tendsto (fun r : ℝ => (2/a)/r^2 + D) atTop (𝓝 D) := by
    simpa using h0.add_const D
  have hi := (h.inv₀ hD.ne').pow 2
  rw [inv_pow,←one_div] at hi
  apply hi.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  unfold radialPrimitive
  have he : (2/a)/r^2 + D = (2+D*a*r^2)/(a*r^2) := by field_simp; ring
  rw [he,inv_div]

theorem radial_integral (ha : 0 < a) (hD : 0 < D) :
    ∫ r in Set.Ioi (0:ℝ), r^3 * radialDensity a D r = 1 / D^2 := by
  have hp (r) (hr : r ∈ Set.Ioi (0:ℝ)) : 0 ≤ r^3 * radialDensity a D r := by
    have hh := hr.out
    unfold radialDensity profile
    positivity
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ => radial_derivative ha hD r) hp
    (radial_limit ha hD)]
  simp [radialPrimitive]

theorem four_volume : volume.real (Metric.ball (0 : Euclidean4) 1) = π^2/2 := by
  have hd : Module.finrank ℝ Euclidean4 = 2 * 2 := by simp [Euclidean4]
  rw [measureReal_def,InnerProductSpace.volume_ball_of_dim_even hd]
  norm_num [Nat.factorial,ENNReal.toReal_ofReal (by positivity : 0 ≤ π^2/2)]

theorem four_square (x : Euclidean4) :
    square (EuclideanSpace.measurableEquiv (Fin 4) x) = ‖x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs,sq_abs]
  rfl

theorem model_integral (hc : 0 < chi β) (hD : 0 < D) :
    ∫ k, model β D k = modelTotal D := by
  let f := radialDensity (chi β) D
  have he (x : Euclidean4) : model β D (EuclideanSpace.measurableEquiv (Fin 4) x) = f ‖x‖ := by
    rw [model,scaled,four_square]
    rfl
  rw [← (EuclideanSpace.volume_preserving_measurableEquiv (Fin 4)).integral_comp' (model β D)]
  simp_rw [he]
  rw [integral_fun_norm_addHaar (volume : Measure Euclidean4) f,
    show Module.finrank ℝ Euclidean4 = 4 by simp [Euclidean4],four_volume]
  simp only [show (4:ℕ)-1 = 3 by norm_num,smul_eq_mul,nsmul_eq_mul,f]
  rw [radial_integral hc hD,modelTotal]
  push_cast
  ring

theorem model_integrable (hc : 0 < chi β) (hD : 0 < D) : Integrable (model β D) := by
  by_contra hn
  exact (modelTotal_pos hD).ne' ((model_integral hc hD).symm.trans (integral_undef hn))

end
end IsingLattice.Spectral
