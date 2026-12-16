import Ising4D.formal.HeatDefs
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Oscillatory Gaussian at a lattice displacement

The frequency space uses four real coordinates. The imaginary drift
is chosen for the cosine convention in SpinCosine. Total division
also covers R = 0, when all phases vanish.
-/

namespace IsingLattice.Spectral
noncomputable section
open Finset

def planeTilt (x : Site) (R : ℝ) (i : Fin 4) : ℂ :=
  Complex.I * (((x i:ℝ)/R:ℝ) : ℂ)

def tiltedWave (a R : ℝ) (x : Site) (p : Frequency) : ℂ :=
  Complex.exp (-(a:ℂ) * ∑ i, (p i:ℂ)^2 + ∑ i, planeTilt x R i * p i)

theorem tiltedWave_re (a R : ℝ) (x : Site) (p : Frequency) :
    (tiltedWave a R x p).re = Real.exp (-a*square p) * wave (atScale p R) x := by
  have h : -(a:ℂ) * ∑ i, (p i:ℂ)^2 + ∑ i, planeTilt x R i * p i =
      ((-a*square p:ℝ):ℂ) + Complex.I * (phase (atScale p R) x:ℂ) := by
    simp only [square,phase,atScale,Complex.ofReal_mul,Complex.ofReal_neg,
      Complex.ofReal_sum,Complex.ofReal_pow,Finset.mul_sum,add_right_inj]
    exact sum_congr rfl fun i _ => by
      simp only [planeTilt,div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv]
      ring
  rw [tiltedWave,h,Complex.exp_re]
  simp [wave]

theorem planeTilt_sum (x : Site) (R : ℝ) :
    ∑ i, planeTilt x R i ^ 2 = ((-(siteSquare x/R^2):ℝ):ℂ) := by
  simp only [planeTilt,mul_pow,Complex.I_sq,neg_one_mul,← Complex.ofReal_pow,
    siteSquare,div_eq_mul_inv,mul_pow,inv_pow,sum_mul,Complex.ofReal_neg,Complex.ofReal_sum,div_pow,sum_neg_distrib]

theorem heat_amplitude (a R : ℝ) (x : Site) :
    (Real.pi / (a:ℂ)) ^ (Fintype.card (Fin 4) / 2 : ℂ) *
      Complex.exp ((∑ i, planeTilt x R i ^ 2) / (4 * (a:ℂ))) =
      (((Real.pi/a)^2 * Real.exp (-(siteSquare x/R^2)/(4*a)):ℝ):ℂ) := by
  rw [show (Fintype.card (Fin 4) / 2 : ℂ) = ((2:ℕ):ℂ) by norm_num,Complex.cpow_natCast,
    planeTilt_sum,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_exp,
    Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]

theorem heat_normalise {a : ℝ} (ha : 0<a) (q : ℝ) :
    (Real.pi/a)^2 * Real.exp (-q/(4*a)) / (2*Real.pi)^4 = heat a q := by
  unfold heat
  field_simp [Real.pi_ne_zero,ha.ne']
  ring

open MeasureTheory GaussianFourier

theorem tiltedWave_integrable {a : ℝ} (ha : 0<a) (R : ℝ) (x : Site) :
    Integrable (tiltedWave a R x) :=
  integrable_cexp_neg_mul_sum_add (b := (a:ℂ)) ha (planeTilt x R)

theorem heat_wave_integrable {a : ℝ} (ha : 0<a) (R : ℝ) (x : Site) :
    Integrable (fun p : Frequency => Real.exp (-a*square p) * wave (atScale p R) x) := by
  have h : Integrable (fun p => (tiltedWave a R x p).re) := (tiltedWave_integrable ha R x).re
  simpa only [tiltedWave_re] using h

theorem heat_integrable {a : ℝ} (ha : 0<a) :
    Integrable (fun p : Frequency => Real.exp (-a*square p)) := by
  simpa [wave,phase] using heat_wave_integrable ha 1 0

theorem heat_wave {a R : ℝ} (ha : 0<a) (x : Site) :
    (∫ p : Frequency, Real.exp (-a*square p) * wave (atScale p R) x) / (2*Real.pi)^4 =
      heat a (siteSquare x/R^2) := by
  have h : (∫ p, (tiltedWave a R x p).re) = (∫ p, tiltedWave a R x p).re :=
    integral_re (tiltedWave_integrable ha R x)
  simp only [tiltedWave_re] at h
  rw [h]
  unfold tiltedWave
  rw [integral_cexp_neg_mul_sum_add (b := (a:ℂ)) ha,
    heat_amplitude,Complex.ofReal_re,heat_normalise ha]

end
end IsingLattice.Spectral
