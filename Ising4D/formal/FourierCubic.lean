import Ising4D.formal.FourierProjection

/-!
# The exact Fourier representation of the product-law bubble slope

The factor cos(k·e) is retained until the average over all eight
directions. Both endpoint rows have unmodified full-lattice terminal
normalisation. No free-field or continuum approximation is used here.
-/

namespace IsingLattice.Spectral
noncomputable section
open Finset Filter MeasureTheory Endpoint
open scoped Topology

variable {ν : Measure Frequency} [IsFiniteMeasure ν] {β : ℝ}

theorem bond_cubic (hν : FourierCell ν) (hβ : 0 ≤ β) (hs : Summable (G β)) (e : Site) :
    ∫ k, wave k e * spinTransform k β ^ 3 ∂ν =
      cellVolume * testMass (majorant (G β)) (G β) e := by
  let w := fun p : Site × Site => G β p.1 * G β (p.2-e)
  let v := fun p : Site × Site => p.1-p.2
  have hn (p : Site × Site) : 0 ≤ w p := mul_nonneg (G_nonneg hβ _) (G_nonneg hβ _)
  have hw : Summable w := majorant_product (G_nonneg hβ) hs e
  have he (k : Frequency) : wave k e * spinTransform k β ^ 3 =
      spinTransform k β * ∑' p, wave k (v p) * w p := by
    have h : ∑' p, wave k (v p) * w p = wave k e * spinTransform k β ^ 2 := by
      simpa [testMass,tested,majorant,v,w] using shifted_testMass hβ hs k e 0
    rw [h]
    ring
  have hi := integrate_waves (ν := ν) hn hw v (spin_row hβ hs).continuous (spin_row hβ hs).transform
  change ∫ k, spinTransform k β * (∑' p, wave k (v p) * w p) ∂ν =
    ∑' p, (∫ k, spinTransform k β * wave k (v p) ∂ν) * w p at hi
  simp_rw [he]
  rw [hi,testMass,←tsum_mul_left]
  exact tsum_congr fun p => by
    rw [spin_coefficient hν hβ hs]
    simp [tested,majorant,v,w,mul_assoc]

theorem bond_cubic_integrable (hβ : 0 ≤ β) (hs : Summable (G β)) (e : Site) :
    Integrable (fun k => wave k e * spinTransform k β ^ 3) ν := by
  have h := spin_row hβ hs
  refine integrable_of_bound (A := chi β ^ 3) ((wave_continuous e).mul (h.continuous.pow 3)) ?_
  intro k
  rw [abs_mul,abs_pow]
  exact (mul_le_of_le_one_left (by positivity) (wave_bound k _)).trans
    (pow_le_pow_left₀ (abs_nonneg _) (transform_bound hβ hs k) 3)

theorem directed_cubic (hν : FourierCell ν) (hβ : 0 ≤ β) (hs : Summable (G β)) :
    8 * (∫ k, orientation k * spinTransform k β ^ 3 ∂ν) =
      cellVolume * directions (testMass (majorant (G β)) (G β)) := by
  let g := fun i k => wave k (step i) * spinTransform k β ^ 3 +
    wave k (-step i) * spinTransform k β ^ 3
  have hi (i : Fin 4) : Integrable (g i) ν :=
    (bond_cubic_integrable hβ hs _).add (bond_cubic_integrable hβ hs _)
  have he (k) : 8 * (orientation k * spinTransform k β ^ 3) = ∑ i, g i k := by
    rw [←mul_assoc,←directions_wave]
    rfl
  rw [←integral_const_mul]
  simp_rw [he]
  rw [integral_finset_sum _ (fun i _ => hi i),directions,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold g
  rw [integral_add (bond_cubic_integrable hβ hs _) (bond_cubic_integrable hβ hs _),
    bond_cubic hν hβ hs,bond_cubic hν hβ hs,mul_add]

def density (β : ℝ) (k : Frequency) := chi β ^ 2 * orientation k * ratio k β ^ 3

theorem density_eq (hβ : 0 ≤ β) (hs : Summable (G β)) (k : Frequency) :
    density β k = (chi β)⁻¹ * (orientation k * spinTransform k β ^ 3) := by
  have hc := chi_pos hβ hs
  unfold density ratio
  field_simp
  ring

theorem density_integrable (hβ : 0 ≤ β) (hs : Summable (G β)) : Integrable (density β) ν := by
  have hc := chi_pos hβ hs
  have hd : Continuous (density β) := by
    exact (continuous_const.mul orientation_continuous).mul
      (((spin_row hβ hs).continuous.div_const (chi β)).pow 3)
  refine integrable_of_bound (A := chi β^2) hd ?_
  intro k
  rw [density,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),abs_pow]
  exact (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (abs_nonneg _) (ratio_bound hβ hs k))).trans
      (mul_le_of_le_one_right (sq_nonneg _) (orientation_bound k))

theorem product_fourier (hν : FourierCell ν) (hβ : 0 ≤ β) (hs : Summable (G β)) :
    productSlope β = (2 / cellVolume) * ∫ k, density β k ∂ν := by
  have hc := chi_pos hβ hs
  have hp := cellVolume_pos
  have h := directed_cubic hν hβ hs
  change 2 * avg β (majorant (G β)) (fun x => chi β * G β x) = _
  rw [avg_scale,avg]
  simp_rw [density_eq hβ hs]
  rw [integral_const_mul]
  field_simp
  linear_combination -2 * chi β ^ 2 * h

end
end IsingLattice.Spectral
