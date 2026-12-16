import Ising4D.formal.FourierMean

/-!
# Orthogonal projection and cubic moments on the Fourier cell

All transforms here are real cosine transforms. Reflection symmetrises
a general lattice row in the inversion formula. The square integral
needs only nonnegativity, an upper bound on each row entry and a bound
on the total mass.
-/

namespace IsingLattice.Spectral
noncomputable section
open Filter MeasureTheory Endpoint
open scoped Topology

variable {ν : Measure Frequency} [IsFiniteMeasure ν] {β A M : ℝ} {f : Site → ℝ}

theorem integrate_waves {ι : Type} {g : ι → ℝ} (hg : ∀ i, 0 ≤ g i) (hs : Summable g)
    (v : ι → Site) {h : Frequency → ℝ} (hc : Continuous h) (hb : ∀ k, |h k| ≤ A) :
    ∫ k, h k * (∑' i, wave k (v i) * g i) ∂ν =
      ∑' i, (∫ k, h k * wave k (v i) ∂ν) * g i := by
  let F := fun i k => h k * wave k (v i) * g i
  have h1 (i) : Continuous (F i) := (hc.mul (wave_continuous _)).mul continuous_const
  have h2 (i k) : ‖F i k‖ ≤ A * g i := by
    rw [Real.norm_eq_abs]
    unfold F
    rw [abs_mul,abs_mul,abs_of_nonneg (hg i)]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (abs_nonneg _) (wave_bound k _)).trans (hb k)) (hg i)
  calc
    _ = ∫ k, ∑' i, F i k ∂ν := by
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      dsimp only
      rw [←tsum_mul_left]
      exact tsum_congr fun i => (mul_assoc _ _ _).symm
    _ = _ := by
      rw [integral_uniform_series h1 (hs.mul_left A) h2]
      exact tsum_congr fun _ => integral_mul_const _ _

theorem FourierCell.pair (hν : FourierCell ν) (x y : Site) :
    ∫ k, wave k x * wave k y ∂ν = (1/2) *
      ((if y = x then cellVolume else 0) + (if y = -x then cellVolume else 0)) := by
  have he (k : Frequency) : wave k x * wave k y = (1/2) * (wave k (y-x) + wave k (x+y)) := by
    simp only [wave,phase_sub,phase_add,Real.cos_sub,Real.cos_add]
    ring
  have hv : x+y=0 ↔ y = -x := by rw [add_comm,eq_neg_iff_add_eq_zero]
  simp_rw [he]
  rw [integral_const_mul,integral_add (wave_integrable _) (wave_integrable _),
    hν.orthogonal,hν.orthogonal]
  simp only [sub_eq_zero,hv]

theorem RowBound.coefficient (h : RowBound f A M) (hν : FourierCell ν) (x : Site) :
    ∫ k, spectrum f k * wave k x ∂ν = cellVolume / 2 * (f x + f (-x)) := by
  rw [show (fun k => spectrum f k * wave k x) =
    fun k => wave k x * (∑' y, wave k y * f y) by funext k; exact mul_comm _ _]
  rw [integrate_waves h.nonneg h.summable (fun y => y) (wave_continuous x) (fun k => wave_bound k x)]
  have hu (y : Site) : (∫ k, wave k x * wave k y ∂ν) * f y =
      (cellVolume/2) * ((if y=x then f x else 0)+(if y= -x then f (-x) else 0)) := by
    rw [hν.pair]
    split_ifs with hx hy
    · rw [←hy,←hx]
      ring
    · rw [hx]
      ring
    · rename_i he
      rw [he]
      ring
    · ring
  simp_rw [hu]
  rw [tsum_mul_left,((hasSum_ite_eq x (f x)).add (hasSum_ite_eq (-x) (f (-x)))).tsum_eq]

theorem spin_coefficient (hν : FourierCell ν) (hβ : 0 ≤ β) (hs : Summable (G β)) (x : Site) :
    ∫ k, spinTransform k β * wave k x ∂ν = cellVolume * G β x := by
  change ∫ k, spectrum (G β) k * wave k x ∂ν = _
  rw [(spin_row hβ hs).coefficient hν,G_neg hβ]
  ring

theorem RowBound.energy (h : RowBound f A M) (hν : FourierCell ν) :
    ∫ k, spectrum f k ^ 2 ∂ν ≤ cellVolume * M * A := by
  simp only [pow_two]
  have hi := integrate_waves (ν := ν) h.nonneg h.summable (fun y => y) h.continuous h.transform
  change ∫ k, spectrum f k * spectrum f k ∂ν = _ at hi
  rw [hi]
  simp_rw [h.coefficient hν]
  have hp := cellVolume_pos
  have h0 := h.bound_nonneg
  have hu (x : Site) : cellVolume / 2 * (f x + f (-x)) * f x ≤ cellVolume * M * f x := by
    refine mul_le_mul_of_nonneg_right ?_ (h.nonneg x)
    exact (mul_le_mul_of_nonneg_left (add_le_add (h.bound x) (h.bound (-x)))
      (by positivity : 0 ≤ cellVolume / 2)).trans_eq (by ring)
  have hm := h.summable.mul_left (cellVolume * M)
  have hs := Summable.of_nonneg_of_le (fun x => mul_nonneg
    (mul_nonneg (by positivity : 0 ≤ cellVolume/2) (add_nonneg (h.nonneg x) (h.nonneg (-x))))
    (h.nonneg x)) hu hm
  refine (hs.tsum_le_tsum hu hm).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left h.mass (by positivity)

theorem RowBound.cubic (h : RowBound f A M) (hν : FourierCell ν) :
    ∫ k, |spectrum f k| ^ 3 ∂ν ≤ cellVolume * M * A^2 := by
  have ha := h.mass_nonneg
  have hi : Integrable (fun k => A * spectrum f k ^ 2) ν :=
    h.integrable_square.const_mul _
  refine (integral_mono (h.integrable_power 3) hi ?_).trans ?_
  · intro k
    dsimp only
    rw [pow_succ,sq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right (h.transform k) (sq_nonneg _)
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (h.energy hν) ha).trans_eq (by ring)

end
end IsingLattice.Spectral
