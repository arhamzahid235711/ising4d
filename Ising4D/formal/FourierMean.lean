import Ising4D.formal.AnnularSpectrum
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrating absolutely convergent lattice Fourier series

The integration lemmas below apply to any finite measure. For the
Fourier cell the two required properties are stated independently:
support in the cube, and the integrals of its characters. The
normalisation is unscaled Lebesgue volume.
-/

namespace IsingLattice.Spectral
noncomputable section
open Finset Filter MeasureTheory
open scoped Topology

def cellVolume := (2*Real.pi)^4

theorem cellVolume_pos : 0 < cellVolume := by
  unfold cellVolume
  have hp := Real.pi_pos
  positivity

structure FourierCell (ν : Measure Frequency) : Prop where
  support : ∀ᵐ k ∂ν, k ∈ zone
  orthogonal : ∀ x : Site, ∫ k, wave k x ∂ν = if x = 0 then cellVolume else 0

theorem wave_continuous (x : Site) : Continuous (fun k => wave k x) := by
  unfold wave phase
  apply Real.continuous_cos.comp
  exact continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const

theorem square_continuous : Continuous square := by
  unfold square
  exact continuous_finset_sum _ fun i _ => (continuous_apply i).pow 2

theorem orientation_continuous : Continuous orientation := by
  unfold orientation
  exact (continuous_finset_sum _ fun i _ => Real.continuous_cos.comp (continuous_apply i)).div_const _

variable {ν : Measure Frequency} [IsFiniteMeasure ν] {f : Site → ℝ} {A M : ℝ}

theorem integrable_of_bound {h : Frequency → ℝ} (hc : Continuous h) (hb : ∀ k, |h k| ≤ A) :
    Integrable h ν :=
  (integrable_const A).mono' hc.aestronglyMeasurable (Eventually.of_forall fun k => by
    rw [Real.norm_eq_abs]; exact hb k)

theorem RowBound.continuous (h : RowBound f A M) : Continuous (spectrum f) := by
  refine continuous_tsum (f := fun x k => wave k x * f x)
    (fun x => (wave_continuous x).mul continuous_const) h.summable ?_
  intro x k
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (h.nonneg _)]
  exact mul_le_of_le_one_left (h.nonneg x) (wave_bound k x)

theorem RowBound.integrable (h : RowBound f A M) : Integrable (spectrum f) ν :=
  integrable_of_bound h.continuous h.transform

theorem RowBound.integrable_power (h : RowBound f A M) (n : ℕ) :
    Integrable (fun k => |spectrum f k| ^ n) ν := by
  refine integrable_of_bound (A := A^n) (h.continuous.abs.pow _) ?_
  intro k
  rw [abs_pow,abs_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h.transform _) _

theorem RowBound.integrable_square (h : RowBound f A M) :
    Integrable (fun k => spectrum f k ^ 2) ν := by
  simpa only [sq_abs] using h.integrable_power (ν := ν) 2

/-- A uniform remainder estimate from a summable majorant. -/
theorem series_tail {ι : Type} {g h : ι → ℝ} (hg : Summable g) (hb : ∀ i, ‖h i‖ ≤ g i)
    (S : Finset ι) :
    ‖∑ i ∈ S, h i - ∑' i, h i‖ ≤ ∑' i, g i - ∑ i ∈ S, g i := by
  have hh := Summable.of_norm_bounded _ hg hb
  have ht := hh.subtype (↑S : Set ι)ᶜ
  have hr := hg.subtype (↑S : Set ι)ᶜ
  rw [← hh.sum_add_tsum_compl (s := S),← hg.sum_add_tsum_compl (s := S),sub_add_cancel_left,
    add_sub_cancel_left,norm_neg]
  have ha := IsingCurrent.summable_real_norm ht
  exact (norm_tsum_le_tsum_norm ha).trans (ha.tsum_le_tsum (fun i => hb i) hr)

/-- Exchange a uniformly majorised series with a finite integral. -/
theorem integral_uniform_series {ι : Type} {F : ι → Frequency → ℝ} {g : ι → ℝ}
    (hc : ∀ i, Continuous (F i)) (hg : Summable g) (hb : ∀ i k, ‖F i k‖ ≤ g i) :
    ∫ k, ∑' i, F i k ∂ν = ∑' i, ∫ k, F i k ∂ν := by
  have hi (i) : Integrable (F i) ν :=
    integrable_of_bound (hc i) fun k => by rw [←Real.norm_eq_abs]; exact hb i k
  have ht : Integrable (fun k => ∑' i, F i k) ν := by
    refine integrable_of_bound (A := ∑' i, g i) (continuous_tsum hc hg hb) ?_
    intro k
    rw [← Real.norm_eq_abs]
    have hs := IsingCurrent.summable_real_norm
      (Summable.of_norm_bounded _ hg (fun i => hb i k))
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun i => hb i k) hg)
  have he : HasSum (fun i => ∫ k, F i k ∂ν) (∫ k, ∑' i, F i k ∂ν) := by
    rw [HasSum,tendsto_iff_norm_sub_tendsto_zero]
    have hu : Tendsto (fun S : Finset ι => ((∑' i, g i) - ∑ i ∈ S, g i) * ν.real Set.univ)
        atTop (𝓝 0) := by
      simpa using (hg.hasSum.const_sub (∑' i, g i)).mul_const (ν.real Set.univ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun _ => norm_nonneg _) ?_
    intro S
    have hS : Integrable (fun k => ∑ i ∈ S, F i k) ν :=
      integrable_finset_sum _ (fun i _ => hi i)
    dsimp only
    rw [←integral_finset_sum S (fun i _ => hi i),←integral_sub hS ht]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun k =>
      series_tail hg (fun i => hb i k) S)
  exact he.tsum_eq.symm

theorem wave_integrable (x : Site) : Integrable (fun k => wave k x) ν :=
  integrable_of_bound (wave_continuous _) (fun k => wave_bound k x)

theorem wave_product_integrable (x y : Site) :
    Integrable (fun k => wave k x * wave k y) ν := by
  refine integrable_of_bound (A := 1) ((wave_continuous _).mul (wave_continuous _)) ?_
  intro k
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (wave_bound k _)).trans (wave_bound k _)

end
end IsingLattice.Spectral
