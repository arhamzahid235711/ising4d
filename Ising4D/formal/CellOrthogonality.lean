import Ising4D.formal.FourierCubic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals

/-!
# Character orthogonality for the actual four-dimensional Fourier cell

Lebesgue measure on [-π,π]⁴ is used without rescaling. Factorisation
into four one-dimensional integrals supplies the volume (2π)⁴. Only
the real parts of the complex characters enter the Ising transform.
-/

namespace IsingLattice.Spectral
noncomputable section
open Finset Filter MeasureTheory
open scoped Topology Real

def cellMeasure : Measure Frequency := volume.restrict zone

theorem zone_compact : IsCompact zone := isCompact_Icc

theorem zone_measurable : MeasurableSet zone := zone_compact.measurableSet

instance cellMeasure_finite : IsFiniteMeasure cellMeasure :=
  isFiniteMeasure_restrict.mpr (zone_compact.measure_lt_top.ne)

def character1 (n : ℤ) (u : ℝ) := Complex.exp ((n:ℂ)*Complex.I*(u:ℂ))

theorem character1_integral (n : ℤ) :
    ∫ u in Set.Icc (-π) π, character1 n u = if n = 0 then ((2*π:ℝ) : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le
    (show -π ≤ π by linarith only [Real.pi_pos])]
  by_cases h : n = 0
  · subst n
    simp [character1,intervalIntegral.integral_const,Complex.real_smul]
    ring
  · have hn : (n:ℂ) ≠ 0 := by exact_mod_cast h
    have he : Complex.exp ((n:ℂ)*Complex.I*π) =
        Complex.exp ((n:ℂ)*Complex.I*((-π:ℝ):ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨n,?_⟩
      push_cast
      ring
    unfold character1
    rw [if_neg h,integral_exp_mul_complex (mul_ne_zero hn Complex.I_ne_zero),he,sub_self,zero_div]

def character4 (x : Site) (k : Frequency) := Complex.exp ((phase k x : ℂ) * Complex.I)

theorem character_product (x : Site) (k : Frequency) :
    character4 x k = ∏ i, character1 (x i) (k i) := by
  rw [character4,phase,Complex.ofReal_sum,sum_mul,Complex.exp_sum]
  refine prod_congr rfl fun i _ => ?_
  unfold character1
  push_cast
  apply congrArg Complex.exp
  ring

theorem character_indicator (x : Site) (k : Frequency) :
    zone.indicator (character4 x) k =
      ∏ i, (Set.Icc (-π) π).indicator (character1 (x i)) (k i) := by
  by_cases h : k ∈ zone
  · rw [Set.indicator_of_mem h,character_product]
    exact prod_congr rfl fun i _ =>
      (Set.indicator_of_mem (show k i ∈ Set.Icc (-π) π from ⟨h.1 i,h.2 i⟩) _).symm
  · have he : ∃ i, k i ∉ Set.Icc (-π) π := by
      by_contra! he
      exact h ⟨fun i => (he i).1,fun i => (he i).2⟩
    obtain ⟨i,hi⟩ := he
    rw [Set.indicator_of_not_mem h]
    exact (prod_eq_zero (mem_univ i) (Set.indicator_of_not_mem hi _)).symm

theorem character4_integral (x : Site) :
    ∫ k, character4 x k ∂cellMeasure = if x = 0 then (cellVolume:ℂ) else 0 := by
  let f := fun (i : Fin 4) => (Set.Icc (-π) π).indicator (character1 (x i))
  have he : zone.indicator (character4 x) = fun k => ∏ i, f i (k i) :=
    funext (character_indicator x)
  rw [cellMeasure,←integral_indicator zone_measurable,he,
    integral_fintype_prod_eq_prod (Fin 4) (E := fun _ => ℝ) f]
  have h (i : Fin 4) : (∫ u, f i u) = if x i = 0 then ((2*π:ℝ) : ℂ) else 0 := by
    unfold f
    rw [integral_indicator measurableSet_Icc,character1_integral]
  by_cases hx : x = 0
  · simp_rw [h]
    simp [hx,cellVolume]
  · have hu : ∃ i, x i ≠ 0 := by
      by_contra! hu
      exact hx (funext hu)
    obtain ⟨i,hi⟩ := hu
    rw [if_neg hx]
    exact prod_eq_zero (mem_univ i) ((h i).trans (if_neg hi))

theorem character4_integrable (x : Site) : Integrable (character4 x) cellMeasure := by
  have hc : Continuous (character4 x) := by
    apply Complex.continuous_exp.comp
    have hp : Continuous fun k => phase k x := by
      unfold phase
      exact continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const
    exact (Complex.continuous_ofReal.comp hp).mul continuous_const
  exact ContinuousOn.integrableOn_compact zone_compact hc.continuousOn

theorem cell_orthogonal : FourierCell cellMeasure := by
  refine ⟨ae_restrict_mem zone_measurable,?_⟩
  intro x
  have h := integral_re (character4_integrable x)
  change ∫ k, (character4 x k).re ∂cellMeasure = (∫ k, character4 x k ∂cellMeasure).re at h
  rw [character4_integral] at h
  simp only [character4,Complex.exp_ofReal_mul_I_re] at h
  unfold wave
  exact h.trans (by split <;> simp)

theorem product_fourier_exact {β : ℝ} (hβ : 0 ≤ β) (hs : Summable (G β)) :
    productSlope β = (2 / (2*π)^4) * ∫ k in zone, density β k :=
  product_fourier (ν := cellMeasure) cell_orthogonal hβ hs

end
end IsingLattice.Spectral
