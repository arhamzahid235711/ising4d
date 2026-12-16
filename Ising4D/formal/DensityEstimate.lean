import Ising4D.formal.CellOrthogonality
import Ising4D.formal.RadialProfile

/-!
# From uniform low-frequency matching to the exact cubic coefficient

Extend the lattice integrand by zero outside its Fourier cell. The
whole-space comparison then consists of the high-frequency envelope
and two positive multiples of the elementary continuum profile.
-/

namespace IsingLattice.Spectral
noncomputable section
open Filter MeasureTheory
open scoped Topology Real

variable {β I D M W : ℝ} {m n : ℕ}

def modelError (β D M W : ℝ) (k : Frequency) :=
  nearCoeff D M / (W^10)^3 * model β D k + farCoeff D / (W^10)^3 * model β (2/W^10) k

def modelBudget (D M : ℝ) := nearCoeff D M * modelTotal D + farCoeff D * π^2 / 2

theorem modelBudget_nonneg (hD : 0 < D) (hM : 0 ≤ M) : 0 ≤ modelBudget D M := by
  have h1 := nearCoeff_nonneg hD.le hM
  have h2 := modelTotal_pos hD
  have h3 := farCoeff_nonneg hD.le
  unfold modelBudget
  positivity

theorem modelError_integrable (hc : 0 < chi β) (hD : 0 < D) (hW : 0 < W) (M : ℝ) :
    Integrable (modelError β D M W) := by
  have h := model_integrable hc (by positivity : 0 < 2 / W^10)
  exact ((model_integrable hc hD).const_mul _).add'' (h.const_mul _)

theorem modelError_integral (hc : 0 < chi β) (hD : 0 < D) (hM : 0 ≤ M) (hW : 1 ≤ W) :
    ∫ k, modelError β D M W k ≤ modelBudget D M / W^2 := by
  have hw := zero_lt_one.trans_le hW
  have h0 : 0 < 2/W^10 := by positivity
  have h1 := (model_integrable hc hD).const_mul (nearCoeff D M / (W^10)^3)
  have h2 := (model_integrable hc h0).const_mul (farCoeff D / (W^10)^3)
  unfold modelError
  rw [integral_add h1 h2,integral_const_mul,integral_const_mul,
    model_integral hc hD,model_integral hc h0,modelBudget,add_div]
  refine add_le_add ?_ ?_
  · rw [div_mul_eq_mul_div,←pow_mul]
    exact div_le_div_of_nonneg_left
      (mul_nonneg (nearCoeff_nonneg hD.le hM) (modelTotal_pos hD).le)
      (by positivity) (pow_le_pow_right₀ hW (by norm_num))
  · have he : farCoeff D / (W^10)^3 * modelTotal (2/W^10) =
        (farCoeff D * π^2 / 2) / W^10 := by
      unfold modelTotal
      field_simp
      ring
    rw [he]
    have hp := farCoeff_nonneg hD.le
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hW (by norm_num))

theorem density_compare (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hD : 0 < D) (hM : 0 ≤ M) (hW : 1 ≤ W) (hp : 1 ≤ π * W^10)
    (hc : (W^10)^32 ≤ chi β) (h : ShellCuts β W m n)
    (hm : ∀ k, scaled k β ≤ W^10 →
      |ratio k β - profile D (scaled k β)| ≤ M / (W^10)^6) (k : Frequency) :
    |zone.indicator (density β) k - model β D k| ≤
      zone.indicator (highEnvelope β I W m n) k + modelError β D M W k := by
  have hw := zero_lt_one.trans_le hW
  have hR : 1 ≤ W^10 := one_le_pow₀ hW
  have hr := zero_lt_one.trans_le hR
  have h1 := nearCoeff_nonneg hD.le hM
  have h2 := farCoeff_nonneg hD.le
  have hi := highEnvelope_nonneg hβ hs (zero_le_one.trans (hir.one_le hβ)) W m n k
  have ha := model_nonneg hβ hs hD.le k
  have hb := model_nonneg hβ hs (by positivity : 0 ≤ 2/W^10) k
  unfold modelError
  by_cases hlow : scaled k β ≤ W^10
  · have hk := near_in_zone hR hp hc hlow
    rw [Set.indicator_of_mem hk,Set.indicator_of_mem hk]
    exact (near_density hβ hs hD.le hM hR hc hlow (hm k hlow)).trans
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_left hi))
  · have hf := not_le.mp hlow
    have ha' : |zone.indicator (density β) k| ≤ zone.indicator (highEnvelope β I W m n) k := by
      by_cases hk : k ∈ zone
      · rw [Set.indicator_of_mem hk,Set.indicator_of_mem hk]
        exact highEnvelope_dominates hβ hs hir hw h hk hf
      · simp only [Set.indicator_of_not_mem hk,abs_zero,le_refl]
    refine (abs_sub _ _).trans (add_le_add ha' ?_)
    rw [abs_of_nonneg ha]
    exact (far_density hD hr hf.le).trans (le_add_of_nonneg_left (by positivity))

theorem density_integral_bound (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hD : 0 < D) (hM : 0 ≤ M) (hW : 1 ≤ W) (hp : 1 ≤ π * W^10)
    (hc : (W^10)^32 ≤ chi β)
    (hm : ∀ k, scaled k β ≤ W^10 →
      |ratio k β - profile D (scaled k β)| ≤ M / (W^10)^6) :
    |(∫ k in zone, density β k) - modelTotal D| ≤
      (highCoeff I + modelBudget D M) / W^2 := by
  have hw := zero_lt_one.trans_le hW
  have hχ := chi_pos hβ hs
  have hwc : W^2 ≤ chi β := by
    rw [←pow_mul] at hc
    exact (pow_le_pow_right₀ hW (by norm_num : (2:ℕ) ≤ 10*32)).trans hc
  obtain ⟨m,n,h⟩ := shell_cuts hW hwc
  have he : IntegrableOn (highEnvelope β I W m n) zone :=
    highEnvelope_integrable (ν := cellMeasure) hβ hs hir h
  have hd : IntegrableOn (density β) zone := density_integrable (ν := cellMeasure) hβ hs
  have h1 := he.integrable_indicator zone_measurable
  have h2 := modelError_integrable hχ hD hw M
  have h3 := hd.integrable_indicator zone_measurable
  rw [←integral_indicator zone_measurable,←model_integral hχ hD,←integral_sub h3
    (model_integrable hχ hD),←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (h1.add'' h2) (Eventually.of_forall fun k => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    exact density_compare hβ hs hir hD hM hW hp hc h hm k
  · rw [integral_add h1 h2,integral_indicator zone_measurable,add_div]
    exact add_le_add (highEnvelope_integral (ν := cellMeasure) cell_orthogonal hβ hs hir hw h)
      (modelError_integral hχ hD hM hW)

theorem product_error (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hD : 0 < D) (hM : 0 ≤ M) (hW : 1 ≤ W) (hp : 1 ≤ π * W^10)
    (hc : (W^10)^32 ≤ chi β)
    (hm : ∀ k, scaled k β ≤ W^10 →
      |ratio k β - profile D (scaled k β)| ≤ M / (W^10)^6) :
    |productSlope β - bubbleCoeff D| ≤
      (2/cellVolume) * (highCoeff I + modelBudget D M) / W^2 := by
  have hv := cellVolume_pos
  rw [product_fourier (ν := cellMeasure) cell_orthogonal hβ hs,←bubbleCoeff_identity hD,
    ←mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 2 / cellVolume),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (density_integral_bound hβ hs hir hD hM hW hp hc hm)
    (by positivity)

end
end IsingLattice.Spectral
