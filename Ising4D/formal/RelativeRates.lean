import Ising4D.formal.PhysicalMain
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# The three equivalent functions, including relative error

Write the model conclusions in the convention of the manuscript.
The error bound on the ratio is stated in addition to the standard
mathlib asymptotic equivalence. Each comparison function is eventually
strictly positive.
-/

namespace IsingLattice.Thermal
noncomputable section
open Filter Real Asymptotics
open scoped Topology

structure RelativeRate (f v : ℝ → ℝ) (ε : ℝ) : Prop where
  positive : ∀ᶠ t in 𝓝[>] 0, 0 < v t
  equivalent : IsEquivalent (𝓝[>] 0) f v
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] 0, |f t / v t - 1| ≤ C * (log (1/t)) ^ (-ε)

variable {f v z : ℝ → ℝ} {c A D ε : ℝ}

theorem Rate.relative (hr : Rate z c ε) (he : 0 < ε) (hc : 0 < c)
    (h : ∀ᶠ t in 𝓝[>] 0, 0 < v t ∧ f t / v t = z t / c) :
    RelativeRate f v ε := by
  have hv := h.mono fun _ hh => hh.1
  refine ⟨hv,?_,?_⟩
  · apply (isEquivalent_iff_tendsto_one (hv.mono fun _ hh => hh.ne')).mpr
    have ht := (hr.tendsto he).div_const c
    rw [div_self hc.ne'] at ht
    exact ht.congr' (h.mono fun _ hh => hh.2.symm)
  · obtain ⟨K,hK,hk⟩ := hr
    refine ⟨K/c,div_nonneg hK hc.le,?_⟩
    filter_upwards [hk,h] with t hu ht
    rw [ht.2,show z t / c - 1 = (z t-c)/c by rw [sub_div,div_self hc.ne'],
      abs_div,abs_of_pos hc,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hu hc.le

theorem Rate.susceptibility (hr : Rate scaledChi A ε) (he : 0 < ε) (hA : 0 < A) :
    RelativeRate (fun t => chi (betaC-t))
      (fun t => A * t⁻¹ * (log (1/t))^((1:ℝ)/3)) ε := by
  apply hr.relative he hA
  filter_upwards [PalmEstimate.CutoffRange.eventually] with t ht
  have hT := ht.pos
  have hp := ht.1
  change 0 < A * t⁻¹ * (T t)^((1:ℝ)/3) ∧ _ = _
  refine ⟨by positivity,?_⟩
  change chi (betaC-t) / (A * t⁻¹ * (T t)^((1:ℝ)/3)) = _ / A
  rw [scaledChi,profile,neg_div,rpow_neg hT.le]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem Rate.inverse_derivative
    (hr : Rate (fun t => deriv thermalInverse t * T t ^ ((1:ℝ)/3)) A⁻¹ ε)
    (he : 0 < ε) (hA : 0 < A) :
    RelativeRate (deriv (fun t => (chi (betaC-t))⁻¹))
      (fun t => A⁻¹ * (log (1/t))^(-(1:ℝ)/3)) ε := by
  apply hr.relative he (inv_pos.mpr hA)
  filter_upwards [PalmEstimate.CutoffRange.eventually] with t ht
  have hT := ht.pos
  change 0 < A⁻¹ * (T t)^(-(1:ℝ)/3) ∧ _ = _
  refine ⟨by positivity,?_⟩
  change deriv thermalInverse t / (A⁻¹ * (T t)^(-(1:ℝ)/3)) = _ / A⁻¹
  rw [neg_div,rpow_neg hT.le]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem Rate.length (hr : Rate scaledLength (√(D*A/2)) ε)
    (he : 0 < ε) (hD : 0 < D) (hA : 0 < A) :
    RelativeRate (fun t => secondMomentLength (betaC-t))
      (fun t => √(D*A/2) * t^(-(1:ℝ)/2) * (log (1/t))^((1:ℝ)/6)) ε := by
  apply hr.relative he (by positivity)
  filter_upwards [PalmEstimate.CutoffRange.eventually] with t ht
  have hT := ht.pos
  have hp := ht.1
  change 0 < √(D*A/2) * t^(-(1:ℝ)/2) * (T t)^((1:ℝ)/6) ∧ _ = _
  refine ⟨by positivity,?_⟩
  change secondMomentLength (betaC-t) / (√(D*A/2) * t^(-(1:ℝ)/2) * (T t)^((1:ℝ)/6)) = _ / _
  rw [scaledLength,neg_div,rpow_neg hp.le,neg_div,rpow_neg hT.le]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

end
end IsingLattice.Thermal
