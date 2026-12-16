import Ising4D.formal.ThermalScale
import Ising4D.formal.Sharpness

/-!
# Exact thermal identity and conditional logarithmic susceptibility law

The hypothesis on q in the two final implications is a critical-scale
estimate. It is not supplied by the derivative identities. The exponent
and the factor eight are kept explicit in both conclusions.
-/

namespace IsingLattice
noncomputable section
open Filter Thermal
open scoped Topology

def thermalInverse (t : ℝ) : ℝ := (chi (betaC - t))⁻¹

def scaledQ (t : ℝ) : ℝ := q (betaC - t) * T t ^ ((1 : ℝ)/3)

def scaledChi (t : ℝ) : ℝ := profile t * chi (betaC - t)

theorem critical_derivative {t : ℝ} (ht : 0 < t) (htc : t < betaC) :
    HasDerivAt thermalInverse (8 * q (betaC - t)) t :=
  thermal_hasDerivAt_of_summable (sub_pos.mpr htc)
    (summable_of_lt_betaC (sub_nonneg.mpr htc.le) (sub_lt_self _ ht))

theorem critical_derivative_eventually (hne : ordered.Nonempty) :
    ∀ᶠ t in 𝓝[>] 0, HasDerivAt thermalInverse (8 * q (betaC - t)) t := by
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_lt_nhds (betaC_pos hne)).filter_mono nhdsWithin_le_nhds] with t ht htc
  exact critical_derivative ht htc

/-- The elementary mean-field lower bound, requiring no logarithmic
estimate. -/
theorem chi_lower {t : ℝ} (ht : 0 < t) (htc : t < betaC) :
    1 / (8 * t) ≤ chi (betaC - t) := by
  have hne : ordered.Nonempty := by
    by_contra hn
    have he := Set.not_nonempty_iff_eq_empty.mp hn
    have h0 : betaC = 0 := by simp [betaC, he]
    exact not_le_of_gt ht (htc.trans_eq h0).le
  have hlim : Tendsto (fun u => 8*u - thermalInverse u) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun u => u) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [thermalInverse, mul_zero, sub_zero] using
      (hi.const_mul 8).sub (critical_thermal_limit hne)
  have h : 0 ≤ 8*t - thermalInverse t := by
    refine nonneg_of_slope (f := fun u => 8*u - thermalInverse u) ht hlim (d := fun u => 8 * 1 - 8 * q (betaC-u)) ?_ ?_
    · intro u hu
      exact ((hasDerivAt_id' u).const_mul 8).sub
        (critical_derivative hu.1 (hu.2.trans_lt htc))
    · intro u hu
      have h0 := sub_nonneg.mpr (hu.2.trans htc.le)
      have hs := summable_of_lt_betaC h0 (sub_lt_self _ hu.1)
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (q_le_one h0 hs) (by norm_num))
  have h0 := sub_nonneg.mpr htc.le
  have hc := chi_pos h0 (summable_of_lt_betaC h0 (sub_lt_self _ ht))
  exact (one_div_le (by positivity) hc).mpr (by rw [one_div]; exact sub_nonneg.mp h)

theorem scaledChi_eq (t : ℝ) :
    scaledChi t = (thermalInverse t / profile t)⁻¹ := by
  rw [scaledChi, thermalInverse, inv_div, div_inv_eq_mul]

theorem scaledChi_tendsto_of_q (hne : ordered.Nonempty) {a : ℝ} (ha : 0 < a)
    (hq : Tendsto scaledQ (𝓝[>] 0) (𝓝 a)) :
    Tendsto scaledChi (𝓝[>] 0) (𝓝 ((8*a)⁻¹)) := by
  have hd : Tendsto (fun t => 8 * q (betaC - t) * T t ^ ((1 : ℝ)/3))
      (𝓝[>] 0) (𝓝 (8*a)) := by
    simpa only [mul_assoc, scaledQ] using hq.const_mul 8
  have hc : 0 < 8*a := by positivity
  have h := scaled_tendsto (f := thermalInverse) (d := fun t => 8 * q (betaC-t))
    hc.le (critical_thermal_limit hne) (critical_derivative_eventually hne) hd
  rw [funext scaledChi_eq]
  exact h.inv₀ hc.ne'

theorem mainLaw_of_scaledQ (hne : ordered.Nonempty) {a : ℝ} (ha : 0 < a)
    (hq : Tendsto scaledQ (𝓝[>] 0) (𝓝 a)) : MainLaw :=
  ⟨hne, betaC_pos hne, fun _ hβ hb => summable_of_lt_betaC hβ hb,
    (8*a)⁻¹, by positivity, scaledChi_tendsto_of_q hne ha hq⟩

theorem scaledChi_rate_of_q (hne : ordered.Nonempty) {a K ε : ℝ}
    (ha : 0 < a) (hK : 0 ≤ K) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hq : ∀ᶠ t in 𝓝[>] 0, |scaledQ t - a| ≤ K * T t ^ (-ε)) :
    ∀ᶠ t in 𝓝[>] 0, |scaledChi t - (8*a)⁻¹| ≤
      (2 / (8*a)^2 * (8*K + (8*a)/3)) * T t ^ (-ε) := by
  have hc : 0 < 8*a := by positivity
  have hh : ∀ᶠ t in 𝓝[>] 0, |8 * q (betaC-t) * T t ^ ((1 : ℝ)/3) - 8*a| ≤
      8*K * T t ^ (-ε) := by
    filter_upwards [hq] with t ht
    rw [mul_assoc, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (by norm_num)
  rw [funext scaledChi_eq]
  exact inverse_scaled_rate (f := thermalInverse) (d := fun t => 8 * q (betaC-t))
    hc (by positivity : 0 ≤ 8*K) hε hε1 (critical_thermal_limit hne)
    (critical_derivative_eventually hne) hh

end
end IsingLattice
