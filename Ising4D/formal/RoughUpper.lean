import Ising4D.formal.InfraredSum
import Ising4D.formal.CriticalIsing
import Ising4D.formal.DLimit

/-!
# Aizenman–Graham upper bound and the size of the thermal response

Starting with the pointwise critical infrared bound, we prove the
three inequalities of (upper) in §3 for the original free spin law.
The proof uses neither a correlation length nor an asymptotic formula
for the bubble.  Integrate an explicit positive primitive of F'.
-/

namespace IsingLattice.Thermal
noncomputable section
open Filter Real
open scoped Topology

variable {t A : ℝ}

theorem susceptibility_atTop :
    Tendsto (fun t => chi (betaC-t)) (𝓝[>] 0) atTop :=
  critical_limits.1.comp (gap_tendsto_left betaC)

theorem logSize_atTop : Tendsto logSize (𝓝[>] 0) atTop :=
  tendsto_log_atTop.comp susceptibility_atTop

theorem small_logSize : Tendsto (fun t => logSize t * thermalInverse t)
    (𝓝[>] 0) (𝓝 0) := by
  simpa only [Function.comp_def, id_eq, div_eq_mul_inv,logSize,thermalInverse] using
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp susceptibility_atTop

theorem coarse_budget (hIR : InfraredMajorant betaC A) :
    0 < bubbleBudget A := bubbleBudget_pos
  (zero_le_one.trans (hIR.one_le critical_point_bounds.1.le))

theorem local_bubble (hIR : InfraredMajorant betaC A)
    (ht : 0 < t) (hc : t < betaC) :
    B t ≤ bubbleBudget A * (1 + logSize t) := by
  have hβ := sub_nonneg.mpr hc.le
  exact (hIR.lower hβ (sub_le_self _ ht.le)).bubble_log_chi hβ
    (summable_of_lt_betaC hβ (sub_lt_self _ ht))

theorem contact_vanishes (hIR : InfraredMajorant betaC A) :
    Tendsto (fun t => B t / chi (betaC-t)) (𝓝[>] 0) (𝓝 0) := by
  have he : Tendsto (fun t => bubbleBudget A *
        (thermalInverse t + logSize t * thermalInverse t)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (critical_limits.2.add small_logSize).const_mul (bubbleBudget A)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · filter_upwards [eventual_logSize_lower ordered_nonempty] with t hh
    have hβ := sub_nonneg.mpr hh.2.1.le
    have hχ := chi_pos hβ (summable_of_lt_betaC hβ (sub_lt_self _ hh.1))
    exact div_nonneg (tsum_nonneg fun _ => sq_nonneg _) hχ.le
  · filter_upwards [eventual_logSize_lower ordered_nonempty] with t hh
    have hβ := sub_nonneg.mpr hh.2.1.le
    have hχ := chi_pos hβ (summable_of_lt_betaC hβ (sub_lt_self _ hh.1))
    rw [div_eq_mul_inv, thermalInverse, ← one_add_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (local_bubble hIR hh.1 hh.2.1) (by positivity)

theorem bubble_q_lower (hIR : InfraredMajorant betaC A) :
    ∀ᶠ t in 𝓝[>] 0, 1 ≤ 16 * B t * q (betaC-t) := by
  filter_upwards [eventual_logSize_lower ordered_nonempty,
    (contact_vanishes hIR).eventually_lt_const (show (0:ℝ)<1/2 by norm_num)] with t hh hl
  have hβ := sub_nonneg.mpr hh.2.1.le
  have hs := summable_of_lt_betaC hβ (sub_lt_self _ hh.1)
  have harr : tanh (betaC-t) ≤ 1 := by
    rw [tanh_eq_sinh_div_cosh, div_le_one (cosh_pos _), sinh_eq, cosh_eq]
    linarith only [exp_pos (-(betaC-t))]
  have hB : 0 ≤ B t := tsum_nonneg fun _ => sq_nonneg _
  have hh' : 1 ≤ B t / chi (betaC-t) +
      8 * tanh (betaC-t) * B t * q (betaC-t) := (ag_bound hβ hs).1
  linarith only [hh',hl,mul_le_mul_of_nonneg_right harr (mul_nonneg hB (q_nonneg hβ))]

def agPrimitive (t : ℝ) : ℝ := (2 + logSize t) * thermalInverse t

theorem agPrimitive_zero : Tendsto agPrimitive (𝓝[>] 0) (𝓝 0) := by
  unfold agPrimitive
  simpa only [add_mul,mul_zero,add_zero] using
    (critical_limits.2.const_mul 2).add small_logSize

theorem agPrimitive_slope (ht : 0 < t) (hc : t < betaC) :
    HasDerivAt agPrimitive ((1 + logSize t) * (8*q (betaC-t))) t := by
  have hβ := sub_nonneg.mpr hc.le
  have hχ := chi_pos hβ (summable_of_lt_betaC hβ (sub_lt_self _ ht))
  apply (((logSize_hasDerivAt ht hc).const_add 2).mul (critical_derivative ht hc)).congr_deriv
  unfold speed thermalInverse
  field_simp
  ring

theorem susceptibility_implicit (hIR : InfraredMajorant betaC A) :
    ∀ᶠ t in 𝓝[>] 0, t * chi (betaC-t) ≤ 2 * bubbleBudget A * (2 + logSize t) := by
  have hlim : Tendsto (fun t => 2 * bubbleBudget A * agPrimitive t - t)
      (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun t => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (agPrimitive_zero.const_mul (2 * bubbleBudget A)).sub hid
  filter_upwards [eventual_logSize_lower ordered_nonempty,
    eventually_prefix (bubble_q_lower hIR)] with t hh hp
  obtain ⟨ht,hc,_⟩ := hh
  have hβ := sub_nonneg.mpr hc.le
  have hχ := chi_pos hβ (summable_of_lt_betaC hβ (sub_lt_self _ ht))
  have hint : 0 ≤ 2 * bubbleBudget A * agPrimitive t - t := by
    refine nonneg_of_slope (f := fun s => 2 * bubbleBudget A * agPrimitive s - s) ht hlim
      (d := fun s => 2 * bubbleBudget A * ((1 + logSize s) * (8*q (betaC-s))) - 1) ?_ ?_
    · intro s hs
      exact ((agPrimitive_slope hs.1 (hs.2.trans_lt hc)).const_mul (2 * bubbleBudget A)).sub (hasDerivAt_id' s)
    · intro s hs
      have hq := q_nonneg (sub_nonneg.mpr (hs.2.trans hc.le))
      dsimp only
      linarith only [hp s hs, mul_le_mul_of_nonneg_right
        (local_bubble hIR hs.1 (hs.2.trans_lt hc)) hq]
  rw [agPrimitive, thermalInverse, ← mul_assoc, ← div_eq_mul_inv, sub_nonneg,
    le_div_iff₀ hχ] at hint
  exact hint

/-- Resolving the implicit logarithm costs only an absolute factor in
log χ.  This step must precede use of a near-critical length estimate. -/
theorem log_size_bound (hIR : InfraredMajorant betaC A) :
    ∀ᶠ t in 𝓝[>] 0, logSize t ≤ 2 * T t := by
  have hA := coarse_budget hIR
  filter_upwards [eventual_logSize_lower ordered_nonempty, susceptibility_implicit hIR,
    logSize_atTop.eventually (eventually_ge_atTop (4 * (log (2*bubbleBudget A) + log 4)))]
        with t hh hi hbig
  obtain ⟨ht,hc,hT,hL⟩ := hh
  have hβ := sub_nonneg.mpr hc.le
  have hχ := chi_pos hβ (summable_of_lt_betaC hβ (sub_lt_self _ ht))
  have hp : 0 < 2 + logSize t := by linarith
  have hlog := log_le_log (mul_pos ht hχ) hi
  rw [log_mul ht.ne' hχ.ne',log_mul (by positivity) hp.ne'] at hlog
  have hsub := log_le_sub_one_of_pos (div_pos hp (by norm_num : (0:ℝ)<4))
  rw [log_div hp.ne' (by norm_num)] at hsub
  change log t + logSize t ≤ _ at hlog
  rw [T, one_div, log_inv]
  linarith only [hbig,hlog,hsub]

/-- All three estimates in (upper), with a common explicit clock
constant.  The sole hypothesis is the critical spin infrared estimate. -/
theorem coarse_upper (hIR : InfraredMajorant betaC A) :
    ∀ᶠ t in 𝓝[>] 0,
      t * chi (betaC-t) ≤ 8 * bubbleBudget A * T t ∧
      B t ≤ 3 * bubbleBudget A * T t ∧ 1 ≤ 16 * B t * q (betaC-t) := by
  have hp := coarse_budget hIR
  filter_upwards [eventual_logSize_lower ordered_nonempty,
    susceptibility_implicit hIR, log_size_bound hIR, bubble_q_lower hIR] with t hh hi hl hq
  have hb := local_bubble hIR hh.1 hh.2.1
  have h₁ := mul_le_mul_of_nonneg_left hl hp.le
  have h₂ := mul_le_mul_of_nonneg_left hh.2.2.1 hp.le
  exact ⟨by linarith only [hi,h₁,h₂], by linarith only [hb,h₁,h₂], hq⟩

end
end IsingLattice.Thermal
