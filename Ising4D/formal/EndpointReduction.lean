import Ising4D.formal.CriticalIsing
import Ising4D.formal.DLimit

/-!
# Quantitative reduction to the spin bubble, q and one endpoint test

The conversion of a temperature error into a log-susceptibility error
requires only the rough bound t B ≤ 1/16. The Aizenman–Graham inequality
and the elementary susceptibility lower bound give q ≥ t on this range.
In particular the separate D implication does not require a prior
asymptotic formula for the bubble.
-/

namespace IsingLattice.Thermal
noncomputable section
open Filter
open scoped Topology

variable {t C b Q δ θ : ℝ}

theorem q_ge_gap (ht : 0 < t) (htc : t < betaC) (hB : t * B t ≤ 1/16) :
    t ≤ q (betaC-t) := by
  have hβ := sub_nonneg.mpr htc.le
  have hs := summable_of_lt_betaC hβ (sub_lt_self _ ht)
  have hχ := chi_pos hβ hs
  have hq := q_nonneg hβ
  have hb : 0 ≤ B t := tsum_nonneg fun _ => sq_nonneg _
  have hu := (one_div_le (by positivity : 0 < 8*t) hχ).mp (chi_lower ht htc)
  rw [one_div] at hu
  have hh : Real.tanh (betaC-t) ≤ 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_le_one (Real.cosh_pos _),
        Real.sinh_eq, Real.cosh_eq]
    linarith only [Real.exp_pos (-(betaC-t))]
  have hag : 1 ≤ B t / chi (betaC-t) +
      8 * Real.tanh (betaC-t) * B t * q (betaC-t) := (ag_bound hβ hs).1
  rw [div_eq_mul_inv] at hag
  have hlow : 1 / 2 ≤ 8 * B t * q (betaC-t) := by
    linarith only [hag, hB, mul_le_mul_of_nonneg_left hu hb,
      mul_le_mul_of_nonneg_right hh (mul_nonneg hb hq)]
  by_contra! h
  rcases hb.eq_or_lt with h0|hp
  · rw [← h0] at hlow
    norm_num at hlow
  · linarith only [hlow, hB, mul_lt_mul_of_pos_left h hp]

theorem logSize_upper_of_rough_bubble (hB : ∀ᶠ t in 𝓝[>] 0, t * B t ≤ 1/16) :
    ∀ᶠ t in 𝓝[>] 0, logSize t ≤ 2 * T t := by
  have hi : Tendsto (fun u => u) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h0 : Tendsto (fun u => thermalInverse u - u^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using critical_limits.2.sub (hi.pow 2)
  filter_upwards [eventually_prefix hB, eventual_logSize_lower ordered_nonempty] with t hB' ht
  obtain ⟨ht,hc,_⟩ := ht
  have hl : 0 ≤ thermalInverse t - t^2 := by
    refine nonneg_of_slope (f := fun u => thermalInverse u - u^2)
      (d := fun u => 8*q (betaC-u) - 2*u) ht h0 ?_ ?_
    · intro u hu
      simpa using (critical_derivative hu.1 (hu.2.trans_lt hc)).sub ((hasDerivAt_id' u).pow 2)
    · intro u hu
      dsimp only
      linarith only [hu.1,q_ge_gap hu.1 (hu.2.trans_lt hc) (hB' u hu)]
  have hβ := sub_nonneg.mpr hc.le
  have hχ := chi_pos hβ (summable_of_lt_betaC hβ (sub_lt_self _ ht))
  have hu : chi (betaC-t) ≤ (1/t)^2 := by
    rw [one_div_pow, le_one_div hχ (pow_pos ht 2), one_div]
    exact sub_nonneg.mp hl
  have h := Real.log_le_log hχ hu
  rw [Real.log_pow] at h
  norm_num [logSize, T] at h ⊢
  exact h

theorem gap_mul_T : Tendsto (fun t => t * T t) (𝓝[>] 0) (𝓝 0) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  simpa only [Function.comp_def, id_eq, T, one_div, div_inv_eq_mul, mul_comm] using h

theorem rough_bubble_of_ratio (hB : Tendsto bubbleRatio (𝓝[>] 0) (𝓝 b)) :
    ∀ᶠ t in 𝓝[>] 0, t * B t ≤ 1/16 := by
  have h : Tendsto (fun t => t * B t) (𝓝[>] 0) (𝓝 0) := by
    have hh := gap_mul_T.mul hB
    rw [zero_mul] at hh
    apply hh.congr'
    filter_upwards [T_atTop.eventually (eventually_gt_atTop 0)] with t ht
    rw [bubbleRatio, mul_assoc, mul_div_cancel₀ _ ht.ne']
  exact (h.eventually_lt_const (by norm_num : (0:ℝ) < 1/16)).mono fun _ ht => ht.le

/-- The only temperature comparison used here is t B ≤ 1/16.
The endpoint hypothesis is on the signed quadratic test after the
normalisation by m₂ + 1/4. -/
theorem spatialD_of_endpoint (i : Fin 4) (hC : 0 ≤ C)
    (hB : ∀ᶠ t in 𝓝[>] 0, t * B t ≤ 1/16)
    (hdef : ∀ᶠ t in 𝓝[>] 0, |normalizedDefect i (betaC-t)| ≤ C * T t ^ (-(3:ℝ)/2)) :
    ∃ D, 0 < D ∧ Rate (fun t => spatialD i (betaC-t)) D (1/2) := by
  apply D_rate_of_defect ordered_nonempty i
    (by positivity : 0 ≤ C * ((1:ℝ)/2) ^ (-(3:ℝ)/2))
  filter_upwards [logSize_upper_of_rough_bubble hB,
    eventual_logSize_lower ordered_nonempty,hdef] with t hh ht he
  obtain ⟨_,_,hT,hL⟩ := ht
  have hL0 : 0 < logSize t := by linarith only [hT,hL]
  have hpow := Real.rpow_le_rpow_of_nonpos
    (by positivity : 0 < (1/2) * logSize t) (by linarith only [hh] : (1/2) * logSize t ≤ T t)
    (show -(3:ℝ)/2 ≤ 0 by norm_num)
  rw [Real.mul_rpow (by norm_num) hL0.le] at hpow
  rw [mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left hpow hC)


theorem normalized_defect_of_second (i : Fin 4) (hC : 0 ≤ C)
    (h : ∀ᶠ t in 𝓝[>] 0, |secondDefect i (betaC-t)| ≤
      C * m2 i (betaC-t) * T t ^ (-(3:ℝ)/2)) :
    ∀ᶠ t in 𝓝[>] 0, |normalizedDefect i (betaC-t)| ≤ C * T t ^ (-(3:ℝ)/2) := by
  filter_upwards [eventual_logSize_lower ordered_nonempty,h] with t ht he
  obtain ⟨ht,hc,hT,_⟩ := ht
  have hβ := sub_pos.mpr hc
  have hm := m2_pos hβ (summable_of_lt_betaC hβ.le (sub_lt_self _ ht)) i
  have hp : 0 < m2 i (betaC-t) + 1/4 := by positivity
  have hT0 := zero_lt_one.trans_le hT
  rw [normalizedDefect, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  refine he.trans ?_
  rw [mul_right_comm C]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) (by positivity)

theorem fixed_bubble_rate {e : Site} (he : l1 e = 1)
    (hq : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] 0,
      |qInfinity (betaC-t) e * B t ^ ((1 : ℝ)/3) - Q| ≤ K * B t ^ (-δ)) :
    BubbleRate Q δ := by
  obtain ⟨K,hK,h⟩ := hq
  refine ⟨K,hK,?_⟩
  filter_upwards [eventual_logSize_lower ordered_nonempty,h] with t ht h'
  obtain ⟨ht,hc,_⟩ := ht
  have hβ := sub_nonneg.mpr hc.le
  rw [qInfinity_eq hβ (summable_of_lt_betaC hβ (sub_lt_self _ ht)) e he] at h'
  exact h'

/-- A quantitative reduction in the manuscript normalisations. The
hypotheses still require proofs on the actual lattice at all sufficiently
small positive t. The signed endpoint test suffices for the length result.
Only the first two asymptotic inputs are needed for susceptibility. -/
theorem quantitative_reduction {e : Site} (he : l1 e = 1) (i : Fin 4)
    (hb : 0 < b) (hQ : 0 < Q) (hδ : 0 < δ) (hθ : 0 < θ)
    (hB : Rate bubbleRatio b θ)
    (hq : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] 0,
      |qInfinity (betaC-t) e * B t ^ ((1 : ℝ)/3) - Q| ≤ K * B t ^ (-δ))
    (hdef : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] 0, |secondDefect i (betaC-t)| ≤
      C * m2 i (betaC-t) * T t ^ (-(3:ℝ)/2)) :
    let A := amplitude b Q
    let r := min (1/2) (min δ (min θ 1))
    ∃ D, 0 < D ∧ Rate (fun t => spatialD i (betaC-t)) D (1/2) ∧
      MainLaw ∧ 0 < A ∧ 0 < r ∧
      Rate (fun t => deriv thermalInverse t * T t ^ ((1 : ℝ)/3)) A⁻¹ r ∧
      Rate scaledChi A r ∧ Rate scaledLength (Real.sqrt (D*A/2)) r := by
  obtain ⟨C,hC,hd⟩ := hdef
  obtain ⟨D,hD,hD'⟩ := spatialD_of_endpoint i hC
    (rough_bubble_of_ratio (hB.tendsto hθ)) (normalized_defect_of_second i hC hd)
  exact ⟨D,hD,hD', quantitative_main_of_rates ordered_nonempty i hb hQ hD hδ hθ
    (by norm_num) hB (fixed_bubble_rate he hq) hD'⟩

end
end IsingLattice.Thermal
