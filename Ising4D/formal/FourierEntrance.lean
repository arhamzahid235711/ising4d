import Ising4D.formal.CosineBarrier

/-!
# Entry at a prescribed fraction of the susceptibility

Let R=T^(1/16). On approach to criticality one can choose a single
earlier inverse temperature with χ₀=χ/R⁸ for all frequencies. The
whole interval of comparison lies in any prescribed temperature tail
and has log inverse distance at least T/8. No critical exponent for χ
or pointwise spin limit is used.
-/

namespace IsingLattice.Spectral
noncomputable section
open Filter Endpoint Thermal
open scoped Topology

def scale (t : ℝ) := T t ^ ((1:ℝ)/16)

theorem scale_atTop : Tendsto scale (𝓝[>] 0) atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).comp T_atTop

variable {t I R : ℝ}

theorem scale_power (ht : 0 ≤ T t) : scale t ^ 16 = T t := by
  rw [scale,←Real.rpow_mul_natCast ht]
  norm_num

theorem scale_log (hR : 2 ≤ R) : 64 * Real.log R ≤ R^16 := by
  have h0 : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have h : 64 ≤ R^15 := by
    exact le_trans (by norm_num : (64:ℝ) ≤ 2^15)
      (pow_le_pow_left₀ (by norm_num) hR 15)
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_right h h0.le,Real.log_le_sub_one_of_pos h0]

theorem scale_chi :
    ∀ᶠ t in 𝓝[>] 0, 2 ≤ scale t ∧ scale t ^ 16 = T t ∧ scale t ^ 32 ≤ chi (betaC-t) := by
  filter_upwards [eventual_logSize_lower ordered_nonempty,scale_atTop.eventually_ge_atTop 2]
    with t he hr
  have h0 : 0 < scale t := lt_of_lt_of_le (by norm_num) hr
  have hb := sub_pos.mpr he.2.1
  have hc := chi_pos hb.le (summable_of_lt_betaC hb.le (sub_lt_self _ he.1))
  have hp := scale_power (zero_le_one.trans he.2.2.1)
  refine ⟨hr,hp,(Real.log_le_log_iff (by positivity) hc).mp ?_⟩
  rw [Real.log_pow]
  norm_num
  have h := scale_log hr
  rw [hp] at h
  change _ ≤ logSize t
  linarith only [h,he.2.2.2]

theorem entrance_large :
    Tendsto (fun t => chi (betaC-t) / scale t ^ 8) (𝓝[>] 0) atTop := by
  apply tendsto_atTop_mono' _ _ scale_atTop
  filter_upwards [scale_chi] with t ht
  have hR : 1 ≤ scale t := le_trans (by norm_num) ht.1
  have hp : 0 < scale t := zero_lt_one.trans_le hR
  rw [le_div_iff₀ (by positivity),←pow_succ']
  exact (pow_le_pow_right₀ hR (by norm_num : (9:ℕ) ≤ 32)).trans ht.2.2

/-- Every premise P is required on the full comparison interval. -/
theorem entrance (hir : InfraredMajorant betaC I) {P : ℝ → Prop}
    (hP : ∀ᶠ t in 𝓝[>] 0, P t) :
    ∀ᶠ t in 𝓝[>] 0, ∃ α : ℝ, 0 < α ∧ α ≤ betaC-t ∧
      chi α = chi (betaC-t) / scale t ^ 8 ∧
      ∀ b ∈ Set.Icc α (betaC-t), P (betaC-b) ∧ T t ≤ 8*T (betaC-b) := by
  obtain ⟨δ,⟨hδ,hc,_,_⟩,hp⟩ := ((eventual_logSize_lower ordered_nonempty).and
    (eventually_prefix (hP.and (log_size_bound hir)))).exists
  filter_upwards [scale_chi,eventual_logSize_lower ordered_nonempty,
    entrance_large.eventually_ge_atTop (chi (betaC-δ)),
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with t hr he hlo ht
  have h0 : 0 < scale t := lt_of_lt_of_le (by norm_num) hr.1
  have hb := sub_pos.mpr he.2.1
  have hs := summable_of_lt_betaC hb.le (sub_lt_self _ he.1)
  have hχ := chi_pos hb.le hs
  have hbase := sub_pos.mpr hc
  have hbt := sub_le_sub_left ht.le betaC
  have hhi : chi (betaC-t) / scale t ^ 8 ≤ chi (betaC-t) :=
    div_le_self hχ.le (one_le_pow₀ (le_trans (by norm_num) hr.1))
  obtain ⟨α,ha,heq⟩ := intermediate_value_Icc hbt
    ((chi_continuousOn hs).mono (Set.Icc_subset_Icc_left hbase.le))
      (show chi (betaC-t) / scale t ^ 8 ∈ Set.Icc _ _ from ⟨hlo,hhi⟩)
  have ha0 := hbase.trans_le ha.1
  refine ⟨α,ha0,ha.2,heq,?_⟩
  intro b h
  have hb' := ha0.trans_le h.1
  have hc' := h.2.trans_lt (sub_lt_self _ he.1)
  obtain ⟨p,u⟩ := hp (betaC-b) ⟨sub_pos.mpr hc',by linarith only [ha.1,h.1]⟩
  refine ⟨p,?_⟩
  rw [logSize,sub_sub_cancel] at u
  have hx := chi_mono ha0.le h.1 (summable_of_lt_betaC hb'.le hc')
  rw [heq] at hx
  have hy := Real.log_le_log (by positivity) hx
  rw [Real.log_div hχ.ne' (by positivity),Real.log_pow] at hy
  norm_num at hy
  have hz := scale_log hr.1
  rw [hr.2.1] at hz
  have hl := he.2.2.2
  unfold logSize at hl
  linarith only [hl,hy,hz,u,he.2.2.1]

end
end IsingLattice.Spectral
