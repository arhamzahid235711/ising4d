import Ising4D.formal.SpinAxial
import Ising4D.formal.CollarScale

/-!
# A uniform softened-temperature length bound from the axial input

The estimate on the full susceptibility is already available from
the critical infrared bound. No rate for disconnection other than
the Aizenman–Graham inequality is used. All constants are chosen
before taking the temperature to criticality.
-/

namespace IsingLattice.Thermal
noncomputable section
open Real Filter
open scoped Topology

variable {A b : ℝ} {n₀ : ℕ}

theorem near_critical_interval :
    ∀ᶠ t in 𝓝[>] 0, betaC - t ∈ Set.Icc (betaC/2) betaC := by
  filter_upwards [eventually_mem_nhdsWithin, (eventually_lt_nhds
    (half_pos critical_point_bounds.1)).filter_mono nhdsWithin_le_nhds] with t h₁ h₂
  exact ⟨by linarith, sub_le_self _ (show 0 < t from h₁).le⟩

/-- Every dyadic index below the sharp threshold is at most of order T.
No restriction on an unknown logarithmic exponent is used. -/
theorem index_bound {K X T : ℝ} {i : ℕ} (hK : 0 < K) (hX : 0 < X) (hT : 1 ≤ T)
    (hk : log K ≤ T) (hx : log X ≤ 2 * T)
    (hi : ((2:ℝ)^i)^2 ≤ K * X * ((i : ℝ)+1)) :
    (i : ℝ) + 1 ≤ (3 / log 2 + 1) * T := by
  have h₁ : (i : ℝ) + 1 ≤ (2:ℝ)^i := by
    exact_mod_cast (Nat.lt_two_pow_self (n := i))
  have hp : 0 < (2:ℝ)^i := by positivity
  have hu : (2:ℝ)^i ≤ K * X := by
    apply le_of_mul_le_mul_right _ hp
    rw [← sq]
    exact hi.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  have h := log_le_log hp hu
  rw [log_pow, log_mul hK.ne' hX.ne'] at h
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have hv : (i : ℝ) ≤ 3 / log 2 * T := by
    rw [div_mul_eq_mul_div,le_div_iff₀ h₂]
    linarith only [h,hk,hx]
  linarith only [hT,hv]

theorem envelope_prebound (hm : NearAxial) (hb : 0 < b) (hdp : SharpAxial n₀ b)
    (hIR : InfraredMajorant betaC A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ t in 𝓝[>] 0, ∀ i : ℕ,
      ¬ AtSharpScale (betaC-t) (4*scale i) → (2:ℝ)^i * √t ≤ C * T t := by
  let c := hardyConstant b (initialAxis n₀)
  have hc : 0 < c := hardyConstant_pos hb (initialAxis_pos _)
  have hA := zero_lt_one.trans_le (hIR.one_le critical_point_bounds.1.le)
  let K := 64 * A / c
  have hK : 0 < K := by unfold K; positivity
  let L := 3 / log 2 + 1
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  have hL : 0 < L := by unfold L; positivity
  have hB := coarse_budget hIR
  let C := 1 + √(K * (8 * bubbleBudget A) * L)
  have hC : 1 ≤ C := by unfold C; simp
  refine ⟨C,hC,?_⟩
  filter_upwards [near_critical_interval,eventual_logSize_lower ordered_nonempty,
    log_size_bound hIR, coarse_upper hIR, T_atTop.eventually (eventually_ge_atTop (log K))]
      with t htβ ht hlog hcost hk i hi
  have hβ := sub_nonneg.mpr ht.2.1.le
  have hs := summable_of_lt_betaC hβ (sub_lt_self _ ht.1)
  have hχ := chi_pos hβ hs
  have hu : ((2:ℝ)^i)^2 ≤ K * chi (betaC-t) * ((i:ℝ)+1) := by
    have hp := pre_exit_lower hm hdp hIR htβ hs i hi
    change c * _ ≤ _ at hp
    rw [show K * chi (betaC-t) * ((i:ℝ)+1) =
      (64 * chi (betaC-t) * (((i:ℝ)+1) * A)) / c by unfold K; ring,
      le_div_iff₀ hc, mul_comm]
    exact hp
  have hl : (i:ℝ)+1 ≤ L * T t := index_bound hK hχ ht.2.2.1 hk hlog hu
  have h₀ := ht.1
  have hT : 0 < T t := zero_lt_one.trans_le ht.2.2.1
  have hg : 0 < C := zero_lt_one.trans_le hC
  apply le_of_sq_le_sq _ (by positivity)
  have hv : K * (8 * bubbleBudget A) * L ≤ C^2 := by
    have hp : 0 ≤ K * (8 * bubbleBudget A) * L := by positivity
    exact (sq_sqrt hp).symm.le.trans
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) 2)
  rw [mul_pow,sq_sqrt ht.1.le,mul_pow]
  calc
    _ ≤ K * (t * chi (betaC-t)) * ((i:ℝ)+1) := by
      exact (mul_le_mul_of_nonneg_right hu ht.1.le).trans_eq (by ring)
    _ ≤ K * (8 * bubbleBudget A * T t) * (L * T t) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hcost.1 hK.le) hl (by positivity) (by positivity)
    _ = K * (8 * bubbleBudget A) * L * T t ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hv (sq_nonneg _)

/-- At least one sharp-length witness S exists on the required scale. -/
theorem envelope_witness (hm : NearAxial) (hb : 0 < b) (hdp : SharpAxial n₀ b)
    (hIR : InfraredMajorant betaC A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] 0, ∃ k : ℕ,
       AtSharpScale (betaC-t) k ∧ (2*(k:ℝ)+1) * √t ≤ C * T t := by
  obtain ⟨C,hC,hu⟩ := envelope_prebound hm hb hdp hIR
  have hp := zero_lt_one.trans_le hC
  refine ⟨129*C,by positivity,?_⟩
  filter_upwards [hu,eventual_logSize_lower ordered_nonempty,
    (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with t hh ht ht1
  have hs : 0 < √t := sqrt_pos.mpr ht.1
  have hs₁ : √t ≤ 1 := sqrt_le_iff.mpr ⟨zero_le_one, by simpa using ht1.le⟩
  have hm₁ : 1 ≤ C * T t := one_le_mul_of_one_le_of_one_le hC ht.2.2.1
  have hx : 1 ≤ C * T t / √t := (le_div_iff₀ hs).mpr (by rw [one_mul]; exact hs₁.trans hm₁)
  obtain ⟨n,h₁,h₂⟩ := exists_nat_pow_near hx (by norm_num : (1:ℝ) < 2)
  refine ⟨4*scale (n+1),?_,?_⟩
  · by_contra hn
    exact not_lt_of_ge (hh (n+1) hn) ((div_lt_iff₀ hs).mp h₂)
  · unfold scale
    push_cast
    rw [pow_succ]
    linarith only [((le_div_iff₀ hs).mp h₁),hs₁,hm₁]

theorem sharp_envelope (hm : NearAxial) (hb : 0 < b) (hdp : SharpAxial n₀ b)
    (hIR : InfraredMajorant betaC A) :
    ∃ C : ℝ, SharpEnvelope betaC C 2 (log 2) := by
  obtain ⟨C,hC,hw⟩ := envelope_witness hm hb hdp hIR
  obtain ⟨δ,hδ,hd⟩ := (nhdsGT_basis (0:ℝ)).mem_iff.mp
    (hw.and (eventual_logSize_lower ordered_nonempty))
  refine ⟨C,critical_point_bounds.1,hC.le,by norm_num,log_pos (by norm_num),
    δ/2,half_pos hδ,?_⟩
  intro t ht htδ
  obtain ⟨⟨k,⟨S,hS⟩,hk⟩,_,hc,_⟩ := hd (show t ∈ Set.Ioo (0:ℝ) δ from ⟨ht,by linarith⟩)
  exact ⟨2*(k:ℝ)+1,by positivity,hk,fun v _ => hS.exponential (sub_nonneg.mpr hc.le) v⟩

end
end IsingLattice.Thermal
