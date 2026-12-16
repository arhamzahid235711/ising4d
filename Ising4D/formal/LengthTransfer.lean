import Ising4D.formal.MomentDrift
import Ising4D.formal.BubbleTransfer

/-!
# Conditional transfer to the second-moment correlation length

The final statement isolates three analytic rate hypotheses, one
in bubble time and two in temperature. Each is a statement about
the lattice functions, with both constants and exponents explicit.
-/

namespace IsingLattice
noncomputable section
open Filter Thermal
open scoped Topology

def secondMomentLength (β : ℝ) : ℝ := Real.sqrt (lengthSq β)

def scaledLength (t : ℝ) : ℝ :=
  secondMomentLength (betaC-t) * t ^ ((1 : ℝ)/2) * T t ^ (-(1 : ℝ)/6)

theorem scaledLength_eq (i : Fin 4) {t : ℝ} (ht : 0 < t) (htc : t < betaC)
    (hT : 0 < T t) : scaledLength t = Real.sqrt (spatialD i (betaC-t) * scaledChi t / 2) := by
  have hβ := sub_nonneg.mpr htc.le
  have hs := summable_of_lt_betaC hβ (sub_lt_self _ ht)
  have hp : Real.sqrt (profile t) = t ^ ((1 : ℝ)/2) * T t ^ (-(1 : ℝ)/6) := by
    rw [profile, Real.sqrt_mul ht.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hT.le]
    norm_num
  rw [scaledLength, mul_assoc, ← hp, secondMomentLength,
    ← Real.sqrt_mul' _ (profile_pos ht hT).le, lengthSq_eq hβ hs i, scaledChi]
  congr 1
  ring

namespace Thermal

variable {f : ℝ → ℝ} {a b Q D ε δ θ ι : ℝ}

theorem Rate.constant (a ε : ℝ) : Rate (fun _ => a) a ε :=
  ⟨0, le_rfl, Eventually.of_forall fun _ => by simp⟩

theorem sqrt_diff {x : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) :
    |Real.sqrt x - Real.sqrt a| * Real.sqrt a ≤ |x-a| := by
  have he : x-a = (Real.sqrt x - Real.sqrt a) * (Real.sqrt x + Real.sqrt a) := by
    rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hx, Real.sq_sqrt ha]
  rw [he, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (abs_nonneg _)

theorem Rate.sqrt (h : Rate f a ε) (hε : 0 < ε) (ha : 0 < a) :
    Rate (fun t => Real.sqrt (f t)) (Real.sqrt a) ε := by
  have ht := (h.tendsto hε).eventually_const_lt ha
  obtain ⟨K,hK,h⟩ := h
  refine ⟨K / Real.sqrt a, by positivity, ?_⟩
  filter_upwards [h,ht] with t hh hx
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos_of_pos ha)]
  exact (sqrt_diff hx.le ha.le).trans hh

theorem length_tendsto (hne : ordered.Nonempty) (i : Fin 4)
    (hD : Tendsto (fun t => spatialD i (betaC-t)) (𝓝[>] 0) (𝓝 D))
    (hχ : Tendsto scaledChi (𝓝[>] 0) (𝓝 a)) :
    Tendsto scaledLength (𝓝[>] 0) (𝓝 (Real.sqrt (D*a/2))) := by
  apply (((hD.mul hχ).div_const 2).sqrt).congr'
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_lt_nhds (betaC_pos hne)).filter_mono nhdsWithin_le_nhds,
    T_atTop.eventually (eventually_gt_atTop 0)] with t ht htc hT
  exact (scaledLength_eq i ht htc hT).symm

theorem length_rate (hne : ordered.Nonempty) (i : Fin 4) (hD : 0 < D) (ha : 0 < a)
    (hε : 0 < ε) (hd : Rate (fun t => spatialD i (betaC-t)) D ε) (hχ : Rate scaledChi a ε) :
    Rate scaledLength (Real.sqrt (D*a/2)) ε := by
  have h := ((hd.mul hχ hε).div (Rate.constant 2 ε) hε (by norm_num)).sqrt hε
    (by positivity)
  apply h.congr
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_lt_nhds (betaC_pos hne)).filter_mono nhdsWithin_le_nhds,
    T_atTop.eventually (eventually_gt_atTop 0)] with t ht htc hT
  exact (scaledLength_eq i ht htc hT).symm

/-- Conditional form of all three estimates in the thermal theorem.
The limiting constants b, Q and D and their three rates are inputs.
The common exponent is the minimum of the three exponents and one. -/
theorem quantitative_main_of_rates (hne : ordered.Nonempty) (i : Fin 4)
    (hb : 0 < b) (hQ : 0 < Q) (hD : 0 < D)
    (hδ : 0 < δ) (hθ : 0 < θ) (hι : 0 < ι)
    (hB : Rate bubbleRatio b θ) (hq : BubbleRate Q δ)
    (hd : Rate (fun t => spatialD i (betaC-t)) D ι) :
    let A := amplitude b Q
    let r := min ι (min δ (min θ 1))
    MainLaw ∧ 0 < A ∧ 0 < r ∧
      Rate (fun t => deriv thermalInverse t * T t ^ ((1 : ℝ)/3)) A⁻¹ r ∧
      Rate scaledChi A r ∧ Rate scaledLength (Real.sqrt (D*A/2)) r := by
  let r := min ι (min δ (min θ 1))
  have hr : 0 < r := lt_min hι (lt_min hδ (lt_min hθ zero_lt_one))
  have ha := amplitude_pos hb hQ
  obtain ⟨hF,hχ⟩ := thermal_rates_of_bubble hne hb hQ hδ hθ hB hq
  have hχ' := hχ.weaken (min_le_right ι _)
  have hmain : MainLaw := ⟨hne, betaC_pos hne, fun _ hβ hlt => summable_of_lt_betaC hβ hlt,
    amplitude b Q, ha, hχ'.tendsto hr⟩
  exact ⟨hmain, ha, hr, hF.weaken (min_le_right ι _), hχ',
    length_rate hne i hD ha hr (hd.weaken (min_le_left _ _)) hχ'⟩

end Thermal
end
end IsingLattice
