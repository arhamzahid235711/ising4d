import Ising4D.formal.ThermalLaw

/-!
# Bubble time to temperature in the final susceptibility law

The two inputs below refer to the actual spin bubble and the averaged
disconnection probability. We prove no spatial amplitude or flow estimate
in this module. The qualitative implication and the rate implication have
separate statements, with explicit quantifiers on the rates.
-/

namespace IsingLattice.Thermal
noncomputable section
open Filter
open scoped Topology

variable {f g : ℝ → ℝ} {a b c Q ε δ θ : ℝ}

def B (t : ℝ) : ℝ := infiniteBubble (betaC - t)

def bubbleRatio (t : ℝ) : ℝ := B t / T t

def bubbleQ (t : ℝ) : ℝ := q (betaC-t) * B t ^ ((1 : ℝ)/3)

def amplitude (b Q : ℝ) : ℝ := b ^ ((1 : ℝ)/3) / (8*Q)

/-- An absolute estimate for a scaled observable. For a positive limit
this is equivalent to the corresponding relative estimate. -/
def Rate (f : ℝ → ℝ) (a ε : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] 0, |f t - a| ≤ K * T t ^ (-ε)

theorem amplitude_pos (hb : 0 < b) (hQ : 0 < Q) : 0 < amplitude b Q :=
  div_pos (Real.rpow_pos_of_pos hb _) (by positivity)

theorem amplitude_eq (b Q : ℝ) : amplitude b Q = (8 * (Q / b ^ ((1 : ℝ)/3)))⁻¹ := by
  rw [← mul_div_assoc, inv_div]
  rfl

theorem root_tendsto (hb : 0 < b) (h : Tendsto f (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun t => f t ^ ((1 : ℝ)/3)) (𝓝[>] 0) (𝓝 (b ^ ((1 : ℝ)/3))) := by
  rw [Real.rpow_def_of_pos hb]
  apply (((h.log hb.ne').mul_const ((1 : ℝ)/3)).rexp).congr'
  filter_upwards [h.eventually_const_lt hb] with t ht
  exact (Real.rpow_def_of_pos ht _).symm

theorem scaledQ_identity (hb : 0 < b) (hB : Tendsto bubbleRatio (𝓝[>] 0) (𝓝 b)) :
    (fun t => bubbleQ t / bubbleRatio t ^ ((1 : ℝ)/3)) =ᶠ[𝓝[>] 0] scaledQ := by
  filter_upwards [hB.eventually_const_lt hb, T_atTop.eventually (eventually_gt_atTop 0)]
    with t hR hT
  have h0 : 0 < B t := by
    rw [bubbleRatio] at hR
    exact (div_pos_iff_of_pos_right hT).mp hR
  rw [bubbleRatio, Real.div_rpow h0.le hT.le, bubbleQ, div_div_eq_mul_div, mul_right_comm,
    mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos h0 _).ne']
  rfl

theorem scaledQ_of_bubble (hb : 0 < b) (hB : Tendsto bubbleRatio (𝓝[>] 0) (𝓝 b))
    (hq : Tendsto bubbleQ (𝓝[>] 0) (𝓝 Q)) :
    Tendsto scaledQ (𝓝[>] 0) (𝓝 (Q / b ^ ((1 : ℝ)/3))) :=
  (hq.div (root_tendsto hb hB) (Real.rpow_pos_of_pos hb _).ne').congr' (scaledQ_identity hb hB)

theorem susceptibility_of_bubble (hne : ordered.Nonempty) (hb : 0 < b) (hQ : 0 < Q)
    (hB : Tendsto bubbleRatio (𝓝[>] 0) (𝓝 b)) (hq : Tendsto bubbleQ (𝓝[>] 0) (𝓝 Q)) :
    Tendsto scaledChi (𝓝[>] 0) (𝓝 (amplitude b Q)) := by
  rw [amplitude_eq]
  exact scaledChi_tendsto_of_q hne (div_pos hQ (Real.rpow_pos_of_pos hb _))
    (scaledQ_of_bubble hb hB hq)

theorem mainLaw_of_bubble (hne : ordered.Nonempty) (hb : 0 < b) (hQ : 0 < Q)
    (hB : Tendsto bubbleRatio (𝓝[>] 0) (𝓝 b)) (hq : Tendsto bubbleQ (𝓝[>] 0) (𝓝 Q)) :
    MainLaw :=
  ⟨hne, betaC_pos hne, fun _ hβ hlt => summable_of_lt_betaC hβ hlt,
    amplitude b Q, amplitude_pos hb hQ, susceptibility_of_bubble hne hb hQ hB hq⟩

theorem Rate.tendsto (h : Rate f a ε) (hε : 0 < ε) : Tendsto f (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨K,_,hK⟩ := h
  have ht : Tendsto (fun t => K * T t ^ (-ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (rpow_tendsto_zero hε).const_mul K
  apply Metric.tendsto_nhds.mpr
  intro u hu
  filter_upwards [hK,ht.eventually_lt_const hu] with t hk ht'
  rw [Real.dist_eq]
  exact hk.trans_lt ht'

theorem Rate.weaken (h : Rate f a δ) (hεδ : ε ≤ δ) : Rate f a ε := by
  obtain ⟨K,hK,h⟩ := h
  refine ⟨K,hK,?_⟩
  filter_upwards [h, T_atTop.eventually (eventually_ge_atTop 1)] with t ht hT
  exact ht.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hT (neg_le_neg hεδ)) hK)

theorem Rate.congr (h : Rate f a ε) (he : f =ᶠ[𝓝[>] 0] g) : Rate g a ε := by
  obtain ⟨K,hK,h⟩ := h
  refine ⟨K,hK,?_⟩
  filter_upwards [h,he] with t ht he'
  rwa [← he']

theorem Rate.mul (hf : Rate f a ε) (hg : Rate g b ε) (hε : 0 < ε) :
    Rate (fun t => f t * g t) (a*b) ε := by
  have hsmall := (hf.tendsto hε).sub_const a
  have hsmall' : ∀ᶠ t in 𝓝[>] 0, |f t - a| < 1 :=
    hsmall.abs.eventually_lt_const (by simp)
  obtain ⟨K,hK,hf⟩ := hf
  obtain ⟨L,hL,hg⟩ := hg
  refine ⟨(1+|a|)*L + |b| * K, by positivity, ?_⟩
  filter_upwards [hf,hg,hsmall'] with t ht hu hs
  have hfa : |f t| ≤ 1 + |a| := by
    linarith only [abs_add_le (f t-a) a, hs, show |f t-a+a| = |f t| by rw [sub_add_cancel]]
  rw [show f t * g t - a*b = f t * (g t-b) + b * (f t-a) by ring, add_mul,
    mul_assoc, mul_assoc |b|]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_mul _ _).le.trans (mul_le_mul hfa hu (abs_nonneg _) (by positivity)))
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left ht (abs_nonneg _))))


theorem Rate.inv (h : Rate f a ε) (hε : 0 < ε) (ha : 0 < a) :
    Rate (fun t => (f t)⁻¹) a⁻¹ ε := by
  obtain ⟨K,hK,h⟩ := h
  have ht : Tendsto (fun t => K * T t ^ (-ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (rpow_tendsto_zero hε).const_mul K
  refine ⟨2 / a^2 * K, by positivity, ?_⟩
  filter_upwards [h,ht.eventually_lt_const (half_pos ha)] with t h1 h2
  rw [mul_assoc]
  exact reciprocal_error ha h1 h2.le

theorem Rate.div (hf : Rate f a ε) (hg : Rate g b ε) (hε : 0 < ε) (hb : 0 < b) :
    Rate (fun t => f t / g t) (a/b) ε := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hε hb) hε

theorem cube_root_cube {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ)/3)) ^ (3 : ℕ) = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

theorem cube_root_diff {x : ℝ} (hx : 0 < x) (hb : 0 < b) :
    |x ^ ((1 : ℝ)/3) - b ^ ((1 : ℝ)/3)| * (b ^ ((1 : ℝ)/3)) ^ (2 : ℕ) ≤ |x-b| := by
  let u := x ^ ((1 : ℝ)/3)
  let v := b ^ ((1 : ℝ)/3)
  have hu : 0 < u := Real.rpow_pos_of_pos hx _
  have hv : 0 < v := Real.rpow_pos_of_pos hb _
  have h : x-b = (u-v) * (u^2 + u*v + v^2) := by
    calc
      _ = u^3-v^3 := congrArg₂ (· - ·) (cube_root_cube hx.le).symm (cube_root_cube hb.le).symm
      _ = _ := by ring
  rw [h, abs_mul, abs_of_nonneg (show 0 ≤ u^2 + u*v + v^2 by positivity)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (abs_nonneg _)

theorem Rate.cube_root (h : Rate f b ε) (hε : 0 < ε) (hb : 0 < b) :
    Rate (fun t => f t ^ ((1 : ℝ)/3)) (b ^ ((1 : ℝ)/3)) ε := by
  have ht := (h.tendsto hε).eventually_const_lt hb
  obtain ⟨K,hK,h⟩ := h
  have hv := Real.rpow_pos_of_pos hb ((1 : ℝ)/3)
  refine ⟨K / (b ^ ((1 : ℝ)/3)) ^ (2 : ℕ), by positivity, ?_⟩
  filter_upwards [h,ht] with t hh hx
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hv _)]
  exact (cube_root_diff hx hb).trans hh

/-- A flow error quantified in powers of the actual bubble. -/
def BubbleRate (Q δ : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] 0, |bubbleQ t - Q| ≤ K * B t ^ (-δ)

theorem bubbleRate_to_rate (hb : 0 < b) (hδ : 0 < δ)
    (hB : Tendsto bubbleRatio (𝓝[>] 0) (𝓝 b)) (hq : BubbleRate Q δ) :
    Rate bubbleQ Q δ := by
  obtain ⟨K,hK,hq⟩ := hq
  have hb2 := half_pos hb
  refine ⟨K * (b/2) ^ (-δ), by positivity, ?_⟩
  filter_upwards [hq, hB.eventually_const_lt (half_lt_self hb),
    T_atTop.eventually (eventually_gt_atTop 0)] with t hqt hbt ht
  have hle := (lt_div_iff₀ ht).mp hbt
  have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos hb2 ht) hle.le (neg_nonpos.mpr hδ.le)
  rw [Real.mul_rpow hb2.le ht.le] at hpow
  rw [mul_assoc]
  exact hqt.trans (mul_le_mul_of_nonneg_left hpow hK)

theorem scaledQ_rate_of_bubble (hb : 0 < b) (hδ : 0 < δ) (hθ : 0 < θ)
    (hε : 0 < ε) (hεδ : ε ≤ δ) (hεθ : ε ≤ θ)
    (hB : Rate bubbleRatio b θ) (hq : BubbleRate Q δ) :
    Rate scaledQ (Q / b ^ ((1 : ℝ)/3)) ε := by
  have ht := hB.tendsto hθ
  have h1 := (bubbleRate_to_rate hb hδ ht hq).weaken hεδ
  have h2 := (hB.weaken hεθ).cube_root hε hb
  exact (h1.div h2 hε (Real.rpow_pos_of_pos hb _)).congr (scaledQ_identity hb ht)

/-- The derivative and susceptibility rates, retaining the least of
the bubble exponent, the flow exponent and one. -/
theorem thermal_rates_of_bubble (hne : ordered.Nonempty) (hb : 0 < b) (hQ : 0 < Q)
    (hδ : 0 < δ) (hθ : 0 < θ) (hB : Rate bubbleRatio b θ) (hq : BubbleRate Q δ) :
    Rate (fun t => deriv thermalInverse t * T t ^ ((1 : ℝ)/3))
      (amplitude b Q)⁻¹ (min δ (min θ 1)) ∧
    Rate scaledChi (amplitude b Q) (min δ (min θ 1)) := by
  let r := min δ (min θ 1)
  have hr : 0 < r := lt_min hδ (lt_min hθ zero_lt_one)
  have hrθ : r ≤ θ := (min_le_right _ _).trans (min_le_left _ _)
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have ha := div_pos hQ (Real.rpow_pos_of_pos hb ((1 : ℝ)/3))
  obtain ⟨K,hK,hq'⟩ := scaledQ_rate_of_bubble hb hδ hθ hr (min_le_left _ _) hrθ hB hq
  rw [amplitude_eq, inv_inv]
  constructor
  · refine ⟨8*K, by positivity, ?_⟩
    filter_upwards [hq', critical_derivative_eventually hne] with t ht hd
    rw [hd.deriv, mul_assoc, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (by norm_num)
  · exact ⟨_, by positivity, scaledChi_rate_of_q hne ha hK hr hr1 hq'⟩

end
end IsingLattice.Thermal
