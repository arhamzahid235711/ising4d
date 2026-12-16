import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrating an inverse logarithmic derivative

Compare the primitive directly with t log(1/t)^(−1/3). The derivative
of this comparison function has an explicit relative correction
1/(3 log(1/t)). This gives a quantitative bound by monotonicity on
half-open intervals without assigning a value at zero.
-/

namespace IsingLattice.Thermal
noncomputable section
open Filter
open scoped Topology

variable {f d : ℝ → ℝ} {s t c H K ε : ℝ}

theorem nonneg_of_slope (ht : 0 < t) (h0 : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hd : ∀ s ∈ Set.Ioc 0 t, HasDerivAt f (d s) s)
    (hn : ∀ s ∈ Set.Ioc 0 t, 0 ≤ d s) : 0 ≤ f t := by
  have hm : MonotoneOn f (Set.Ioc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x (interior_subset hx)).deriv]
      exact hn x (interior_subset hx)
  apply le_of_tendsto h0
  filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with s hs hst
  exact hm ⟨hs,hst.le⟩ ⟨ht,le_rfl⟩ hst.le

theorem primitive_bound {w v : ℝ → ℝ} (ht : 0 < t)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 0)) (hw : Tendsto w (𝓝[>] 0) (𝓝 0))
    (hd : ∀ s ∈ Set.Ioc 0 t, HasDerivAt f (d s) s)
    (hv : ∀ s ∈ Set.Ioc 0 t, HasDerivAt w (v s) s)
    (he : ∀ s ∈ Set.Ioc 0 t, |d s - c * v s| ≤ H * v s) :
    |f t - c * w t| ≤ H * w t := by
  apply abs_le.mpr
  constructor
  · have h0 : Tendsto (fun s => f s - (c-H) * w s) (𝓝[>] 0) (𝓝 0) := by
      simpa using hf.sub (hw.const_mul (c-H))
    have h := nonneg_of_slope ht h0 (d := fun s => d s - (c-H) * v s)
      (fun s hs => (hd s hs).sub ((hv s hs).const_mul _))
      (fun s hs => by dsimp only; linarith only [(abs_le.mp (he s hs)).1])
    linarith only [h]
  · have h0 : Tendsto (fun s => (c+H) * w s - f s) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hw.const_mul (c+H)).sub hf
    have h := nonneg_of_slope ht h0 (d := fun s => (c+H) * v s - d s)
      (fun s hs => ((hv s hs).const_mul _).sub (hd s hs))
      (fun s hs => by dsimp only; linarith only [(abs_le.mp (he s hs)).2])
    linarith only [h]

def T (t : ℝ) : ℝ := Real.log (1/t)

def profile (t : ℝ) : ℝ := t * (T t) ^ (-(1 : ℝ)/3)

def slope (t : ℝ) : ℝ := (T t) ^ (-(1 : ℝ)/3) * (1 + (1/3) * (T t)⁻¹)

theorem T_atTop : Tendsto T (𝓝[>] 0) atTop := by
  unfold T
  simpa only [T, one_div, Function.comp_def] using
    Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))

theorem T_antitone (hs : 0 < s) (hst : s ≤ t) : T t ≤ T s := by
  unfold T
  rw [one_div, one_div, Real.log_inv, Real.log_inv]
  exact neg_le_neg (Real.log_le_log hs hst)

theorem T_hasDerivAt (ht : 0 < t) : HasDerivAt T (-(t⁻¹)) t := by
  have he : T = fun u => -Real.log u := by funext u; rw [T, one_div, Real.log_inv]
  rw [he]
  exact (Real.hasDerivAt_log ht.ne').neg

theorem rpow_tendsto_zero (he : 0 < ε) :
    Tendsto (fun t => T t ^ (-ε)) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_rpow_neg_atTop he).comp T_atTop

theorem profile_tendsto_zero : Tendsto profile (𝓝[>] 0) (𝓝 0) := by
  have hi : Tendsto (fun t => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  unfold profile
  simpa only [profile, neg_div, mul_zero] using
    hi.mul (rpow_tendsto_zero (show (0 : ℝ) < 1/3 by norm_num))

theorem profile_pos (ht : 0 < t) (hT : 0 < T t) : 0 < profile t :=
  mul_pos ht (Real.rpow_pos_of_pos hT _)

theorem profile_hasDerivAt (ht : 0 < t) (hT : 0 < T t) : HasDerivAt profile (slope t) t := by
  have hd := ((((T_hasDerivAt ht).log hT.ne').mul_const (-(1 : ℝ)/3)).exp)
  have hp := (hasDerivAt_id' t).mul hd
  have he : profile =ᶠ[𝓝 t]
      (fun u => u * Real.exp (Real.log (T u) * (-(1 : ℝ)/3))) := by
    filter_upwards [((T_hasDerivAt ht).continuousAt.tendsto.eventually_const_lt hT)] with u hu
    rw [profile, Real.rpow_def_of_pos hu]
  apply (hp.congr_of_eventuallyEq he).congr_deriv
  rw [slope, Real.rpow_def_of_pos hT]
  field_simp
  ring


def error (d : ℝ → ℝ) (c t : ℝ) : ℝ :=
  |d t * T t ^ ((1 : ℝ)/3) - c| + (c/3) * (T t)⁻¹

theorem slope_nonneg (hT : 0 < T t) : 0 ≤ slope t := by
  have := Real.rpow_pos_of_pos hT (-(1 : ℝ)/3)
  unfold slope
  positivity

theorem slope_bound (d : ℝ → ℝ) (hc : 0 ≤ c) (hT : 0 < T t) :
    |d t - c * slope t| ≤ error d c t * slope t := by
  let a := (T t) ^ (-(1 : ℝ)/3)
  let b := (T t) ^ ((1 : ℝ)/3)
  let h := c / 3 * (T t)⁻¹
  have ha : 0 < a := Real.rpow_pos_of_pos hT _
  have hh : 0 ≤ h := by unfold h; positivity
  have hb : b * a = 1 := by
    unfold a b
    rw [neg_div, Real.rpow_neg hT.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hT _).ne']
  have he : d t - c * slope t = (d t * b - c - h) * a := by
    rw [sub_mul, sub_mul, mul_assoc, hb, mul_one]
    unfold h a slope
    ring
  have hv : a ≤ slope t := by
    apply le_mul_of_one_le_right ha.le
    exact le_add_of_nonneg_right (by positivity)
  rw [he, abs_mul, abs_of_pos ha]
  refine mul_le_mul ?_ hv ha.le (add_nonneg (abs_nonneg _) hh)
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg hh]; exact le_rfl)

theorem scaled_bound (hc : 0 ≤ c) (ht : 0 < t) (hT : 0 < T t)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hd : ∀ s ∈ Set.Ioc 0 t, HasDerivAt f (d s) s)
    (he : ∀ s ∈ Set.Ioc 0 t, error d c s ≤ H) :
    |f t / profile t - c| ≤ H := by
  have hp := profile_pos ht hT
  have hT' (s) (hs : s ∈ Set.Ioc 0 t) := hT.trans_le (T_antitone hs.1 hs.2)
  rw [show f t / profile t - c = (f t - c * profile t) / profile t by field_simp; ring,
    abs_div, abs_of_pos hp, div_le_iff₀ hp]
  apply primitive_bound ht hf profile_tendsto_zero hd
    (fun s hs => profile_hasDerivAt hs.1 (hT' s hs))
  intro s hs
  exact (slope_bound d hc (hT' s hs)).trans
    (mul_le_mul_of_nonneg_right (he s hs) (slope_nonneg (hT' s hs)))

theorem eventually_prefix {P : ℝ → Prop} (h : ∀ᶠ s in 𝓝[>] 0, P s) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s ∈ Set.Ioc 0 t, P s := by
  obtain ⟨δ,hδ,hP⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp h
  filter_upwards [(eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with t ht s hs
  exact hP ⟨hs.1,hs.2.trans_lt ht⟩

/-- Qualitative implication, requiring no rate of convergence. -/
theorem scaled_tendsto (hc : 0 ≤ c) (hf : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hd : ∀ᶠ s in 𝓝[>] 0, HasDerivAt f (d s) s)
    (h : Tendsto (fun t => d t * T t ^ ((1 : ℝ)/3)) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun t => f t / profile t) (𝓝[>] 0) (𝓝 c) := by
  have he : Tendsto (error d c) (𝓝[>] 0) (𝓝 0) := by
    have hi := (tendsto_inv_atTop_zero.comp T_atTop).const_mul (c/3)
    unfold error
    simpa only [Function.comp_def, sub_self, abs_zero, mul_zero, add_zero] using
      (h.sub_const c).abs.add hi
  apply Metric.tendsto_nhds.mpr
  intro a ha
  have he' := eventually_prefix (he.eventually_lt_const (half_pos ha))
  filter_upwards [eventually_mem_nhdsWithin, T_atTop.eventually (eventually_gt_atTop 0),
    eventually_prefix hd, he'] with t ht hT hdt het
  rw [Real.dist_eq]
  exact (scaled_bound hc ht hT hf hdt (fun s hs => (het s hs).le)).trans_lt (half_lt_self ha)


theorem error_le_rate (hc : 0 ≤ c) (hε : ε ≤ 1) (hT : 1 ≤ T t)
    (h : |d t * T t ^ ((1 : ℝ)/3) - c| ≤ K * T t ^ (-ε)) :
    error d c t ≤ (K+c/3) * T t ^ (-ε) := by
  have hinv : (T t)⁻¹ ≤ T t ^ (-ε) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hT (neg_le_neg hε)
  rw [add_mul]
  exact add_le_add h (mul_le_mul_of_nonneg_left hinv (by positivity))

/-- The same exponent is retained up to exponent one, where the
logarithmic correction to the profile derivative enters. -/
theorem scaled_rate (hc : 0 ≤ c) (hK : 0 ≤ K) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hd : ∀ᶠ s in 𝓝[>] 0, HasDerivAt f (d s) s)
    (h : ∀ᶠ s in 𝓝[>] 0, |d s * T s ^ ((1 : ℝ)/3) - c| ≤ K * T s ^ (-ε)) :
    ∀ᶠ t in 𝓝[>] 0, |f t / profile t - c| ≤ (K+c/3) * T t ^ (-ε) := by
  filter_upwards [eventually_mem_nhdsWithin, T_atTop.eventually (eventually_ge_atTop 1),
    eventually_prefix hd, eventually_prefix h] with t ht hT hdt h'
  have ht0 := zero_lt_one.trans_le hT
  refine scaled_bound hc ht ht0 hf hdt ?_
  intro s hs
  have hst := T_antitone hs.1 hs.2
  exact (error_le_rate hc hε1 (hT.trans hst) (h' s hs)).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ht0 hst (neg_nonpos.mpr hε.le)) (by positivity))

theorem reciprocal_error {x : ℝ} (hc : 0 < c) (h : |x-c| ≤ H) (hH : H ≤ c/2) :
    |x⁻¹ - c⁻¹| ≤ 2 / c^2 * H := by
  have hx : c/2 ≤ x := by linarith only [(abs_le.mp h).1, hH]
  have hx0 := (half_pos hc).trans_le hx
  have hH0 := (abs_nonneg _).trans h
  rw [show x⁻¹ - c⁻¹ = (c-x)/(x*c) by field_simp, abs_div,
    abs_of_pos (mul_pos hx0 hc), abs_sub_comm, div_le_iff₀ (mul_pos hx0 hc)]
  refine h.trans ?_
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx hc.le) hH0
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc _)]
  nlinarith only [hm]

theorem inverse_scaled_rate (hc : 0 < c) (hK : 0 ≤ K) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hd : ∀ᶠ s in 𝓝[>] 0, HasDerivAt f (d s) s)
    (h : ∀ᶠ s in 𝓝[>] 0, |d s * T s ^ ((1 : ℝ)/3) - c| ≤ K * T s ^ (-ε)) :
    ∀ᶠ t in 𝓝[>] 0, |(f t / profile t)⁻¹ - c⁻¹| ≤
      (2 / c^2 * (K+c/3)) * T t ^ (-ε) := by
  have ht : Tendsto (fun t => (K+c/3) * T t ^ (-ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (rpow_tendsto_zero hε).const_mul (K+c/3)
  filter_upwards [scaled_rate hc.le hK hε hε1 hf hd h,
    ht.eventually_lt_const (half_pos hc)] with t ht' hsmall
  rw [mul_assoc]
  exact reciprocal_error hc ht' hsmall.le

end
end IsingLattice.Thermal
