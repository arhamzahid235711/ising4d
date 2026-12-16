import Ising4D.formal.BubbleClip

/-!
# Integrating the bubble slope

The time variable is log χ. A rate for the product-law cubic average
and one clipped endpoint comparison yield a rate for B/T. The clock
comparison uses only the rough infrared and Aizenman–Graham bounds.
-/

namespace IsingLattice
noncomputable section
open Filter Thermal
open scoped Topology

theorem Thermal.Rate.add {f g : ℝ → ℝ} {a b δ : ℝ}
    (hf : Rate f a δ) (hg : Rate g b δ) :
    Rate (fun t => f t + g t) (a+b) δ := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨K,hK,h'⟩ := hg
  refine ⟨C+K,add_nonneg hC hK,?_⟩
  filter_upwards [h,h'] with t ht hu
  rw [show f t + g t - (a+b) = (f t-a) + (g t-b) by ring,add_mul]
  exact (abs_add_le _ _).trans (add_le_add ht hu)

namespace Spectral
variable {I b t K δ : ℝ}

theorem log_clock_bound (hir : InfraredMajorant betaC I) :
    Rate (fun t => logSize t / T t) 1 (1/2) := by
  let c := 8 * bubbleBudget I
  let H := |Real.log c| + |Real.log 8| + 2
  have hp := coarse_budget hir
  have hc : 0 < c := by positivity
  have hh : 0 ≤ H := by positivity
  refine ⟨H,hh,?_⟩
  filter_upwards [eventual_logSize_lower ordered_nonempty,coarse_upper hir] with t ht hu
  obtain ⟨ht,htc,hT,_⟩ := ht
  have hT0 := zero_lt_one.trans_le hT
  have hb := sub_nonneg.mpr htc.le
  have hχ := chi_pos hb (summable_of_lt_betaC hb (sub_lt_self _ ht))
  have hupper : logSize t - T t ≤ Real.log c + Real.log (T t) := by
    have h := Real.log_le_log (mul_pos ht hχ) hu.1
    rw [Real.log_mul ht.ne' hχ.ne',Real.log_mul hc.ne' hT0.ne'] at h
    have heq : T t = -Real.log t := by rw [T,one_div,Real.log_inv]
    rw [logSize,heq,sub_neg_eq_add,add_comm]
    rwa [←heq]
  have hlower := logSize_lower ht htc
  let r := T t ^ ((1:ℝ)/2)
  have hr : 1 ≤ r := Real.one_le_rpow hT (by norm_num)
  have hlog : Real.log (T t) ≤ 2*r := by
    have hl := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hr)
    rw [show Real.log r = 1/2 * Real.log (T t) from Real.log_rpow hT0 _] at hl
    linarith only [hl]
  have h₁ := le_mul_of_one_le_right (abs_nonneg (Real.log c)) hr
  have h₂ := le_mul_of_one_le_right (abs_nonneg (Real.log 8)) hr
  have h : |logSize t-T t| ≤ H*r := by
    unfold H
    have hc' := (le_abs_self _).trans h₁
    have h8 := (le_abs_self _).trans h₂
    have hn := abs_nonneg (Real.log 8)
    have hn' := abs_nonneg (Real.log c)
    exact abs_le.mpr ⟨by linarith only [hlower,h8,hn',h₁,hr],
      by linarith only [hupper,hlog,hc',hn,h₂]⟩
  rw [div_sub_one hT0.ne',abs_div,abs_of_pos hT0,div_le_iff₀ hT0]
  refine h.trans_eq ?_
  rw [mul_assoc,← Real.rpow_add_one hT0.ne',show -((1:ℝ)/2)+1 = 1/2 by norm_num]

/-- Bounding both outward derivatives on a left neighbourhood gives
a constant of integration independent of the lower endpoint. -/
theorem outward_center {f h u v : ℝ → ℝ}
    (hd : ∀ᶠ t in 𝓝[>] 0, 0 ≤ h t ∧ HasDerivAt f (u t) t ∧
      HasDerivAt h (v t) t ∧ |u t| ≤ -v t) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ t in 𝓝[>] 0, |f t| ≤ c + h t := by
  obtain ⟨r,hr,hδ⟩ := (nhdsGT_basis (0:ℝ)).mem_iff.mp hd
  let J := Set.Ioo 0 r
  have hh (t) (ht : t ∈ J) : 0 ≤ h t ∧ HasDerivAt f (u t) t ∧
      HasDerivAt h (v t) t ∧ |u t| ≤ -v t := hδ ht
  have hu : MonotoneOn (fun t => f t-h t) J := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    · exact fun t ht => ((hh t ht).2.1.sub (hh t ht).2.2.1).continuousAt.continuousWithinAt
    · intro t ht
      have ht' := interior_subset ht
      exact ((hh t ht').2.1.sub (hh t ht').2.2.1).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := hh t (interior_subset ht)
      rw [(ht'.2.1.sub ht'.2.2.1).deriv]
      linarith only [(abs_le.mp ht'.2.2.2).1]
  have hl : AntitoneOn (fun t => f t+h t) J := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
    · exact fun t ht => ((hh t ht).2.1.add (hh t ht).2.2.1).continuousAt.continuousWithinAt
    · intro t ht
      have ht' := interior_subset ht
      exact ((hh t ht').2.1.add (hh t ht').2.2.1).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := hh t (interior_subset ht)
      rw [(ht'.2.1.add ht'.2.2.1).deriv]
      linarith only [(abs_le.mp ht'.2.2.2).2]
  obtain ⟨a,ha⟩ := Set.nonempty_Ioo.mpr hr
  refine ⟨|f a|,abs_nonneg _,(nhdsGT_basis (0:ℝ)).mem_iff.mpr ⟨a,ha.1,?_⟩⟩
  intro t ht
  have ht' : t ∈ J := ⟨ht.1,ht.2.trans ha.2⟩
  have h₁ : f t-h t ≤ f a-h a := hu ht' ha ht.2.le
  have h₂ : f a+h a ≤ f t+h t := hl ht' ha ht.2.le
  change |f t| ≤ |f a|+h t
  exact abs_le.mpr ⟨by linarith only [h₂,(hh a ha).1,neg_le_abs (f a)],
    by linarith only [h₁,(hh a ha).1,le_abs_self (f a)]⟩

def primitive (K δ t : ℝ) := K/(1-δ) * logSize t ^ (1-δ)

theorem primitive_derivative (K : ℝ) (hδ : δ < 1) (ht : 0 < t) (hc : t < betaC)
    (hl : 0 < logSize t) :
    HasDerivAt (primitive K δ) (-speed t * (K * logSize t ^ (-δ))) t := by
  have h0 := sub_pos.mpr hδ
  have h1 := logSize_hasDerivAt ht hc
  have hd := (((h1.log hl.ne').mul_const (1-δ)).exp).const_mul (K/(1-δ))
  have he : primitive K δ =ᶠ[𝓝 t] (fun s =>
      K/(1-δ)*Real.exp (Real.log (logSize s)*(1-δ))) := by
    filter_upwards [h1.continuousAt.tendsto.eventually_const_lt hl] with s hs
    rw [primitive,Real.rpow_def_of_pos hs]
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  rw [show -δ = 1-δ+ -1 by ring,Real.rpow_add hl,Real.rpow_neg_one,Real.rpow_def_of_pos hl]
  field_simp
  ring

theorem centered_growth (hδ : δ < 1) (hK : 0 ≤ K)
    (h : ∀ᶠ t in 𝓝[>] 0, |bubbleSlope (betaC-t)-b| ≤ K * logSize t ^ (-δ)) :
    ∃ c, 0 ≤ c ∧ ∀ᶠ t in 𝓝[>] 0, |B t - b * logSize t| ≤ c + primitive K δ t := by
  apply outward_center (u := fun t => -speed t * (bubbleSlope (betaC-t)-b))
    (v := fun t => -speed t * (K * logSize t ^ (-δ)))
  filter_upwards [eventual_logSize_lower ordered_nonempty,h] with t ht he
  obtain ⟨ht,hc,hT,hL⟩ := ht
  have hl : 0 < logSize t := by linarith only [hT,hL]
  have hp := speed_pos ht hc
  have h0 := sub_pos.mpr hδ
  refine ⟨by unfold primitive; positivity,?_,primitive_derivative K hδ ht hc hl,?_⟩
  · apply ((B_hasDerivAt ht hc).sub ((logSize_hasDerivAt ht hc).const_mul b)).congr_deriv
    ring
  · rw [abs_mul,abs_neg,abs_of_pos hp,neg_mul,neg_neg]
    exact mul_le_mul_of_nonneg_left he hp.le

theorem log_clock_rate (hir : InfraredMajorant betaC I) (hp : 0 < δ) (hδ : δ < 1)
    (h : Rate (fun t => bubbleSlope (betaC-t)) b δ) :
    Rate (fun t => B t / logSize t) b δ := by
  obtain ⟨K,hK,h⟩ := h
  let L := K * ((1:ℝ)/2)^(-δ)
  have hL : 0 ≤ L := by positivity
  have hs : ∀ᶠ t in 𝓝[>] 0, |bubbleSlope (betaC-t)-b| ≤ L * logSize t ^ (-δ) := by
    filter_upwards [h,log_size_bound hir,eventual_logSize_lower ordered_nonempty] with t ht hu hb
    have hk : 0 < logSize t := by linarith only [hb.2.2.1,hb.2.2.2]
    have he := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1/2)*logSize t)
      (show (1/2)*logSize t ≤ T t by linarith only [hu]) (neg_nonpos.mpr hp.le)
    rw [Real.mul_rpow (by norm_num) hk.le] at he
    unfold L
    rw [mul_assoc]
    exact ht.trans (mul_le_mul_of_nonneg_left he hK)
  obtain ⟨c,hc,hc'⟩ := centered_growth hδ hL hs
  have h₁ := sub_pos.mpr hδ
  refine ⟨(c+L/(1-δ)) * ((1:ℝ)/2)^(-δ),by positivity,?_⟩
  filter_upwards [hc',eventual_logSize_lower ordered_nonempty,
    logSize_atTop.eventually (eventually_ge_atTop 1)] with t he ht hlog
  have h₀ := zero_lt_one.trans_le hlog
  have h₂ : |B t-b*logSize t| ≤ (c+L/(1-δ)) * logSize t ^ (1-δ) := by
    rw [add_mul]
    exact he.trans (add_le_add (le_mul_of_one_le_right hc (Real.one_le_rpow hlog h₁.le)) le_rfl)
  have h₃ : |B t/logSize t - b| ≤ (c+L/(1-δ))*logSize t^(-δ) := by
    rw [div_sub' h₀.ne',abs_div,abs_of_pos h₀,div_le_iff₀ h₀,
      mul_assoc,←Real.rpow_add_one h₀.ne',show -δ+1=1-δ by ring]
    simpa only [mul_comm (logSize t) b] using h₂
  have hT := zero_lt_one.trans_le ht.2.2.1
  have h₄ := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1/2)*T t)
    ht.2.2.2 (neg_nonpos.mpr hp.le)
  rw [Real.mul_rpow (by norm_num) hT.le] at h₄
  rw [mul_assoc]
  exact h₃.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))

theorem rate_of_slope (hir : InfraredMajorant betaC I) (hp : 0 < δ) (hδ : δ ≤ 1/2)
    (h : Rate (fun t => bubbleSlope (betaC-t)) b δ) : Rate bubbleRatio b δ := by
  have hlog := log_clock_rate hir hp (by linarith only [hδ]) h
  have ht := hlog.mul ((log_clock_bound hir).weaken hδ) hp
  rw [mul_one] at ht
  apply ht.congr
  filter_upwards [logSize_atTop.eventually (eventually_gt_atTop 0)] with t hL
  rw [bubbleRatio,←mul_div_assoc,div_mul_cancel₀ _ hL.ne']

/-- Product slope refers only to unrestricted terminal laws. B/T is
obtained at every sufficiently small t by integrating the exact
susceptibility derivative, without a spatial inversion step. -/
theorem rate_of_product (hir : InfraredMajorant betaC I) {E : ℝ} (he : 0 ≤ E)
    (hclip : BubbleClip E) (hp : 0 < δ)
    (hproduct : Rate (fun t => productSlope (betaC-t)) b δ) :
    Rate bubbleRatio b (min δ (1/4)) := by
  have hp' : 0 < min δ (1/4) := lt_min hp (by norm_num)
  have hs := (slope_error hir he hclip).weaken (min_le_right δ (1/4))
  have ht := hs.add (hproduct.weaken (min_le_left δ (1/4)))
  rw [zero_add] at ht
  apply rate_of_slope hir hp' ((min_le_right _ _).trans (by norm_num))
  simpa only [sub_add_cancel] using ht

end Spectral
end
end IsingLattice
