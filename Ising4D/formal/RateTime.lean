import Ising4D.formal.RateRegion

/-!
# Comparing the two clocks in the marked error terms

Only the crude linear upper bound on the ordinary bubble is needed.
It is harmless to weaken it to a quadratic bound here. The shift
of the second pole is measured before counting dyadic shells.
-/

namespace IsingLattice.Thermal.Physical
noncomputable section

open Real Filter Charges Narrow PalmEstimate
open scoped Topology

variable {t s : ℝ}

structure PriceTime (t s : ℝ) : Prop where
  window : Window t s
  valid : CutoffRange t
  large : 1 ≤ B t
  mono : B t ≤ B s
  clock : B s ≤ T t ^ 2
  bins : 81 + 625*(binCount s:ℝ) ≤ T t ^ 2
  outer : irCost * chi (betaC-s)/(farRadius s:ℝ)^2 ≤ 1

theorem price_time : ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s → PriceTime t s := by
  filter_upwards [CutoffRange.eventually,bubble_atTop.eventually_ge_atTop 1,
    eventually_prefix (CutoffRange.eventually.and (coarse_upper Sliding.infrared)),
    T_atTop.eventually_ge_atTop (5*bubbleBudget irCost),
    T_atTop.eventually_ge_atTop (706 + 1250*(log 2)⁻¹),
    T_atTop.eventually_ge_atTop farCost] with t ht hb h hx hy hf s hs
  obtain ⟨h₀,h₁⟩ := h s ⟨hs.1,hs.2.1⟩
  have hp := ht.pos
  have hp' : 1 ≤ T t := by linarith only [ht.2.2.1]
  have hu : 0 < bubbleBudget irCost := coarse_budget Sliding.infrared
  have hv := T_antitone hs.1 hs.2.1
  refine ⟨hs,ht,hb,B_anti hs.1 hs.2.1 ht.2.1.le,?_,?_,?_⟩
  · apply h₁.2.1.trans
    change 3*bubbleBudget irCost*T s ≤ _
    linarith only [mul_le_mul_of_nonneg_left hs.2.2 hu.le,
      mul_le_mul_of_nonneg_right hx hp.le,mul_nonneg hu.le hp.le]
  · have h₂ := log_pos (show (1:ℝ)<2 by norm_num)
    have h₃ : (binCount s:ℝ) < T s*(log 2)⁻¹ + 1 := by
      rw [← div_eq_mul_inv]
      exact Nat.ceil_lt_add_one (div_nonneg h₀.pos.le h₂.le)
    have hv' : T s ≤ 2*T t := by linarith only [hs.2.2,hp]
    linarith only [h₃,mul_le_mul_of_nonneg_right hv' (inv_nonneg.mpr h₂.le),
      mul_le_mul_of_nonneg_right hy hp.le,hp']
  · rw [← div_mul_eq_mul_div]
    exact (far_leg h₀ h₁.1).trans
      ((div_le_one (pow_pos h₀.pos _)).mpr ((hf.trans hv).trans
        (le_self_pow₀ (hp'.trans hv) (by decide))))

theorem PriceTime.one (h : PriceTime t s) : 1 ≤ T t := by linarith only [h.valid.2.2.1]

theorem PriceTime.root (h : PriceTime t s) : 1 ≤ √(B t) :=
  Real.one_le_sqrt.mpr h.large

theorem PriceTime.upper (h : PriceTime t s) : √(B t) ≤ T t :=
  (Real.sqrt_le_iff).mpr ⟨h.valid.pos.le,h.mono.trans h.clock⟩

theorem PriceTime.priceCap_le (h : PriceTime t s) : priceCap t ≤ 1 / B t := by
  exact one_div_le_one_div_of_le (zero_lt_one.trans_le h.large)
    ((h.mono.trans h.clock).trans (pow_le_pow_right₀ h.one (by decide : 2 ≤ 10)))

theorem PriceTime.short (h : PriceTime t s) :
    1 / T t ^ 2 ≤ (√(B t))⁻¹ := by
  rw [← one_div]
  exact one_div_le_one_div_of_le (zero_lt_one.trans_le h.root)
    (h.upper.trans (le_self_pow₀ h.one (by decide)))

theorem budget_majorant (t s : ℝ) :
    (√(B t))⁻¹ ≤ Thermal.Physical.budget t s :=
  le_add_of_nonneg_left (sq_nonneg _)

theorem gradient_room :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      (gradientCost * (markSpan t:ℝ) * irCost / radius 325 t) *
        (81 + 625*(binCount s:ℝ)) ≤ 1 ∧
      250*irCost^2*(2*(markSpan t:ℝ)+1)/radius 325 t ≤ 1 := by
  have hu : (0:ℝ) < 325 := by norm_num
  have hv : (325:ℝ) < 350 := by norm_num
  filter_upwards [radius_power hu hv 4,radius_bounds (hu.trans hv),radius_bounds hu,price_time,
    T_atTop.eventually_ge_atTop (2*gradientCost*irCost),
    T_atTop.eventually_ge_atTop (1250*irCost^2)] with t hr h h' ht h₁ h₂ s hs
  have k := ht s hs
  have hp : 0 < (radius 325 t:ℝ) := by exact_mod_cast (show 0 < radius 325 t by have := h'.1; omega)
  have hm : 1 ≤ (radius 350 t:ℝ) := by exact_mod_cast (show 1 ≤ radius 350 t by have := h.1; omega)
  have hg := gradientCost_pos
  have hi := irCost_pos
  have hc : (markSpan t:ℝ) = 2*(radius 350 t:ℝ) := by simp [markSpan]
  rw [hc]
  constructor
  · refine (mul_le_mul_of_nonneg_left k.bins (by positivity : 0 ≤
      gradientCost * (2*(radius 350 t:ℝ)) * irCost / radius 325 t)).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ hp,one_mul]
    have hx := h₁.trans (le_self_pow₀ k.one (by decide : 2 ≠ 0))
    refine le_trans ?_ hr
    linarith only [mul_le_mul_of_nonneg_right hx
      (show 0 ≤ (radius 350 t:ℝ)*T t^2 by positivity)]
  rw [div_le_iff₀ hp,one_mul]
  have hx := h₂.trans (le_self_pow₀ k.one (by decide : 4 ≠ 0))
  refine le_trans ?_ hr
  linarith only [mul_le_mul_of_nonneg_right hx (show (0:ℝ) ≤ radius 350 t by positivity),
    mul_le_mul_of_nonneg_left hm (sq_nonneg irCost)]

theorem PriceTime.pole (h : PriceTime t s)
    (he : irCost * T t ≤ radius 350 t) (v : Site) (hv : radius 350 t ≤ maxRadius v) :
    G (betaC-s) v ≤ (√(B t))⁻¹ := by
  have hβ := h.window.2.1.trans h.valid.2.1.le
  have hir : InfraredMajorant (betaC-s) irCost :=
    Sliding.infrared_at (sub_nonneg.mpr hβ) (sub_le_self _ h.window.1.le)
  have ht := zero_lt_one.trans_le h.root
  have hp : 1 ≤ 1+(maxRadius v:ℝ) := le_add_of_nonneg_right (by positivity)
  have hk := irCost_pos
  have hf := mul_le_mul_of_nonneg_left h.upper hk.le
  have h₁ : irCost * √(B t) ≤ (1+(maxRadius v:ℝ))^2 :=
    ((hf.trans he).trans (Nat.cast_le.mpr hv)).trans
      ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ hp (by decide)))
  rw [← one_div,le_div_iff₀ ht]
  apply (mul_le_mul_right (show 0 < (1+(maxRadius v:ℝ))^2 by positivity)).mp
  linarith only [mul_le_mul_of_nonneg_right (hir v) ht.le,h₁]

theorem pole_small :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s → ∀ v, radius 350 t ≤ maxRadius v →
      G (betaC-s) v ≤ (√(B t))⁻¹ := by
  have hp : (0:ℝ) < 350 := by norm_num
  have hm : (350:ℝ) < 351 := by norm_num
  filter_upwards [radius_power hp hm 1,(radius_top (hp.trans hm)).eventually
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop irCost),price_time] with t he hi ht s hs
  rw [pow_one] at he
  exact (ht s hs).pole ((mul_le_mul_of_nonneg_right hi (ht s hs).valid.pos.le).trans he)

end
end IsingLattice.Thermal.Physical
