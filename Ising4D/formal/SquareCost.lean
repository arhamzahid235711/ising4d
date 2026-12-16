import Ising4D.formal.SquareInverse

/-!
# Paying the two losses in the thermal clock

The squared leaf uses only the increase of the full spin bubble
and the square-root uncertainty in its inner cutoff. The discarded
marks and all geometric error terms are paid separately.
-/

namespace IsingLattice.Thermal.Physical

open Filter Real Charges Grid Narrow PalmEstimate Loss
open scoped Classical Topology
noncomputable section

variable {t s K C : ℝ}

theorem nearBudget_same {R : ℕ} (hR : 0 < R) : nearBudget irCost R R ≤ 81*irCost^2 := by
  have hi := irCost_pos
  have hr : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have h : 1 + 40*(R:ℝ)*(R+1) ≤ 81*(R:ℝ)^2 := by nlinarith only [hr]
  unfold nearBudget
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hi.le)
    (div_nonneg hi.le (sq_nonneg (R:ℝ)))).trans_eq ?_
  field_simp
  ring

theorem square_branch : ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
    0 ≤ branchBudget (betaC-s) irCost (sqRadius t) ∧
    branchBudget (betaC-s) irCost (sqRadius t) ≤ B s - B t + 2*√(B t) := by
  filter_upwards [square_scales,price_region,cutoff (by norm_num : (0:ℝ)<360),
    bubble_atTop.eventually_ge_atTop ((81*irCost^2)^2)] with t h hr hc hb s hs
  obtain ⟨hβ,ht,hg⟩ := (hr s hs).cut.subcritical
  refine ⟨branchBudget_pos hβ hg (Sliding.infrared_at hβ ht) _,?_⟩
  have h₁ : B t - bubble (G (betaC-s)) (sqRadius t) ≤ √(B t) :=
    by unfold sqRadius; linarith only [(abs_le.mp (hc s hs)).1]
  have h₂ := (nearBudget_same h.radius_pos).trans (le_sqrt_of_sq_le hb)
  change B s - bubble (G (betaC-s)) (sqRadius t) + nearBudget irCost (sqRadius t) (sqRadius t) ≤ _
  linarith only [h₁,h₂]

theorem sq_leaf_scalar (h : PriceTime t s) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hC : 0 ≤ C) (hx' : x ≤ C/B t) (hy' : y ≤ B s-B t+2*√(B t)) :
    (x*y)^2 ≤ 8*C^2*budget t s := by
  have hb := zero_lt_one.trans_le h.large
  have hs := Real.sqrt_pos.mpr hb
  have h₁ : x*y ≤ C*(inc t s + 2*(√(B t))⁻¹) := by
    refine (mul_le_mul hx' hy' hy (by positivity)).trans_eq ?_
    unfold inc
    field_simp
    linarith only [congrArg (fun z => C*B t*z) (Real.sq_sqrt hb.le)]
  refine (pow_le_pow_left₀ (mul_nonneg hx hy) h₁ 2).trans ?_
  have h₂ : (√(B t))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h.root
  have h₃ := mul_le_mul_of_nonneg_left h₂ (inv_nonneg.mpr hs.le)
  rw [mul_pow,mul_comm 8,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold budget
  linarith only [h₃,sq_nonneg (inc t s - 2*(√(B t))⁻¹),sq_nonneg (inc t s)]

theorem sq_error_scalar (K : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s → sqLocal K t s ≤ C/B t →
      exteriorSq (betaC-s) (sqRadius t) * (sqLocal K t s * sqFalse t + 3*sqPrice t + sqClose t) ≤
        (√(B t))⁻¹ := by
  filter_upwards [price_time,price_region,sq_error hC 4] with t ht hr he s hs hu
  have h := ht s hs
  obtain ⟨hβ,_,hg⟩ := (hr s hs).cut.subcritical
  have h₁ : exteriorSq (betaC-s) (sqRadius t) ≤ T t^2 := by
    refine le_trans (sub_le_self _ (show 0 ≤ bubble (G (betaC-s)) (sqRadius t) from
      zero_le_one.trans (bubble_one _ (G_zero hβ) _))) h.clock
  have h₂ := hu.trans (div_le_self hC h.large)
  have h₃ : 0 ≤ sqFalse t := by unfold sqFalse falseBudget; positivity
  have h₄ : 0 ≤ sqClose t := by have := irCost_pos; unfold sqClose closeBudget; positivity
  have h₅ := sqPrice_pos t
  have h₆ := add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₂ h₃)
    (le_refl (3*sqPrice t))) (le_refl (sqClose t))
  refine (mul_le_mul_of_nonneg_left h₆ (exteriorSq_pos hβ hg _)).trans
    ((mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_)
  have hp := h.valid.pos
  refine le_trans ?_ h.short
  rw [le_div_iff₀ (by positivity)]
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide : 2 ≤ 4))
    he.1) he.2

def sqTotal (K t s : ℝ) :=
  squareBudget (betaC-s) irCost (threshold s) (sqLocal K t s) (sqPrice t)
    (2*sqEnd t) (sqClear t) (sqRadius t) (radius 351 t) (farRadius s) (binCount s)

theorem square_cost (hK : 0 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] 0,
    ∀ s, Window t s → sqTotal K t s ≤ C*budget t s := by
  obtain ⟨A,hA,h⟩ := square_inverse hK
  refine ⟨16*A^2+4,by positivity,?_⟩
  filter_upwards [price_time,h,square_branch,sq_error_scalar K hA,bad_cost]
    with t ht hl hb he hd s hs
  have h₁ := sq_leaf_scalar (ht s hs) (hl s hs).1 (hb s hs).1 hA (hl s hs).2 (hb s hs).2
  have h₂ := (he s hs (hl s hs).2).trans (budget_majorant t s)
  have h₃ := (hd s hs).trans (budget_majorant t s)
  change 2*(sqLocal K t s * branchBudget (betaC-s) irCost (sqRadius t))^2 +
    2*(exteriorSq (betaC-s) (sqRadius t) * (sqLocal K t s * sqFalse t + 3*sqPrice t + sqClose t) +
      badCost (betaC-s) irCost (threshold s) (radius 360 t) (radius 351 t)
        (farRadius s) (binCount s)) ≤ _
  linarith only [h₁,h₂,h₃]

end
end IsingLattice.Thermal.Physical
