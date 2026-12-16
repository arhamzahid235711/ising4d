import Ising4D.formal.PalmDetections

/-!
# Uniform transforms, including all bounded clocks

The first two inequalities use the clock a = 4 times the visit
bubble. The annular transform uses the paper's parameter 2s in the
normalisation by a. No minimal mesh size is a hypothesis here.
-/

namespace IsingLattice.PalmEstimate

open Finset Filter Real
open scoped Classical Topology
noncomputable section

variable {β A C K a d ε : ℝ} {L r U n : ℕ}
open Thermal
variable {t : ℝ}

variable {s v M b u : ℝ}

theorem decay_transfer (hb : 0 < b) (hab : b ≤ 2*a)
    (hd : -1 ≤ d) (hd' : d ≤ 0) : a^d ≤ 2*b^d := by
  have hh : b/2 ≤ a := by linarith
  apply (rpow_le_rpow_of_nonpos (by positivity : 0 < b/2) hh hd').trans
  rw [div_rpow hb.le (by norm_num),div_eq_mul_inv,← rpow_neg (by norm_num : (0:ℝ) ≤ 2),mul_comm]
  exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le (by norm_num) (by linarith))
    (by positivity)

theorem unit_error {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (ha : 1 ≤ a) (hb : a ≤ b) (hε : 0 ≤ ε) (hu : 1 ≤ u) :
    |x-y| ≤ b*a^(-1+ε)*u := by
  have he : |x-y| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hp := zero_lt_one.trans_le ha
  have hh := mul_le_mul hb (rpow_le_rpow_of_exponent_le ha
    (show -1 ≤ -1+ε by linarith)) (by positivity) (hp.le.trans hb)
  rw [rpow_neg_one,mul_inv_cancel₀ hp.ne'] at hh
  exact he.trans (hh.trans (le_mul_of_one_le_right (zero_le_one.trans hh) hu))

theorem annulus_unit (hv : 0 ≤ v) (hv' : v ≤ 1) (hs : 0 ≤ s) :
    0 ≤ annulusCurve v s ∧ annulusCurve v s ≤ 1 := by
  have h := denom_pos zero_le_one hs
  have hx := denom_pos hv hs
  have hd : denom v s ≤ denom 1 s := by
    unfold denom
    linarith [mul_le_mul_of_nonneg_right hv' hs]
  exact ⟨sq_nonneg _,pow_le_one₀ (div_nonneg hx.le h.le) ((div_le_one h).mpr hd)⟩

def BoxRates (β ε K : ℝ) (U : ℕ) : Prop :=
  ∀ s : ℝ, 0 ≤ s →
    |transform β (box U) (s/mass β U) - 1/(1+s/2)^2| ≤
      K*(mass β U)^(-1+ε)*(1+s)^2 ∧
    ∀ r : ℕ, r ≤ U →
      |transform β (radialBand r U) (s/(2*visitBubble β U)) -
        ((1+s*visitBubble β r/visitBubble β U)/(1+s))^2| ≤
        K*(mass β U)^(-1+ε)*(1+2*s)^4

def InfiniteRates (β ε K : ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s →
    |fullTransform β (s/fullClock β) - 1/(1+s/2)^2| ≤
      K*(fullClock β)^(-1+ε)*(1+s)^2 ∧
    ∀ r : ℕ,
      |fullBand β r (s/(2*fullVisitBubble β)) -
        ((1+s*visitBubble β r/fullVisitBubble β)/(1+s))^2| ≤
        K*(fullClock β)^(-1+ε)*(1+2*s)^4

theorem visit_parameters (ha : 0 < a) (hb : 4*b = a) (β : ℝ) (r : ℕ) (s : ℝ) :
    2*s/a = s/(2*b) ∧ annulusCurve (clock β a r) (2*s) =
      ((1+s*visitBubble β r/b)/(1+s))^2 := by
  have hp : 0 < b := by linarith
  rw [← hb]
  constructor
  · field_simp
    ring
  · rw [annulusCurve,clock,weightSum_box]
    unfold denom
    congr 2
    · field_simp
      ring
    · ring

theorem box_budget (h : Inputs β A C M ε U) (hε : 0 < ε) (hε' : ε < 1)
    (hK : 42200 ≤ K)
    (hA : K ≤ mass β U → Ample A (growthCost A C) M ε (mass β U)) :
    BoxRates β ε K U := by
  have ha : 1 ≤ mass β U := clock_lower h.1 h.2.1 U
  have hp := zero_lt_one.trans_le ha
  intro s hs
  constructor
  · rcases le_total K (mass β U) with ht|ht
    · apply (power_transform h.1 h.2.1 h.2.2.1 h.growth h.mix hε hε'.le (hA ht) hs).trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        (sq_nonneg _)
    · have he : 0 ≤ 1/(1+s/2)^2 ∧ 1/(1+s/2)^2 ≤ 1 := by
        simpa only [curveP,denom,one_mul] using curveP_bounds zero_le_one hs
      exact unit_error (transform_bounds h.1 h.2.1 (by positivity) _) he ha ht hε.le
        (one_le_pow₀ (by linarith))
  · intro r hr
    obtain ⟨hx,hy⟩ := visit_parameters hp (weightSum_box β U).symm β r s
    rw [← hx,← hy]
    have hs' : 0 ≤ 2*s := by positivity
    rcases le_total K (mass β U) with ht|ht
    · apply (power_annulus h.1 h.2.1 h.2.2.1 h.growth h.mix hε hε'.le (hA ht) hs' hr).trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (by positivity))
        (by positivity)
    · have hv : 0 ≤ clock β (mass β U) r :=
        div_nonneg (weightSum_nonneg β _) hp.le
      have hv' : clock β (mass β U) r ≤ 1 := (div_le_one hp).mpr (mass_mono β hr)
      exact unit_error (transform_bounds h.1 h.2.1 (by positivity) _)
        (annulus_unit hv hv' hs') ha ht hε.le (one_le_pow₀ (by linarith))

theorem uniform_boxes (A C M : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ⦃β U⦄, Inputs β A C M ε U →
      ∀ r : ℕ, r ≤ U → BoxRates β ε K r := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (Ample.eventually A (growthCost A C) M hε hε')
  refine ⟨max 42200 k,(by norm_num : (0:ℝ) ≤ 42200).trans (le_max_left _ _),?_⟩
  intro β U h r hr
  exact box_budget (h.restrict hr) hε hε' (le_max_left _ _)
    (fun hm => hk _ ((le_max_right _ _).trans hm))


end
end IsingLattice.PalmEstimate
