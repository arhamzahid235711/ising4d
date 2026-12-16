import Ising4D.formal.ObstacleKernel
import Ising4D.formal.PinShort

/-!
# The random obstacle costs less than any inverse clock power

The kernel appearing in the pinned cluster's visit bound and the
one in the shifted pair cost both have controlled squared norm.
For each displacement in the obstacle box we use this estimate
after bounding the extra G(v) by the infrared majorant. Coincident
poles are allowed.
-/

namespace IsingLattice.Thermal.Physical

noncomputable section

open Filter Real Finset IsingCurrent Ordered Charges Charges.Shifted Narrow PalmEstimate
open scoped Classical Topology

variable {t s : ℝ}

theorem short_square (t : ℝ) : shortRadius 10 t ^ 2 ≤ shortRadius 5 t := by
  have he : (shortRadius 10 t : ℝ) ≤ exp (T t/10) := Nat.floor_le (exp_pos _).le
  change _ ≤ ⌊exp (T t/5)⌋₊
  apply Nat.le_floor
  rw [Nat.cast_pow,show T t/5 = T t/10 + T t/10 by ring,exp_add,← sq]
  exact pow_le_pow_left₀ (by positivity) he _

def obstacleCost (t : ℝ) :=
  ((box (shortRadius 10 t)).card:ℝ) *
    (irCost/(radius 400 t:ℝ)^2 * (36*T t^22))

theorem obstacle_rapid : Rapid obstacleCost := by
  have hi := irCost_pos
  have hp : Poly (fun t => (81*irCost*36)*T t^22) :=
    (Poly.const (by positivity)).mul (Poly.clock.pow 22)
  have hr := (Rapid.short_to_radius (le_refl 5) (by norm_num : (0:ℝ)<400)).square
  apply (hp.mul_rapid hr).bound
  filter_upwards [short_bounds (by norm_num : (0:ℝ) < 10)] with t h
  have hu : 0 ≤ T t^22 := by positivity
  have hn : ((box (shortRadius 10 t)).card:ℝ) ≤ (3*(shortRadius 10 t:ℝ))^4 := by
    rw [box_card]
    exact_mod_cast Nat.pow_le_pow_left (show 2*shortRadius 10 t+1 ≤ 3*shortRadius 10 t by
      have := h.1
      omega) 4
  have hh : (shortRadius 10 t:ℝ)^2 ≤ shortRadius 5 t := by exact_mod_cast short_square t
  unfold obstacleCost
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ (3*(shortRadius 10 t:ℝ))^4 * (irCost/(radius 400 t:ℝ)^2 * (36*T t^22)) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    _ = 81*irCost*36*T t^22 * ((shortRadius 10 t:ℝ)^2/radius 400 t)^2 := by ring
    _ ≤ _ := by gcongr

theorem obstacles_at (h : Scale t s) (S : Finset Site) (z a b : S) (hz : z.val = 0)
    (ha : eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) a.val)
    (hb : eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) b.val) :
    integral (pinVisit (betaC-s) z a)
      (shiftedObstacles (betaC-s) b.val (radius 400 t) (shortRadius 10 t)) ≤
      obstacleCost t := by
  have hl := h.inner
  have hp : 0 < (radius 400 t:ℝ) := by exact_mod_cast (show 0 < radius 400 t by omega)
  have hβ := h.cut.subcritical.1
  have hi := irCost_pos
  refine (obstacles_bound hβ h.cut.subcritical.2.2 z a hz _ _ _).trans ?_
  rw [obstacleCost,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun u _ => ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (pinKernel_cross h hb ha (beyond S (radius 400 t)) u)
    (by positivity : 0 ≤ irCost / (radius 400 t:ℝ)^2))
  rw [mul_sum]
  refine sum_le_sum fun v hv => mul_le_mul_of_nonneg_right ?_
    (mul_nonneg (pinKernel_nonneg hβ _ _) (pinKernel_nonneg hβ _ _))
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact h.ir.outside hβ (fun he => (not_le.mpr (beyond_mem hv)) (maxRadius_le.mpr he))

theorem obstacles_price :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s → ∀ S : Finset Site, ∀ z a b : S, z.val = 0 →
      eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) a.val →
      eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) b.val →
      integral (pinVisit (betaC-s) z a)
        (shiftedObstacles (betaC-s) b.val (radius 400 t) (rounded (T t/10))) ≤ 1/T t^10 := by
  filter_upwards [Shifted.scale,obstacle_rapid 10] with t ht he s hs S z a b hz ha hb
  exact (obstacles_at (ht s hs) S z a b hz ha hb).trans
    ((le_div_iff₀ (pow_pos (ht s hs).pos 10)).mpr he.2)

end
end IsingLattice.Thermal.Physical
