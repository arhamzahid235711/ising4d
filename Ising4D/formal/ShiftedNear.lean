import Ising4D.formal.ShiftedFar

/-!
# A mark approaches one earlier pole

Inside the small ball the other leg stays distant. Cauchy's
inequality in a scale adapted to that ball gives a rescaled
counting cost and an ordinary bubble, without assuming a positive
lower bound on the correlation at the new position.
-/

namespace IsingLattice.Charges.Shifted

noncomputable section

open Real Narrow PalmEstimate Thermal Thermal.Physical
open scoped Classical

variable {t s : ℝ} {a x b y v : Site} {f g : Site → ℝ}

theorem gap_order (h : Scale t s) : radius 405 t ≤ radius 402 t := by
  exact_mod_cast (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ h.time.one)).trans h.gap

theorem near_scale (h : Scale t s) :
    T t^20 * (2*irCost/(radius 402 t:ℝ)^2) ≤
      (1/T t^20) * (2/(radius 405 t:ℝ)^2) := by
  have ht := h.pos
  have hp := h.small
  have hq := h.positive
  have hi := h.ir_le.trans h.power
  have hk := pow_le_pow_left₀ (by positivity) h.gap 2
  rw [← mul_div_assoc,div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = 2*((radius 405 t:ℝ)^2*(T t^40*irCost)) := by ring
    _ ≤ 2*((radius 405 t:ℝ)^2*(T t^40*T t^40)) := by
      gcongr
    _ = 1*2*((radius 405 t:ℝ)*T t^40)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hk (by norm_num)

theorem near_spin (h : Scale t s) (z : Site) (hz : radius 402 t ≤ maxRadius z) :
    G (betaC-s) z ≤ irCost/(radius 402 t:ℝ)^2 := by
  have hp := h.positive
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
    ((Nat.cast_le.mpr hz).trans (le_add_of_nonneg_left zero_le_one)) 2)
    (G_nonneg h.cut.subcritical.1 z)).trans (h.ir z)

theorem near_bound (h : Scale t s) (l : Leg t s a x f) (r : Leg t s b y g)
    (hv : v-x ∈ box (radius 405 t)) (hb : radius 402 t ≤ maxRadius (v-b))
    (hy : radius 402 t ≤ maxRadius (v-y)) :
    f v * g v ≤ 1/T t^20 * nearCost t s a x v := by
  have ht := h.pos
  have hβ := h.cut.subcritical.1
  have hn := basic_nonneg hβ a x v
  have he : basic (betaC-s) b y v ≤ 2*irCost/(radius 402 t:ℝ)^2 :=
    (add_le_add (near_spin h _ hb) (near_spin h _ hy)).trans_eq (by ring)
  have hu := (mul_le_mul_of_nonneg_left he (pow_nonneg ht.le 20)).trans (near_scale h)
  refine (leg_product l r v).trans ?_
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right hu hn).trans ?_
  rw [mul_assoc,nearCost,volumeCost,if_pos hv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hk := sq_nonneg (basic (betaC-s) a x v - ((radius 405 t:ℝ)^2)⁻¹)
  rw [div_eq_mul_inv,show ((radius 405 t:ℝ)^4)⁻¹ = (((radius 405 t:ℝ)^2)⁻¹)^2 by ring]
  linarith only [hk]

theorem small_origin (h : Scale t s) (ha : l1 a ≤ 1) (hv : radius 400 t < maxRadius v) :
    radius 402 t < maxRadius (v-a) := by
  have hu := maxRadius_triangle 0 a v
  rw [sub_zero,sub_zero] at hu
  have := (maxRadius_le_l1 _).trans ha
  have := h.inner
  omega

theorem separate (h : Scale t s) (hx : radius 350 t ≤ maxRadius (x-y))
    (hv : v-x ∈ box (radius 405 t)) : radius 402 t ≤ maxRadius (v-y) := by
  have ha := maxRadius_triangle y v x
  rw [maxRadius_symm x v] at ha
  have := maxRadius_le.mpr hv
  have := h.space
  omega

end
end IsingLattice.Charges.Shifted
