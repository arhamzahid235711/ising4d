import Ising4D.formal.ShiftedSum

/-!
# A leg leaves the large box

If either displacement exceeds F², the two displacements of that leg
both exceed F²/2 because the original poles lie within radius F.
After the spin upper bound we keep the other whole row, so the
sum over all later marks costs just one susceptibility.
-/

namespace IsingLattice.Charges.Shifted

noncomputable section

open Real Narrow PalmEstimate Thermal Thermal.Physical
open scoped Classical

variable {t s : ℝ} {a x b y v : Site} {f g : Site → ℝ}

theorem far_both {F : ℕ} (hF : 100 ≤ F) (ha : maxRadius a ≤ F) (hx : maxRadius x ≤ F)
    (hv : ¬ (v-a ∈ box (F^2) ∧ v-x ∈ box (F^2))) :
    F^2 ≤ 2*maxRadius (v-a) ∧ F^2 ≤ 2*maxRadius (v-x) := by
  have h₁ := maxRadius_triangle x 0 a
  rw [zero_sub,maxRadius_neg,sub_zero] at h₁
  have h₂ := maxRadius_triangle a x v
  rw [maxRadius_symm x a] at h₂
  have h₃ := maxRadius_triangle x a v
  have h₄ : 4*F ≤ F^2 := by nlinarith only [hF]
  simp only [← maxRadius_le] at hv
  omega

theorem far_spin (h : Scale t s) (z : Site)
    (hz : farRadius s ^ 2 ≤ 2*maxRadius z) :
    G (betaC-s) z ≤ 4*irCost/(farRadius s:ℝ)^4 := by
  have hf := (bin_cover h.cut).1
  have hz' : (farRadius s:ℝ)^2 ≤ 2*maxRadius z := by exact_mod_cast hz
  have hk : (farRadius s:ℝ)^4 ≤ (2*(1+(maxRadius z:ℝ)))^2 := by
    rw [show 4 = 2*2 by decide,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (by linarith only [hz']) _
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hk (G_nonneg h.cut.subcritical.1 z)).trans ?_
  linarith only [h.ir z]

theorem far_scale (h : Scale t s) :
    T t^20 * (8*irCost/(farRadius s:ℝ)^4) ≤ (1/T t^20) / chi (betaC-s) := by
  have ht := h.pos
  have hf := (bin_cover h.cut).1
  have hc := chi_pos h.cut.subcritical.1 h.cut.subcritical.2.2
  have hh := (div_le_one (show 0 < (farRadius s:ℝ)^2 by positivity)).mp h.time.outer
  have hu : 8 ≤ (farRadius s:ℝ) := by exact_mod_cast (show 8 ≤ farRadius s by
    have := h.remote
    omega)
  have he := mul_le_mul hu h.far (pow_nonneg ht.le _) (by positivity)
  rw [← mul_div_assoc,show (1/T t^20)/chi (betaC-s) = 1/(T t^20*chi (betaC-s)) by ring,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (le_of_eq (show _ = 8*T t^40*(irCost*chi (betaC-s)) by ring)).trans
    ((mul_le_mul he hh (mul_nonneg irCost_pos.le hc.le) (by positivity)).trans_eq (by ring))

theorem leg_product (l : Leg t s a x f) (r : Leg t s b y g) (v : Site) :
    f v * g v ≤ T t^20 * basic (betaC-s) a x v * basic (betaC-s) b y v := by
  have hx := (l.nonneg v).trans (l.major v)
  exact (mul_le_mul (l.major v) (r.major v) (r.nonneg v) hx).trans_eq (by ring)

theorem far_bound (h : Scale t s) (l : Leg t s a x f) (r : Leg t s b y g)
    (hv : ¬ (v-a ∈ box (farRadius s^2) ∧ v-x ∈ box (farRadius s^2))) :
    f v * g v ≤ 1/T t^20 * farCost s b y v := by
  have ht := h.pos
  have ha := ((maxRadius_le_l1 _).trans l.near).trans ((by decide : 1 ≤ 100).trans h.remote)
  obtain ⟨h₁,h₂⟩ := far_both h.remote ha l.upper hv
  have he : basic (betaC-s) a x v ≤ 8*irCost/(farRadius s:ℝ)^4 :=
    (add_le_add (far_spin h _ h₁) (far_spin h _ h₂)).trans_eq (by ring)
  refine (leg_product l r v).trans ?_
  have hh := (mul_le_mul_of_nonneg_left he (pow_nonneg ht.le 20)).trans (far_scale h)
  exact (mul_le_mul_of_nonneg_right hh (basic_nonneg h.cut.subcritical.1 b y v)).trans_eq
    (by unfold farCost; ring)

end
end IsingLattice.Charges.Shifted
