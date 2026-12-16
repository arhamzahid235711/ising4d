import Ising4D.formal.CubicTail
import Ising4D.formal.FourierMatch

/-!
# Comparing the Fourier density with a continuum profile

The comparison inside the matching ball is relative to the positive
reference density. Outside, bound the reference tail by a broader
copy of the same density. Thus only one whole-space integral is needed.
-/

namespace IsingLattice.Spectral
noncomputable section
open Filter MeasureTheory
open scoped Topology

def model (β D : ℝ) (k : Frequency) := chi β ^ 2 * profile D (scaled k β) ^ 3

def nearCoeff (D M : ℝ) := (1+3*M)*(1+D/2)^3

def farCoeff (D : ℝ) := (4/D)^3

variable {β D M R s x y : ℝ} {k : Frequency}

theorem model_nonneg (hβ : 0 ≤ β) (hs : Summable (G β)) (hD : 0 ≤ D) (k : Frequency) :
    0 ≤ model β D k :=
  mul_nonneg (sq_nonneg _) (pow_nonneg (profile_pos hD (scaled_nonneg hβ hs k)).le _)

theorem nearCoeff_nonneg (hD : 0 ≤ D) (hM : 0 ≤ M) : 0 ≤ nearCoeff D M := by
  unfold nearCoeff
  positivity

theorem farCoeff_nonneg (hD : 0 ≤ D) : 0 ≤ farCoeff D := by
  unfold farCoeff
  positivity

theorem cube_lipschitz (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |x^3-y^3| ≤ 3*|x-y| := by
  rw [show x^3-y^3 = (x^2+x*y+y^2)*(x-y) by ring,abs_mul]
  have ha := (abs_add_le (x^2+x*y) (y^2)).trans (add_le_add
    (abs_add_le (x^2) (x*y)) le_rfl)
  rw [abs_mul,abs_pow,abs_pow] at ha
  refine mul_le_mul_of_nonneg_right (ha.trans ?_) (abs_nonneg _)
  linarith only [pow_le_one₀ (abs_nonneg x) hx (n := 2),
    pow_le_one₀ (abs_nonneg y) hy (n := 2),
    mul_le_one₀ hx (abs_nonneg y) hy]

theorem near_scalar (hD : 0 ≤ D) (hM : 0 ≤ M) (hR : 1 ≤ R)
    (hs : 0 ≤ s) (hs' : s ≤ R) :
    (1+3*M) / R^6 ≤ nearCoeff D M / R^3 * profile D s ^ 3 := by
  have h0 := zero_lt_one.trans_le hR
  have hh : 1 + D*s/2 ≤ (1+D/2)*R := by
    linarith only [hR,mul_le_mul_of_nonneg_left hs' hD]
  have he : 1 / R ≤ (1+D/2)*profile D s := by
    rw [profile,←div_eq_mul_inv,div_le_div_iff₀ h0 (by positivity),one_mul]
    exact hh
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 3)
    (by positivity : 0 ≤ (1+3*M) / R^3)
  rw [mul_pow] at h
  unfold nearCoeff
  convert h using 1 <;> ring

theorem near_density (hβ : 0 ≤ β) (hs : Summable (G β)) (hD : 0 ≤ D)
    (hM : 0 ≤ M) (hR : 1 ≤ R) (hc : R^32 ≤ chi β) (hk : scaled k β ≤ R)
    (hmatch : |ratio k β - profile D (scaled k β)| ≤ M / R^6) :
    |density β k - model β D k| ≤ (nearCoeff D M / R^3) * model β D k := by
  have h0 := zero_lt_one.trans_le hR
  have hx := scaled_nonneg hβ hs k
  have hv : |orientation k - 1| ≤ 1/R^6 :=
    (orientation_error k).trans ((half_le_self (square_nonneg k)).trans
      ((small_square hR hc k hk).trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_right₀ hR (by norm_num)))))
  have hg := ratio_bound hβ hs k
  have hp : |profile D (scaled k β)| ≤ 1 := by
    rw [abs_of_pos (profile_pos hD hx)]
    exact profile_le hD hx
  have he : |orientation k * ratio k β ^ 3 - ratio k β ^ 3| ≤ 1/R^6 := by
    rw [←sub_one_mul,abs_mul,abs_pow]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hg)).trans hv
  have h1 := (abs_sub_le _ (ratio k β ^ 3) (profile D (scaled k β)^3)).trans
    (add_le_add he ((cube_lipschitz hg hp).trans
      (mul_le_mul_of_nonneg_left hmatch (by norm_num))))
  rw [←mul_div_assoc,←add_div] at h1
  rw [density,model,mul_assoc,←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),mul_left_comm _ (chi β^2)]
  exact mul_le_mul_of_nonneg_left (h1.trans (near_scalar hD hM hR hx hk)) (sq_nonneg _)

theorem far_scalar (hD : 0 < D) (hR : 0 < R) (hs : R ≤ s) :
    profile D s ≤ (4/D)/R * profile (2/R) s := by
  have hp := hR.trans_le hs
  have he : 1 + (2/R)*s/2 = (R+s)/R := by field_simp; ring
  rw [profile,profile,he,←div_eq_mul_inv,div_div_div_cancel_right₀ hR.ne',
    ←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    div_mul_eq_mul_div,le_div_iff₀ hD]
  linarith only [mul_le_mul_of_nonneg_right hs hD.le]

theorem far_density (hD : 0 < D) (hR : 0 < R) (hs : R ≤ scaled k β) :
    model β D k ≤ (farCoeff D / R^3) * model β (2/R) k := by
  have h := pow_le_pow_left₀ (profile_pos hD.le (hR.le.trans hs)).le
    (far_scalar hD hR hs) 3
  unfold model farCoeff
  rw [mul_left_comm _ (chi β^2)]
  exact mul_le_mul_of_nonneg_left (h.trans_eq (by rw [mul_pow,div_pow])) (sq_nonneg _)

theorem near_in_zone (hR : 1 ≤ R) (hp : 1 ≤ Real.pi * R) (hc : R^32 ≤ chi β)
    (hk : scaled k β ≤ R) : k ∈ zone := by
  have h0 := zero_lt_one.trans_le hR
  have h := (small_square hR hc k hk).trans
    (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_right₀ hR (by norm_num : (2:ℕ) ≤ 16)))
  have h1 : 1 / R^2 ≤ Real.pi^2 := by
    rw [div_le_iff₀ (by positivity),←mul_pow]
    exact one_le_pow₀ hp
  refine mem_zone.mpr fun i => ?_
  have hh : (k i)^2 ≤ square k := Finset.single_le_sum (f := fun j => (k j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact le_of_sq_le_sq (by rw [sq_abs]; exact hh.trans (h.trans h1)) Real.pi_pos.le

end
end IsingLattice.Spectral
