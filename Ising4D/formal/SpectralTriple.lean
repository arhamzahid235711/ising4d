import Ising4D.formal.SpinFractional

/-!
# A uniform moment for the singular endpoint test

Write v=x-y and translate the second endpoint back by e. Each two of
the three arguments x, y-e and v form coordinates on the product
lattice. The pointwise bound below chooses two larger factors and
absorbs all three powers into their 15/8 powers.
-/

namespace IsingLattice.Spectral
noncomputable section
open Filter Finset Endpoint
open scoped Topology

variable {β I x y z : ℝ}

theorem triple_first (hx : 0 ≤ x) (hxy : x ≤ y) (hxz : x ≤ z) :
    x*y*z^((7:ℝ)/4) ≤ y^((15:ℝ)/8) * z^((15:ℝ)/8) := by
  have hy := hx.trans hxy
  have hz := hx.trans hxz
  have h : x ≤ y^((7:ℝ)/8) * z^((1:ℝ)/8) := by
    have h1 := mul_le_mul (Real.rpow_le_rpow hx hxy (by norm_num : (0:ℝ) ≤ 7/8))
      (Real.rpow_le_rpow hx hxz (by norm_num : (0:ℝ) ≤ 1/8)) (by positivity) (by positivity)
    rw [←Real.rpow_add' hx (by norm_num),show (7:ℝ)/8+1/8=1 by norm_num,Real.rpow_one] at h1
    exact h1
  have hy' : y^((15:ℝ)/8) = y^((7:ℝ)/8) * y := by
    rw [show (15:ℝ)/8=7/8+1 by norm_num,Real.rpow_add' hy (by norm_num),Real.rpow_one]
  have hz' : z^((15:ℝ)/8) = z^((1:ℝ)/8) * z^((7:ℝ)/4) := by
    rw [←Real.rpow_add' hz (by norm_num),show (1:ℝ)/8+7/4=15/8 by norm_num]
  rw [hy',hz']
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hy)
    (by positivity : 0 ≤ z^((7:ℝ)/4))).trans_eq (by ring)

theorem triple_last (hz : 0 ≤ z) (hzx : z ≤ x) (hzy : z ≤ y) :
    x*y*z^((7:ℝ)/4) ≤ x^((15:ℝ)/8) * y^((15:ℝ)/8) := by
  have hx := hz.trans hzx
  have hy := hz.trans hzy
  have h := mul_le_mul (Real.rpow_le_rpow hz hzx (by norm_num : (0:ℝ) ≤ 7/8))
    (Real.rpow_le_rpow hz hzy (by norm_num : (0:ℝ) ≤ 7/8)) (by positivity) (by positivity)
  rw [←Real.rpow_add' hz (by norm_num),show (7:ℝ)/8+7/8=7/4 by norm_num] at h
  refine (mul_le_mul_of_nonneg_left h (mul_nonneg hx hy)).trans_eq ?_
  rw [show (15:ℝ)/8=7/8+1 by norm_num,Real.rpow_add' hx (by norm_num),
    Real.rpow_add' hy (by norm_num),Real.rpow_one,Real.rpow_one]
  ring

theorem triple_pointwise (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x*y*z^((7:ℝ)/4) ≤ x^((15:ℝ)/8) * y^((15:ℝ)/8) +
      x^((15:ℝ)/8) * z^((15:ℝ)/8) + y^((15:ℝ)/8) * z^((15:ℝ)/8) := by
  by_cases h : x ≤ y
  · by_cases h' : x ≤ z
    · exact (triple_first hx h h').trans (le_add_of_nonneg_left (by positivity))
    · have hk := (not_le.mp h').le
      exact (triple_last hz hk (hk.trans h)).trans
        ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  · have hk := (not_le.mp h).le
    by_cases h' : y ≤ z
    · rw [mul_comm x y]
      exact (triple_first hy hk h').trans
        ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
    · have hl := (not_le.mp h').le
      exact (triple_last hz (hl.trans hk) hl).trans
        ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))

def pairXY (e : Site) := Equiv.prodCongr (Equiv.refl Site) (Equiv.subRight e)

def pairXV : Site × Site ≃ Site × Site where
  toFun p := (p.1, p.1-p.2)
  invFun p := (p.1, p.1-p.2)
  left_inv p := by simp
  right_inv p := by simp

def pairYV (e : Site) : Site × Site ≃ Site × Site where
  toFun p := (p.2-e, p.1-p.2)
  invFun p := (p.2+(p.1+e),p.1+e)
  left_inv p := by simp
  right_inv p := by simp

def singular (β : ℝ) (v : Site) := chi β * G β v
def singularPower (β : ℝ) (v : Site) := singular β v ^ ((7:ℝ)/4)

theorem singular_nonneg (hβ : 0 ≤ β) (hs : Summable (G β)) (v : Site) :
    0 ≤ singular β v := mul_nonneg (chi_pos hβ hs).le (G_nonneg hβ _)

theorem singular_bound (hβ : 0 ≤ β) (hs : Summable (G β)) (v : Site) :
    |singular β v| ≤ chi β := by
  rw [abs_of_nonneg (singular_nonneg hβ hs v)]
  exact mul_le_of_le_one_right (chi_pos hβ hs).le (G_le_one hβ v)

theorem singularPower_bound (hβ : 0 ≤ β) (hs : Summable (G β)) (v : Site) :
    |singularPower β v| ≤ chi β ^ ((7:ℝ)/4) := by
  rw [singularPower,abs_of_nonneg (Real.rpow_nonneg (singular_nonneg hβ hs v) _)]
  exact Real.rpow_le_rpow (singular_nonneg hβ hs _) ((le_abs_self _).trans
    (singular_bound hβ hs _)) (by norm_num)

theorem triple_sum (hβ : 0 ≤ β) (hs : Summable (G β)) (e : Site) :
    testMass (majorant (G β)) (singularPower β) e ≤
      chi β ^ ((7:ℝ)/4) * (3 * (∑' x, powerG β x)^2) := by
  let f := powerG β
  let P := fun p : Site × Site => f p.1 * f p.2
  let A := ∑' x, f x
  have hp : HasSum P (A^2) := by
    rw [pow_two]
    exact IsingCurrent.hasSum_real_mul (powerG_summable hβ hs).hasSum (powerG_summable hβ hs).hasSum
  have hxy := (pairXY e).hasSum_iff.mpr hp
  have hxv := pairXV.hasSum_iff.mpr hp
  have hyv := (pairYV e).hasSum_iff.mpr hp
  have ht := ((hxy.add hxv).add hyv).mul_left (chi β ^ ((7:ℝ)/4))
  rw [show A^2+A^2+A^2=3*A^2 by ring] at ht
  have hmain := majorant_bounded (G_nonneg hβ) hs (singularPower_bound hβ hs) e
  refine hasSum_le ?_ hmain.hasSum ht
  rintro ⟨x,y⟩
  have h := triple_pointwise (G_nonneg hβ x) (G_nonneg hβ (y-e)) (G_nonneg hβ (x-y))
  change singularPower β (x-y) * (G β (x-0) * G β (y-e)) ≤
    chi β ^ ((7:ℝ)/4) * (f x*f (y-e) + f x*f (x-y) + f (y-e)*f (x-y))
  rw [sub_zero,singularPower,singular,Real.mul_rpow (chi_pos hβ hs).le (G_nonneg hβ _)]
  exact (le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (chi_pos hβ hs).le ((7:ℝ)/4)))

theorem singular_power_mass (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (e : Site) : testMass (majorant (G β)) (singularPower β) e ≤
      (3 * (powerBudget I)^2) * chi β ^ 2 := by
  have hc := chi_pos hβ hs
  have h1 := pow_le_pow_left₀ (tsum_nonneg (powerG_nonneg hβ)) (fractional_sum hβ hs hir) 2
  refine (triple_sum hβ hs e).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 3))
    (Real.rpow_nonneg hc.le ((7:ℝ)/4))).trans_eq ?_)
  have he : chi β ^ ((7:ℝ)/4) * (chi β ^ ((1:ℝ)/8))^2 = chi β ^ 2 := by
    rw [←Real.rpow_mul_natCast hc.le,←Real.rpow_add hc]
    norm_num
  rw [mul_pow,←he]
  ring

theorem singular_power_avg (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I) :
    unrestrictedEndpoint β (singularPower β) ≤ 3 * (powerBudget I)^2 := by
  let M := 3 * (powerBudget I)^2 * chi β ^ 2
  have hd : directions (testMass (majorant (G β)) (singularPower β)) ≤ 8*M := by
    rw [← directions_const]
    exact directions_mono fun e => singular_power_mass hβ hs hir e
  rw [unrestrictedEndpoint,div_le_iff₀ (endpoint_den_pos hβ hs)]
  exact hd.trans_eq (by unfold M; ring)

end
end IsingLattice.Spectral
