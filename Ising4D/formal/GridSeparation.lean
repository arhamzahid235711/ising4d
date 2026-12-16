import Ising4D.formal.GridPlan

/-!
# Numerical prices of separated radii

The common dilation D dominates the sixteenth power of a logarithm.
Every neutral crossing, exit and return consequently retains an
inverse D, even after summing all the marked weights.
-/

namespace IsingLattice.Grid

noncomputable section

open Real

structure Separation (D M : ℕ) : Prop where
  positive : 1 ≤ D
  logarithm : (1+log (2+(M:ℝ)))^16 ≤ D

variable {B C c F H P : ℝ} {D M x y : ℕ}

theorem log_nonnegative (M : ℕ) : 0 ≤ log (2+(M:ℝ)) :=
  log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M])

theorem Separation.log_le (u : Separation D M) :
    log (2+(M:ℝ)) ≤ D := by
  have h := le_add_of_nonneg_right (a := (1:ℝ)) (log_nonnegative M)
  exact (le_add_of_nonneg_left zero_le_one).trans
    ((le_self_pow₀ h (by decide : 16 ≠ 0)).trans u.logarithm)

theorem log_upper (hx : x ≤ M) : log (2+(x:ℝ)) ≤ (1+log (2+(M:ℝ)))^8 := by
  have h := le_add_of_nonneg_right (a := (1:ℝ)) (log_nonnegative M)
  have h' := log_le_log (by positivity) (add_le_add_left (Nat.cast_le.mpr hx : (x:ℝ) ≤ M) 2)
  exact (h'.trans (le_add_of_nonneg_left zero_le_one)).trans
    (le_self_pow₀ h (by decide : 8 ≠ 0))

theorem crossing_upper (hx : x ≤ M) : crossingLog x ≤ (1+log (2+(M:ℝ)))^8 := by
  rw [crossingLog,add_comm (x:ℝ)]
  apply pow_le_pow_left₀ (log_nonnegative x)
  exact (log_le_log (by positivity) (add_le_add_left (Nat.cast_le.mpr hx) 2)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem crossing_nonnegative (x : ℕ) : 0 ≤ crossingLog x := by
  rw [crossingLog,add_comm (x:ℝ)]
  exact pow_nonneg (log_nonnegative x) _

theorem Separation.product (u : Separation D M) {z : ℝ}
    (hz : z ≤ (1+log (2+(M:ℝ)))^8) (hy : y ≤ M) :
    z * crossingLog y ≤ D := by
  have h := log_nonnegative M
  have hu := mul_le_mul hz (crossing_upper hy) (crossing_nonnegative _) (by positivity)
  rw [← pow_add] at hu
  exact hu.trans u.logarithm

theorem Separation.crossing (u : Separation D M) (hx : x ≤ M) :
    crossingLog x ≤ D := by
  have h := le_add_of_nonneg_right (a := (1:ℝ)) (log_nonnegative M)
  simpa using u.product (one_le_pow₀ h (n := 8)) hx

theorem Separation.squared (u : Separation D M) {A : ℝ}
    (hx : 0 < x) (hy : D*x ≤ y) (ha : A ≤ D) :
    (x:ℝ)^2 * A / (y:ℝ)^2 ≤ 1 / (D:ℝ) := by
  have hd : 0 < (D:ℝ) := by exact_mod_cast u.positive
  have hx' : 0 < (x:ℝ) := by exact_mod_cast hx
  have hy' : (D:ℝ)*x ≤ y := by exact_mod_cast hy
  have hy'' := lt_of_lt_of_le (mul_pos hd hx') hy'
  apply (div_le_div_iff₀ (by positivity) hd).mpr
  have hh := pow_le_pow_left₀ (by positivity) hy' 2
  linarith only [hh,mul_le_mul_of_nonneg_left ha (show 0 ≤ (x:ℝ)^2 * D by positivity)]

theorem Separation.gap (u : Separation D M) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hx : 0 < x) (hy : D*x ≤ y) (hy' : y ≤ M) :
    gapError B C x y ≤ neutralFactor B C / D := by
  have hm := (Nat.le_mul_of_pos_left x u.positive).trans (hy.trans hy')
  have hv := u.squared hx hy (u.product (crossing_upper hm) hy')
  rw [gapError,mul_assoc ((x:ℝ)^2)]
  exact (mul_le_mul_of_nonneg_left hv (neutralFactor_nonneg hB hC)).trans_eq (by ring)

theorem Separation.small_return (u : Separation D M) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hF : F ≤ 2)
    (hx : 0 < x) (hy : D*x ≤ y) (hy' : y ≤ M) :
    windowFactor B * (144*C*F) * ((x:ℝ)^2 * crossingLog x) / (1+(y:ℝ))^2 ≤
      windowFactor B * (144*C*2) / D := by
  have hm := (Nat.le_mul_of_pos_left x u.positive).trans (hy.trans hy')
  have hv := u.squared hx (hy.trans (Nat.le_succ y)) (u.crossing hm)
  rw [Nat.cast_succ,add_comm (y:ℝ)] at hv
  have hw := windowFactor_nonneg hB
  rw [mul_div_assoc]
  have hu := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF
    (show 0 ≤ 144*C by positivity)) hw
  have h₀ := crossing_nonnegative x
  exact (mul_le_mul hu hv (by positivity) (by positivity)).trans_eq (by ring)

theorem Separation.small_exit (u : Separation D M)
    (hB : 0 ≤ B) (hc : 0 < c) (hF : F ≤ 2)
    (hx : 0 < x) (hy : D*x ≤ y) (hy' : y ≤ M) :
    weightCost c x * (hitExitFactor B C * crossingLog y / (y:ℝ)^2) * F ≤
      (128 / c * hitExitFactor B C * 2) / D := by
  have hm := (Nat.le_mul_of_pos_left x u.positive).trans (hy.trans hy')
  have hv := u.squared hx hy (u.product (log_upper hm) hy')
  have hw : 0 ≤ hitExitFactor B C :=
    mul_nonneg (windowFactor_nonneg hB) (sq_nonneg _)
  have hl := log_nonnegative x
  have h₀ := crossing_nonnegative y
  have hs : (1+(x:ℝ))^2 ≤ 4*(x:ℝ)^2 := by
    have hx' : (1:ℝ) ≤ x := by exact_mod_cast hx
    nlinarith
  have hg := mul_le_mul_of_nonneg_right hs
    (show 0 ≤ (log (2+(x:ℝ)) * crossingLog y) / (y:ℝ)^2 by positivity)
  have h₁ : weightCost c x * (hitExitFactor B C * crossingLog y / (y:ℝ)^2) ≤
      128 / c * hitExitFactor B C / D := by
    have h₂ : (1+(x:ℝ))^2 * (log (2+(x:ℝ)) * crossingLog y / (y:ℝ)^2) ≤
        4*(1/(D:ℝ)) := by
      apply hg.trans
      convert mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 4) using 1
      ring
    unfold weightCost
    convert mul_le_mul_of_nonneg_left h₂ (by positivity :
      0 ≤ 32/c * hitExitFactor B C) using 1 <;> ring
  have ha : 0 ≤ weightCost c x * (hitExitFactor B C * crossingLog y / (y:ℝ)^2) := by
    unfold weightCost
    positivity
  apply (mul_le_mul_of_nonneg_left hF ha).trans
  exact (mul_le_mul_of_nonneg_right h₁ (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem Separation.near (u : Separation D M) (hC : 0 ≤ C)
    (hH : 0 ≤ H) (hP : H*(M:ℝ)^2 ≤ P)
    (hx : 0 < x) (hy : D*x ≤ M) :
    nearCharge C H x ≤ 241*C*P/D := by
  have hd : (1:ℝ) ≤ D := by exact_mod_cast u.positive
  have hx' : (1:ℝ) ≤ x := by exact_mod_cast hx
  have hy' : (D:ℝ)*x ≤ M := by exact_mod_cast hy
  have h₁ := pow_le_pow_left₀ (by positivity) hy' 2
  have h₂ := mul_le_mul_of_nonneg_right (le_self_pow₀ hd (by decide : 2 ≠ 0))
    (sq_nonneg (x:ℝ))
  have hv : H*((D:ℝ)*x^2) ≤ P :=
    (mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂] :
      (D:ℝ)*x^2 ≤ (M:ℝ)^2) hH).trans hP
  have h₃ : 1+40*(2*(x:ℝ))*(2*x+1) ≤ 241*(x:ℝ)^2 := by nlinarith
  apply (le_div_iff₀ (zero_lt_one.trans_le hd)).mpr
  unfold nearCharge
  linarith only [mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ H*C*D),
    mul_le_mul_of_nonneg_left hv hC]

end
end IsingLattice.Grid
