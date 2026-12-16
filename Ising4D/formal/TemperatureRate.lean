import Ising4D.formal.TemperatureCylinder
import Ising4D.formal.GridSeparation

/-!
# Relative temperature errors under separated radii

Costs are bounded by fixed coefficients times 1/D. The spatial
assumptions involve only the full graph at the upper endpoint.
-/

namespace IsingLattice.Temperature
noncomputable section
open IsingCurrent IsingCurrent.Hellinger CurrentSwitch Finset Real Filter
open IsingLattice.Cylinder
open scoped Classical Topology

variable {m R D Y : ℕ} {β γ B C c : ℝ}

structure Band (β γ B C c : ℝ) (m R D Y : ℕ) : Prop where
  top : 0 < γ
  nonneg : 0 ≤ β
  le : β ≤ γ
  gap : GapScale γ B C m R
  coarse : CoarseSpin γ c (2*m)
  pos : 0 < c
  separation : Grid.Separation D Y
  room : D * (2*m) ≤ R
  end_le : 2*R ≤ Y
  last : D*R ≤ Y
  temperature : (γ-β) * (Y:ℝ)^2 ≤ 1

def sourceFactor (C : ℝ) := 8 * bubbleBudget C

def eFactor (B C c : ℝ) := 4 * hitExitFactor B C / c

def dFactor (C c : ℝ) := 4 * sourceFactor C / c

def heatFactor (γ C : ℝ) := (sourceFactor C + γ⁻¹) * 324

def totalFactor (γ B C c : ℝ) :=
  2 * (eFactor B C c + 2 * neutralFactor B C) + 2 * √(dFactor C c + heatFactor γ C)

theorem hitFactor_nonneg (hb : 0 ≤ B) : 0 ≤ hitExitFactor B C :=
  mul_nonneg (windowFactor_nonneg hb) (sq_nonneg _)

theorem sourceFactor_pos (hc : 0 ≤ C) : 0 < sourceFactor C :=
  mul_pos (by norm_num) (bubbleBudget_pos hc)

variable (u : Band β γ B C c m R D Y)
include u

theorem Band.low : 0 < m := u.gap.small.pos
theorem Band.high : 0 < R := u.gap.large.pos
theorem Band.dilation : (1:ℝ) ≤ D := by exact_mod_cast u.separation.positive
theorem Band.dilation_pos : 0 < (D:ℝ) := zero_lt_one.trans_le u.dilation
theorem Band.upper_le : R ≤ Y := le_trans (by omega : R ≤ 2*R) u.end_le
theorem Band.first_le : 2*m ≤ Y :=
  (Nat.le_mul_of_pos_left _ u.separation.positive).trans (u.room.trans u.upper_le)

theorem Band.log_bound :
    1 + log (2*(R:ℝ)+1) ≤ (1 + log (2+(Y:ℝ)))^8 := by
  have hx : 2*(R:ℝ) ≤ (Y:ℝ) := by exact_mod_cast u.end_le
  have h := log_le_log (by positivity : 0 < 2*(R:ℝ)+1)
    (by linarith : 2*(R:ℝ)+1 ≤ 2+(Y:ℝ))
  exact (add_le_add_left h 1).trans
    (le_self_pow₀ (le_add_of_nonneg_right (Grid.log_nonnegative Y)) (by decide : 8 ≠ 0))

theorem Band.temperature_small : (γ-β) * (R:ℝ)^2 ≤ 1 / D := by
  have hd := u.dilation
  have h : (D:ℝ)*R ≤ Y := by exact_mod_cast u.last
  apply (le_div_iff₀ u.dilation_pos).mpr
  have ht : (R:ℝ)^2 * D ≤ (Y:ℝ)^2 := by
    have hu := mul_le_mul_of_nonneg_left (le_self_pow₀ hd (by decide : 2 ≠ 0)) (sq_nonneg (R:ℝ))
    exact hu.trans ((mul_comm _ _).le.trans (by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h _))
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr u.le)).trans u.temperature

theorem Band.heat_le : heatLoss β γ C R ≤ heatFactor γ C / D := by
  have hd := u.dilation_pos
  have hg := u.top
  have hk := sourceFactor_pos u.gap.ir_nonneg
  have htp := sub_nonneg.mpr u.le
  have hR : (1:ℝ) ≤ R := by exact_mod_cast u.high
  have hv : volume R ≤ 324 * (R:ℝ)^4 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(R:ℝ)+1)
      (by linarith : 2*(R:ℝ)+1 ≤ 3*R) 4
    unfold volume
    linarith only [h]
  have hl : load C R + γ⁻¹ ≤ (sourceFactor C + γ⁻¹) * D := by
    have hj : 1 + log (2*(R:ℝ)+1) ≤ D :=
      u.log_bound.trans ((pow_le_pow_right₀ (le_add_of_nonneg_right (Grid.log_nonnegative Y))
        (by decide : 8 ≤ 16)).trans u.separation.logarithm)
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hj hk.le)
      (le_mul_of_one_le_right (inv_nonneg.mpr hg.le) u.dilation)
  unfold heatLoss heatFactor
  calc
    _ ≤ (γ-β)^2 * ((sourceFactor C + γ⁻¹)*D) * (324*(R:ℝ)^4) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hl (sq_nonneg _)) hv (volume_pos R).le
        (by positivity)
    _ = ((γ-β)*(R:ℝ)^2)^2 * ((sourceFactor C + γ⁻¹)*D*324) := by ring
    _ ≤ (1/(D:ℝ))^2 * ((sourceFactor C + γ⁻¹)*D*324) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) u.temperature_small 2)
        (by positivity)
    _ = _ := by field_simp; ring

/-- The denominator need not be the mass of the reduced graph. -/
theorem Band.relative {v W K P : ℝ} (hv : 0 ≤ v)
    (hc : c ≤ v * (1+((2*m:ℕ):ℝ))^2 * log (2+((2*m:ℕ):ℝ)))
    (hw : 0 ≤ W) (hk : 0 ≤ K) (hp : 0 ≤ P)
    (h : W ≤ K*P/(R:ℝ)^2)
    (hl : log (2+((2*m:ℕ):ℝ))*P ≤ D) :
    W ≤ v * (4*K/c/D) := by
  have ht := u.separation.squared (show 0 < 2*m by have := u.low; omega) u.room hl
  have hm : (1:ℝ) ≤ ((2*m:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 2*m by have := u.low; omega)
  have hs : (1+((2*m:ℕ):ℝ))^2 ≤ 4*((2*m:ℕ):ℝ)^2 := by nlinarith
  have hlog := Grid.log_nonnegative (2*m)
  apply le_of_mul_le_mul_right _ u.pos
  calc
    _ ≤ W * (v * (1+((2*m:ℕ):ℝ))^2 * log (2+((2*m:ℕ):ℝ))) :=
      mul_le_mul_of_nonneg_left hc hw
    _ ≤ K*P/(R:ℝ)^2 * (v * (4*((2*m:ℕ):ℝ)^2) * log (2+((2*m:ℕ):ℝ))) := by
      gcongr
    _ = 4*K*v * (((2*m:ℕ):ℝ)^2 * (log (2+((2*m:ℕ):ℝ))*P)/(R:ℝ)^2) := by ring
    _ ≤ 4*K*v * (1/D) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by have := u.pos; have := u.dilation_pos; field_simp; ring

theorem Band.lower {z : Site} (hz : maxRadius z ≤ 2*m) :
    c ≤ G γ z * (1+((2*m:ℕ):ℝ))^2 * log (2+((2*m:ℕ):ℝ)) := by
  have hx := G_nonneg u.top.le z
  have hl := Grid.log_nonnegative (maxRadius z)
  exact (u.coarse z hz).trans (by gcongr)

theorem Band.exit_le {z : Site} (hz : maxRadius z ≤ 2*m) :
    exitLoss B C R ≤ G γ z * (eFactor B C c / D) := by
  have hp := Grid.crossing_nonnegative R
  have hk := hitFactor_nonneg (C := C) u.gap.tail_nonneg
  exact u.relative (G_nonneg u.top.le z) (u.lower hz)
    (div_nonneg (mul_nonneg hk hp) (sq_nonneg _)) hk hp le_rfl
    (u.separation.product (Grid.log_upper u.first_le) u.upper_le)

theorem Band.source_le {z : Site} (hz : maxRadius z ≤ 2*m) :
    (γ - β) * load C R ≤ G γ z * (dFactor C c / D) := by
  have hk := (sourceFactor_pos u.gap.ir_nonneg).le
  have hp : 0 ≤ 1 + log (2*(R:ℝ)+1) :=
    add_nonneg zero_le_one (log_nonneg (le_add_of_nonneg_left (by positivity)))
  apply u.relative (G_nonneg u.top.le z) (u.lower hz)
    (mul_nonneg (sub_nonneg.mpr u.le) (load_pos u.gap.ir_nonneg R).le) hk hp
  · have ht := u.temperature_small.trans (one_div_le_one_div_of_le zero_lt_one u.dilation)
    rw [div_one] at ht
    have hR : 0 < (R:ℝ) := by exact_mod_cast u.high
    apply (le_div_iff₀ (sq_pos_of_pos hR)).mpr
    rw [mul_right_comm]
    exact mul_le_of_le_one_left (mul_nonneg hk hp) ht
  · have h := mul_le_mul (Grid.log_upper u.first_le) u.log_bound hp
      (pow_nonneg (add_nonneg zero_le_one (Grid.log_nonnegative Y)) 8)
    rw [← pow_add] at h
    exact h.trans u.separation.logarithm

theorem Band.price_le :
    price β γ B C m R (eFactor B C c / D) (dFactor C c / D) ≤
      totalFactor γ B C c / √(D:ℝ) := by
  have hk := sourceFactor_pos u.gap.ir_nonneg
  have hc := u.pos
  have hf := hitFactor_nonneg (C := C) u.gap.tail_nonneg
  have he : 0 ≤ eFactor B C c := by unfold eFactor; positivity
  have hd : 0 ≤ dFactor C c := by unfold dFactor; positivity
  have hn := neutralFactor_nonneg u.gap.tail_nonneg u.gap.ir_nonneg
  have h₁ := u.separation.gap u.gap.tail_nonneg u.gap.ir_nonneg
    u.low ((Nat.mul_le_mul_left D (by omega : m ≤ 2*m)).trans u.room) u.upper_le
  have hs : √(D:ℝ) ≤ D := sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,
    le_self_pow₀ u.dilation (by decide : 2 ≠ 0)⟩
  unfold price totalFactor
  rw [add_div]
  apply add_le_add
  · apply le_trans _ (div_le_div_of_nonneg_left (by positivity) (sqrt_pos_of_pos u.dilation_pos) hs)
    rw [mul_div_assoc,add_div,mul_div_assoc]
    gcongr
  · have hg := u.top
    have ht : 0 ≤ heatFactor γ C := by unfold heatFactor; positivity
    rw [mul_div_assoc,← sqrt_div (by positivity : 0 ≤ dFactor C c + heatFactor γ C)]
    rw [add_div]
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (add_le_add_left u.heat_le _)) zero_le_two

theorem Band.source (o a y : Site) (ha : maxRadius (a-o) ≤ m) (hy : maxRadius (y-o) ≤ m) :
    FreeSource o m R β γ B C (pair a y) (G γ (y-a)) (eFactor B C c / D) (dFactor C c / D) := by
  have hz : maxRadius (y-a) ≤ 2*m := by
    have h := maxRadius_triangle a o y
    rw [maxRadius_symm o a] at h
    omega
  exact Or.inr ⟨a,y,rfl,ha,hy,le_rfl,u.exit_le hz,u.source_le hz⟩

end
end IsingLattice.Temperature
