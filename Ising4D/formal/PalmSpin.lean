import Ising4D.formal.PalmSlide
import Ising4D.formal.MMS

/-!
# The two spin inputs from one sliding inequality

For an outer point at distance at least m, every spin value within
the box of radius floor(m/4) is at least its value. This is a
direct use of the two lattice MMS inequalities. It gives the
pointwise and the relative shell bounds by the same averaging.
-/

namespace IsingLattice.PalmEstimate

open Finset Filter Real
open scoped Classical Topology
noncomputable section

variable {β A C K a d ε : ℝ} {L r U n : ℕ}

variable {T : ℝ} {m : ℕ}

theorem spin_pointwise (hβ : 0 ≤ β) (hm : 0 < m) {x : Site} (hx : m ≤ maxRadius x) :
    (m:ℝ)^2*G β x ≤ 81*normalizedSpin β m := by
  have h₁ : (m:ℝ)^4 ≤ 81*((box (m/4)).card:ℝ) := by
    rw [box_card]
    have h₂ : m ≤ 3*(2*(m/4)+1) := by omega
    have h₃ := Nat.pow_le_pow_left h₂ 4
    rw [mul_pow] at h₃
    exact_mod_cast h₃
  have h₂ : ∑ _y ∈ box (m/4), G β x ≤ spinSum β m := by
    calc
      _ ≤ ∑ y ∈ box (m/4), G β y := by
        refine sum_le_sum fun y hy => ?_
        exact (mms_upper hβ x).trans (mms_lower hβ y _
          ((l1_le_of_mem_box hy).trans ((Nat.mul_div_le m 4).trans hx))).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (box_mono (Nat.div_le_self m 4))
        fun _ _ _ => G_nonneg hβ _
  rw [sum_const,nsmul_eq_mul] at h₂
  rw [normalizedSpin,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [h₂,mul_le_mul_of_nonneg_right h₁ (G_nonneg hβ x)]

theorem spin_shell (hβ : 0 ≤ β) (hm : 0 < m) :
    bubble (G β) (2*m) - bubble (G β) m ≤ (625*81^2)*normalizedSpin β m^2 := by
  let S := box (2*m) \ box m
  have hs : ∑ x ∈ S, G β x^2 = bubble (G β) (2*m) - bubble (G β) m :=
    eq_sub_iff_add_eq.mpr (sum_sdiff (box_mono (by omega)))
  rw [← hs,← mul_le_mul_left (show 0 < (m:ℝ)^4 by positivity),mul_sum]
  calc
    _ ≤ ∑ _x ∈ S, (81*normalizedSpin β m)^2 := by
      refine sum_le_sum fun x hx => ?_
      have he := mt maxRadius_le.mp (mem_sdiff.mp hx).2
      rw [show (m:ℝ)^4 = ((m:ℝ)^2)^2 by ring,← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (G_nonneg hβ x))
        (spin_pointwise hβ hm (lt_of_not_ge he).le) 2
    _ = (S.card:ℝ)*(81*normalizedSpin β m)^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (5*(m:ℝ))^4*(81*normalizedSpin β m)^2 :=
      mul_le_mul_of_nonneg_right (shell_card hm) (sq_nonneg _)
    _ = _ := by ring

def pointCost (T : ℝ) := 1 + 4*81^2*T
def slideCost (T : ℝ) := 2/log 2*((625*81^2)*200*T^2)

theorem slideCost_nonneg (T : ℝ) : 0 ≤ slideCost T := by
  have h := log_pos (by norm_num : (1:ℝ)<2)
  unfold slideCost
  positivity

theorem SlidingIR.point (h : SlidingIR β T) (hβ : 0 ≤ β) (hT : 0 ≤ T) :
    InfraredMajorant β (pointCost T) := by
  intro x
  let m := maxRadius x
  change G β x*(1+(m:ℝ))^2 ≤ _
  unfold pointCost
  by_cases hm : m = 0
  · rw [hm,Nat.cast_zero,add_zero,one_pow,mul_one]
    linarith only [G_le_one hβ x,hT]
  have hp : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
  have hp' : (1:ℝ) ≤ m := by exact_mod_cast hp
  have h₁ := spin_pointwise hβ hp (show m ≤ maxRadius x from le_rfl)
  have h₂ := (h le_rfl hp).trans (mul_le_mul_of_nonneg_left (spin_one hβ) hT)
  have h₃ := pow_le_pow_left₀ (by positivity : 0 ≤ 1+(m:ℝ))
    (show 1+(m:ℝ) ≤ 2*m by linarith) 2
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (G_nonneg hβ x)]

theorem SlidingIR.slide (h : SlidingIR β T) (hβ : 0 ≤ β) :
    Slide β (slideCost T) := by
  apply slide_from_shell (by positivity)
  intro L m hL hm
  have hx := log_nonneg (show (1:ℝ) ≤ L by exact_mod_cast show 1 ≤ L by omega)
  have hs := mul_le_mul_of_nonneg_right (spin_shell hβ (show 0 < m by omega)) hx
  linarith only [hs,spin_log_bound hβ h hL hm]

end
end IsingLattice.PalmEstimate
