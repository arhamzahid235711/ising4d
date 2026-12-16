import Ising4D.formal.PalmLocalScale
import Ising4D.formal.GridTerminal
import Ising4D.formal.PalmDetections

/-!
# Error budget for inverse moments with local paths

Scale the additive comparison errors by the square of the
requested ordinary spin bubble. No power beyond two is required.
-/

namespace IsingLattice.PalmEstimate

open Finset Filter Real
open scoped Classical Topology
noncomputable section

variable {β A C K a d ε : ℝ} {L r U n : ℕ}
open Thermal
variable {t : ℝ}

variable {M R W : ℕ} {δ σ : ℝ}

open Cylinder

theorem local_price : ∃ b : ℝ, ∀ {δ : ℝ} {W U M : ℕ},
    LocalScales δ W U M → b ≤ log U → Grid.logPrice U M ≤ 1/(log U)^2 := by
  let ε := (1:ℝ)/2
  have he : 0 < ε := by unfold ε; norm_num
  obtain ⟨b,hb⟩ := eventually_atTop.mp (eventually_power (show 0 < ε/4/2 by positivity)
    (20*(0+(4/ε+1))*armCost 0 Grid.decayRate/(ε/4)))
  refine ⟨b,?_⟩
  intro δ W U M hs hu
  have hL : 1 ≤ log U := by linarith only [hs.large]
  have hJ := hL.trans hs.log_mono
  have hP : 0 < log M := zero_lt_one.trans_le hJ
  have hG := (rpow_nonneg hP.le _).trans hs.gap
  have hg : (log M)^ε ≤ 5*gapCost 0*logGap U M := by
    refine hs.gap.trans ?_
    exact le_mul_of_one_le_left hG (by norm_num [gapCost])
  refine (arm_polynomial le_rfl Grid.decayRate_pos he hP hG hg
    (hb (log M) (hu.trans hs.log_mono))).trans ?_
  apply one_div_le_one_div_of_le (by have := hs.large; positivity)
  refine (pow_le_pow_left₀ (by linarith only [hL]) hs.log_mono 2).trans ?_
  rw [← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le hJ (by norm_num [ε])

theorem local_detector : ∃ b : ℝ, ∀ {δ K : ℝ} {W L U M : ℕ}, LocalScales δ W U M →
    b ≤ log U → 0 ≤ K → 0 < L → L ≤ W →
    K*pathProfile L U ≤ K*2^16 * (1/(log U)^2) := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp (eventually_power (show 0 < (1:ℝ)/2 by norm_num)
    (20*(((16:ℕ):ℝ)+((2:ℕ):ℝ))*1/1))
  refine ⟨b,?_⟩
  intro δ K W L U M hs hu hk hL hl
  have hU : 2 ≤ U := by have := hs.mid; have := hs.low; omega
  have hg : 0 < log U := by linarith only [hs.large]
  have h₁ : log L ≤ log W := log_le_log (by positivity) (by exact_mod_cast hl)
  have h₂ := ratio_half (show 0 < (L:ℝ) by positivity) (show 0 < (U:ℝ) by positivity)
    (show log U/5 ≤ log U-log L by linarith only [hs.upper,hg,h₁])
  have h₃ := gap_exponential hg (show (0:ℝ) < 1 by norm_num) (show (0:ℝ) < 1 by norm_num)
    (show (0:ℝ) ≤ ((16:ℕ):ℝ) by norm_num) (show (0:ℝ) ≤ ((2:ℕ):ℝ) by norm_num)
    (show (log U)^(1:ℝ) ≤ 1 * log U by simp) (hb _ hu)
  rw [rpow_natCast _ 2] at h₃
  refine (path_profile_upper hk le_rfl hU).trans ?_
  rw [mul_assoc (K*2^16)]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans h₃)
    (by positivity)

/-- Cost of two localization failures and four changes of law. -/
def detectorCost (K : ℝ) := 2*(K*2^16)+4

theorem detectorCost_nonneg (hK : 0 ≤ K) : 0 ≤ detectorCost K := by
  unfold detectorCost
  positivity

theorem local_error : ∃ b : ℝ, ∀ {δ K : ℝ} {W L U M : ℕ}, LocalScales δ W U M →
    b ≤ log U → 0 ≤ K → 0 < L → L ≤ W →
    2*(K*pathProfile L U)+4*Grid.logPrice U M ≤ detectorCost K * (1/(log U)^2) := by
  obtain ⟨b,hb⟩ := local_price
  obtain ⟨b',hb'⟩ := local_detector
  refine ⟨max b b',?_⟩
  intro δ K W L U M hs hu hk hL hl
  obtain ⟨hu₁,hu₂⟩ := max_le_iff.mp hu
  unfold detectorCost
  linarith only [hb hs hu₁,hb' hs hu₂ hk hL hl]

def localTailCost (A K δ σ : ℝ) :=
  A*(localCost δ)^σ + detectorCost K*(localCost δ*(2*localGrowth))^2

theorem localTailCost_nonneg (hA : 0 ≤ A) (hK : 0 ≤ K) (hd : 0 < δ) (σ : ℝ) :
    0 ≤ localTailCost A K δ σ := by
  have hd' := detectorCost_nonneg hK
  have hc := zero_le_one.trans (localCost_one hd)
  unfold localTailCost
  positivity

/-- The same estimate with any positive normalisation b between 1 and C B_L. -/
theorem local_absorb {u x b e J : ℝ} (hd : 0 < δ) (hσ : 0 ≤ σ) (hσ' : σ < 2)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hu : 1 ≤ u) (hJ : 0 < J) (hx : 1 ≤ x)
    (hb : 1 ≤ b) (hb' : b ≤ localCost δ*x) (hx' : x ≤ 2*localGrowth*J)
    (he : e ≤ detectorCost K * (1/J^2)) :
    A*(u/x)^σ+e ≤ localTailCost A K δ σ * (u/b)^σ := by
  have hu' := zero_lt_one.trans_le hu
  have hb₀ := zero_lt_one.trans_le hb
  have hx₀ := zero_lt_one.trans_le hx
  have hq := detectorCost_nonneg hK
  have hc := zero_lt_one.trans_le (localCost_one hd)
  let C := localCost δ * (2*localGrowth)
  have hC : b ≤ C*J := by
    rw [show C*J = localCost δ*(2*localGrowth*J) by unfold C; ring]
    exact hb'.trans (mul_le_mul_of_nonneg_left hx' hc.le)
  rw [localTailCost,add_mul]
  refine add_le_add ?_ (he.trans ?_)
  · rw [mul_assoc,← mul_rpow hc.le (by positivity)]
    apply mul_le_mul_of_nonneg_left _ hA
    apply rpow_le_rpow (by positivity) _ hσ
    rw [← mul_div_assoc]
    exact (div_le_div_iff₀ hx₀ hb₀).mpr
      (by linarith only [mul_le_mul_of_nonneg_left hb' hu'.le])
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hq
    rw [div_rpow hu'.le hb₀.le,← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h₁ := (rpow_le_rpow_of_exponent_le hb hσ'.le).trans
      (le_of_eq (rpow_two b))
    have h₂ := pow_le_pow_left₀ hb₀.le hC 2
    rw [mul_pow] at h₂
    have h₃ := one_le_rpow hu hσ
    change 1*b^σ ≤ C^2*u^σ*J^2
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃
      (show 0 ≤ C^2*J^2 by positivity)]

end
end IsingLattice.PalmEstimate
