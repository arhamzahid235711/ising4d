import Ising4D.formal.PalmLower
import Ising4D.formal.PalmScales

/-!
# A common observation radius for local intersections

For M = ⌊s⌋ and U = ⌊s^δ⌋, all radii R ≤ U can use the same
detector of size U. Count global visits only in min(R,W), where
W = ⌊√U⌋. The terminal comparison uses the gap U to M.
-/

namespace IsingLattice.PalmEstimate

open Finset Filter Real
open scoped Classical Topology
noncomputable section

variable {β A C K a d ε : ℝ} {L r U n : ℕ}
open Thermal
variable {t : ℝ}

variable {M R W : ℕ} {δ σ : ℝ}

/-- Simultaneous comparisons needed by the local detector. -/
structure LocalScales (δ : ℝ) (W U M : ℕ) : Prop where
  pos : 0 < δ
  low : 2 ≤ W
  mid : 2*W ≤ U
  high : U < M
  gap : (log M)^((1:ℝ)/2) ≤ logGap U M
  growth : δ/2 * log M ≤ log U
  lower : log U/4 ≤ log W
  upper : log W ≤ log U/2
  large : 4 ≤ log U

private theorem large_gap {J x : ℝ} (hd : 0 < δ) (hd' : δ < 1)
    (hJ : 4 ≤ J) (hx : x ≤ δ*(J+1)) (hg : (2/(1-δ))^2 ≤ J) :
    x < J ∧ J^((1:ℝ)/2) ≤ min (J-x) (J/2) := by
  have hp : 0 < 1-δ := by linarith
  have hj : 0 ≤ J := by linarith
  have h : 2 ≤ sqrt J := (le_sqrt (by norm_num) hj).mpr (by linarith)
  have h' := (div_le_iff₀ hp).mp ((le_sqrt (by positivity) hj).mpr hg)
  have h₁ := mul_le_mul_of_nonneg_left h' (sqrt_nonneg J)
  have h₂ := mul_le_mul_of_nonneg_left h (sqrt_nonneg J)
  rw [← sqrt_eq_rpow]
  have h₃ := mul_self_sqrt hj
  have h₄ : 2*sqrt J ≤ J*(1-δ) := by
    rw [← mul_assoc,h₃] at h₁
    linarith only [h₁]
  refine ⟨by linarith,le_min (by linarith) (by linarith)⟩

theorem local_scales (hd : 0 < δ) (hd' : δ < 1) (b : ℝ) :
    ∀ᶠ s : ℝ in atTop, ∃ W : ℕ, LocalScales δ W ⌊s^δ⌋₊ ⌊s⌋₊ ∧ b ≤ log ⌊s^δ⌋₊ := by
  filter_upwards [eventually_gt_atTop (0:ℝ), tendsto_log_atTop.eventually
    (eventually_ge_atTop (max 5 ((2/(1-δ))^2+1))),
    tendsto_log_atTop.eventually (eventually_ge_atTop (max 5 (b+1)/δ))] with s hs h₁ h₂
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₁
  obtain ⟨h₅,h₆⟩ := max_le_iff.mp ((div_le_iff₀ hd).mp h₂)
  obtain ⟨hM,hm,hm'⟩ := rounded_log (show 1 ≤ log s by linarith)
  obtain ⟨hU,hu,hu'⟩ := rounded_log (show 1 ≤ log s * δ by linarith)
  simp only [rounded,exp_log hs] at hM hm hm'
  simp only [rounded,← rpow_def_of_pos hs] at hU hu hu'
  let M := ⌊s⌋₊
  let U := ⌊s^δ⌋₊
  have hJ : 4 ≤ log M := by linarith only [hm,h₃]
  have hL : 4 ≤ log U := by linarith only [hu,h₅]
  obtain ⟨h₇,hgap⟩ := large_gap (x := log U) hd hd' hJ
    (by nlinarith only [hu',mul_le_mul_of_nonneg_left (show log s ≤ log M+1 by
      linarith only [hm]) hd.le]) (by linarith only [hm,h₄])
  obtain ⟨hw,hw₁,hw₂⟩ := rounded_log (show 1 ≤ log U/2 by linarith)
  have hU' : 0 < U := lt_of_lt_of_le (by norm_num) hU
  have hM' : 0 < M := lt_of_lt_of_le (by norm_num) hM
  have hw' := lt_of_lt_of_le (by norm_num : 0 < (2:ℕ)) hw
  refine ⟨rounded (log U/2),⟨hd,hw,?_,lt_from_log hU' hM' h₇,hgap,?_,?_,hw₂,hL⟩,?_⟩
  · have h := ratio_from_log hw' hU' (show (0:ℝ) < 2 by norm_num)
      (by linarith only [hw₂,hL,log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)])
    exact_mod_cast h
  · linarith only [hu,mul_le_mul_of_nonneg_left hm' hd.le,h₅]
  · linarith only [hw₁,hL]
  · linarith only [hu,h₆]

theorem LocalScales.log_mono (hs : LocalScales δ W U M) : log U ≤ log M := by
  have hp : 0 < U := by have := hs.low; have := hs.mid; omega
  exact log_le_log (by positivity) (by exact_mod_cast hs.high.le)

/-- Multiplicative cost for substituting a smaller ordinary bubble. -/
def localCost (δ : ℝ) := 1 + relativeCost * (8/δ)

theorem localCost_one (hd : 0 < δ) : 1 ≤ localCost δ :=
  le_add_of_nonneg_right (mul_nonneg relativeCost_nonneg (by positivity))

theorem LocalScales.bubble (hs : LocalScales δ W U M)
    (hβ : 0 ≤ β) (hc : β ≤ betaC) :
    bubble (G β) M ≤ localCost δ * bubble (G β) W := by
  have hw : 0 < log W := by linarith only [hs.large,hs.lower]
  have hs' : Slide β relativeCost := Sliding.slide hβ hc
  have hd := hs.pos
  have h₁ : log M - log W ≤ (8/δ)*log W := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hd).mpr
    linarith only [hs.growth,hs.lower,mul_nonneg hd.le hw.le]
  have hb : 0 ≤ IsingLattice.bubble (G β) W :=
    le_trans zero_le_one (bubble_one _ (G_zero hβ) _)
  have h₂ := (hs' hs.low (hs.mid.trans hs.high.le)).trans
    (mul_le_mul_of_nonneg_left h₁ (mul_nonneg relativeCost_nonneg hb))
  apply le_of_mul_le_mul_right _ hw
  unfold localCost
  linarith only [h₂]

theorem LocalScales.reduce (hs : LocalScales δ W U M)
    (hβ : 0 ≤ β) (hc : β ≤ betaC) (hR : R ≤ U) :
    IsingLattice.bubble (G β) R ≤ localCost δ * IsingLattice.bubble (G β) (min R W) := by
  rcases le_total R W with h|h
  · rw [min_eq_left h]
    exact le_mul_of_one_le_left (le_trans zero_le_one (bubble_one _ (G_zero hβ) _))
      (localCost_one hs.pos)
  · rw [min_eq_right h]
    exact (bubble_mono _ (hR.trans hs.high.le)).trans (hs.bubble hβ hc)

def localGrowth := growthCost irCost relativeCost

theorem localGrowth_pos : 0 < localGrowth :=
  lt_of_lt_of_le (by norm_num) (growthCost_bounds irCost relativeCost).1

theorem LocalScales.absolute (hs : LocalScales δ W U M)
    (hβ : 0 ≤ β) (hc : β ≤ betaC) (hg : Summable (G β)) :
    IsingLattice.bubble (G β) U ≤ 2*localGrowth*log U := by
  have g : Growth β localGrowth := PalmEstimate.growth hβ hg (Sliding.infrared_at hβ hc)
    relativeCost_nonneg (Sliding.slide hβ hc)
  have h₁ := g.2.1 (show 0 < (1:ℕ) by norm_num)
  rw [mul_one] at h₁
  have h₂ := (g.2.2 (show 2 ≤ (2:ℕ) by norm_num) (show 2*2 ≤ U by
    have := hs.low; have := hs.mid; omega)).1
  have h₃ := mul_nonneg localGrowth_pos.le (log_nonneg (show (1:ℝ) ≤ 2 by norm_num))
  have h₄ := mul_le_mul_of_nonneg_left hs.large localGrowth_pos.le
  norm_num at h₂
  refine (bubble_le_clock hβ hg _).trans ?_
  change mass β U ≤ _
  linarith only [mass_one hβ hg,g.1,h₁,h₂,h₃,h₄]

end
end IsingLattice.PalmEstimate
