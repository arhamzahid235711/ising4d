import Ising4D.formal.PriceLedger
import Ising4D.formal.GestSplit

/-!
# Common scale inputs for both uses of the ordered prices

The target detection offset is b and its hole cutoff has offset a<b.
The lower edge of the intersection band is b+10. The earlier cutoff
and detection offsets are b+50 and b+60. The point comparisons use
b+30 and b+40, outside the entire support of the earlier profiles.
-/

namespace IsingLattice.Narrow
noncomputable section

open Filter Real Thermal Grid PalmEstimate Thermal.Physical
open scoped Topology

variable {a b J t s : ℝ}

structure PriceScales (a b t : ℝ) : Prop where
  small : 0 < smallRadius 3 t ∧ smallRadius 3 t ≤ smallRadius 2 t
  localGap : GapScale betaC 2 irCost (smallRadius 2 t) (smallRadius 1 t)
  originGap : GapScale betaC 2 irCost (radius (b+55) t) (radius (b+52) t)
  room : 4 * radius (b+52) t ≤ radius (b+15) t
  width : smallRadius 2 t ≤ radius (b+52) t
  near : smallRadius 1 t < radius (b+15) t
  holes : radius (b+52) t+1 ≤ radius (b+50) t
  shell : radius (b+15) t + smallRadius 1 t ≤ radius a t ∧
    radius (b+15) t + smallRadius 1 t ≤ radius (b+10) t
  inner : radius (b+50) t+2 ≤ radius (b+40) t ∧ 1 ≤ radius (b+55) t ∧
    radius (b+60) t ≤ radius (b+55) t ∧ radius (b+55) t+2 ≤ radius (b+40) t
  outer : radius (b+40) t ≤ radius (b+30) t ∧
    radius (b+30) t + smallRadius 2 t + 1 ≤ radius (b+15) t


theorem price_scales (ha : 0 < a) (hab : a < b) :
    ∀ᶠ t in 𝓝[>] 0, PriceScales a b t := by
  have hb := ha.trans hab
  have h₁ : (0:ℝ) < 2 := by norm_num
  have h₂ : (2:ℝ) < 3 := by norm_num
  filter_upwards [micro_bounds (show (0:ℝ)<3 by norm_num),
    micro_zero.eventually (radius_order h₁ h₂ 2),
    micro_zero.eventually (radius_order zero_lt_one (show (1:ℝ)<2 by norm_num) 2),
    micro_zero.eventually (gap_scale zero_lt_one (show (1:ℝ)<2 by norm_num)),
    gap_scale (show 0 < b+52 by linarith) (show b+52 < b+55 by linarith),
    micro_order zero_lt_one (show 0 < b+60 by linarith) 2,
    radius_order ha (show a < b+10 by linarith) 2,
    radius_order (show 0 < b+10 by linarith) (show b+10 < b+15 by linarith) 2,
    radius_order (show 0 < b+15 by linarith) (show b+15 < b+30 by linarith) 2,
    radius_order (show 0 < b+30 by linarith) (show b+30 < b+40 by linarith) 2,
    radius_order (show 0 < b+40 by linarith) (show b+40 < b+50 by linarith) 2,
    radius_order (show 0 < b+50 by linarith) (show b+50 < b+52 by linarith) 2,
    radius_order (show 0 < b+52 by linarith) (show b+52 < b+55 by linarith) 2,
    radius_order (show 0 < b+55 by linarith) (show b+55 < b+60 by linarith) 2]
    with t h k l hi ho hs h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  change 2 * smallRadius 3 t ≤ smallRadius 2 t at k
  change 2 * smallRadius 2 t ≤ smallRadius 1 t at l
  have ht := h.1
  exact ⟨⟨by omega,by omega⟩,hi,ho,by omega,by omega,by omega,by omega,
    ⟨by omega,by omega⟩,⟨by omega,by omega,by omega,by omega⟩,⟨by omega,by omega⟩⟩

def localGain (J t : ℝ) :=
  2*(J * pathProfile (smallRadius 3 t) (smallRadius 2 t))

theorem Rapid.localGain (hJ : 0 ≤ J) : Rapid (Narrow.localGain J) :=
  (Poly.const zero_le_two).mul_rapid ((Poly.const hJ).mul_rapid
    (Rapid.path (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)<3)).micro)

theorem mark_gains (hb : 0 < b) (hJ : 0 ≤ J) :
    ∃ U, 0 < U ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      let f := meanReciprocal (betaC-s) (smallRadius 3 t) + localGain J t + 1/B s
      f ≤ U / B s ∧
        2*(f + pinFee b t) + remoteHit b t + 1/B s ≤ U/B s := by
  obtain ⟨V,hV,h⟩ := mark_reciprocal
  refine ⟨2*V+8,by positivity,?_⟩
  filter_upwards [h,price_time,(Rapid.localGain hJ).le_neg 2,(Rapid.pinFee hb).le_neg 2,
    (Rapid.remoteHit hb).le_neg 2] with t hm hT h₁ h₂ h₃ s hs
  have hp := zero_lt_one.trans_le ((hT s hs).large.trans (hT s hs).mono)
  have he := one_div_le_one_div_of_le hp (hT s hs).clock
  have hx : (2*V+8)/B s = 2*(V/B s)+8*(1/B s) := by ring
  have hn : 0 ≤ V/B s := div_nonneg hV hp.le
  have hk : 0 ≤ 1/B s := one_div_nonneg.mpr hp.le
  dsimp only
  constructor <;> linarith only [hx,hm s hs,h₁.2,h₂.2,h₃.2,he,hn,hk]

def scaleLead (U b : ℝ) := rootFactor^2 * shellCost (b+10) * U

theorem scaleLead_pos {U : ℝ} (hU : 0 < U) (hb : 0 < b) :
    0 < scaleLead U b :=
  mul_pos (mul_pos (sq_pos_of_pos rootFactor_pos) (shellCost_pos (by linarith))) hU

theorem scaleLead_eq {U : ℝ} (b t : ℝ) (hs : 0 < B s) :
    rootFactor^2 * (bandMass b t s * (U/B s)) = scaleLead U b * relative t := by
  unfold bandMass scaleLead
  field_simp
  ring

end
end IsingLattice.Narrow
