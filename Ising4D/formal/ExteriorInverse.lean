import Ising4D.formal.ExteriorPrice
import Ising4D.formal.ExteriorSmall
import Ising4D.formal.PinIdentity

/-!
# The inverse cost after moving both roots

First fix t and s, then take the volume large for the selected marks.
All small-number estimates below retain the ordinary bubble of t.
-/

namespace IsingLattice.Gest
noncomputable section
open Finset Filter Real Charges Thermal Narrow PalmEstimate IsingCurrent Price
open IsingLattice.Thermal.Physical
open scoped Classical Topology

variable {S : Finset Site} {K U t s : ℝ}

def localNoise (K t : ℝ) :=
  2 * (K * pathProfile (tiny 3 t) (tiny 2 t)) +
    4 * (layerError t + gapError 2 irCost (tiny 2 t) (tiny 1 t))

theorem localNoise_rapid (hK : 0 ≤ K) : Rapid (localNoise K) := by
  have h₁ := short_rapid (Rapid.path (show (0:ℝ)<2 by norm_num) (show (2:ℝ)<3 by norm_num))
  have h₂ := short_rapid (Rapid.gap zero_lt_one (show (1:ℝ)<2 by norm_num))
  exact ((Poly.const zero_le_two).mul_rapid ((Poly.const hK).mul_rapid h₁)).add
    ((Poly.const (by norm_num : (0:ℝ)≤4)).mul_rapid (layer_rapid.add h₂))

/-- This is the local cost for the actual masked rows at all retained
sites. Each arrival is read in reverse with its original denominator. -/
def SmallVisits (U t s : ℝ) (S : Finset Site) : Prop :=
  let γ := betaC-s
  ∀ v : S, v.val ∈ box (radius 300 t + radius 350 t) →
    (∀ a : S, eligible γ (threshold s) (radius 360 t) (farRadius s) (a.val-v.val) →
      ReverseAt S γ a v (tiny 2 t) (layerError t)) ∧
    pairInverse (markRef S γ v (tiny 2 t)) +
      4 * (layerError t + gapError 2 irCost (tiny 2 t) (tiny 1 t)) ≤ U / B t

theorem reciprocal_short :
    ∃ V, 0 ≤ V ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      meanReciprocal (betaC-s) (tiny 3 t) ≤ V / B t := by
  obtain ⟨V,hV,h⟩ := reciprocal_near
  refine ⟨V*tinyFactor,mul_nonneg hV tinyFactor_pos.le,?_⟩
  filter_upwards [tiny_fraction (show (0:ℝ)<3 by norm_num),eventually_prefix h,
    price_region,price_time] with t hr hh hu hv s hs
  have h₀ := (hu s hs).cut.subcritical.1
  have hB := zero_lt_one.trans_le (hv s hs).large
  apply (hh s ⟨hs.1,hs.2.1⟩ (tiny 3 t)).trans
  rw [div_le_div_iff₀ (zero_lt_one.trans_le (bubble_one _ (G_zero h₀) _)) hB,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hr s hs.2.1) hV

theorem small_visits :
    ∃ U, 0 < U ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      ∀ᶠ S : Finset Site in atTop, SmallVisits U t s S := by
  obtain ⟨K,hK,hpath⟩ := path_scales
  obtain ⟨V,hV,h⟩ := reciprocal_short
  have hnoise := Poly.bubble.mul_rapid (localNoise_rapid hK.le)
  refine ⟨V+2,by positivity,?_⟩
  filter_upwards [h,price_region,price_time,hnoise 0,
    tiny_room (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ)<375),
    tiny_bounds (by norm_num : (0:ℝ)<3),
    short_limit.eventually (Temperature.radius_lt (show (0:ℝ)<2 by norm_num)
      (show (2:ℝ)<3 by norm_num)),
    pin_products (by norm_num : (0:ℝ)<365) (by norm_num : (365:ℝ)<375)]
      with t hi he ht hn hroom h₃ h₂ hp s hs
  have hr := he s hs
  have hB := zero_lt_one.trans_le (ht s hs).large
  have hξ := threshold_pos hr.cut.pos
  obtain ⟨hγ,hc,hg⟩ := hr.cut.subcritical
  have hm : tiny 3 t ≤ tiny 2 t := h₂.le
  have hq := mark_inverse_eventually (hpath _ _ ((by decide : 0 < 2).trans_le h₃.1) hm)
    hK.le hm hγ hg hc (box (radius 300 t + radius 350 t)) (by positivity : 0 < 1 / B t)
  have hpin := pins_on_box (hp s hs).family hr.outer (radius 300 t + radius 350 t) (farRadius s)
  filter_upwards [hq,hpin] with S hq' hp' v hv
  refine ⟨?_,?_⟩
  · intro a ha
    apply PinAt.reverse (hp' _ hv _ ha) hγ hg (show tiny 2 t ≤ radius 375 t by omega)
    rw [← neg_sub a.val v.val,G_neg hγ]
    exact pin_positive hξ ha.2
  · have hd : localNoise K t ≤ 1 / B t := by
      rw [le_div_iff₀ hB,mul_comm]
      simpa only [pow_zero,mul_one] using hn.2
    unfold localNoise at hd
    rw [add_div,show (2:ℝ) / B t = 1 / B t + 1 / B t by ring]
    linarith only [hq' v hv,hd,hi s hs]

end
end IsingLattice.Gest
