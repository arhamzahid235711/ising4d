import Ising4D.formal.ExteriorInverse

/-!
# Cost of the inner annulus for shifted exterior roots

First prove a deterministic bound for every subset of the permitted
hole set. The error independent of the holes uses the inverse estimate
only at clean marks. The term for all remaining marks is left linear
in the mask until the law of the earlier component is specified.
-/

namespace IsingLattice.Gest
noncomputable section
open Finset Filter Real Charges Thermal Narrow PalmEstimate IsingCurrent Price Depleted
open IsingLattice.Thermal.Physical
open scoped Classical Topology

def maskPrice (t s : ℝ) (a b : Site) :=
  maskCost (betaC-s) a b (radius 330 t) (tiny 1 t) (radius 300 t+radius 350 t)

theorem maskPrice_empty (t s : ℝ) (a b : Site) : maskPrice t s a b ∅ = 0 := by
  simp [maskPrice,maskCost,blocked]

theorem maskPrice_mean :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s → ∀ a b : Site,
      ∀ (hγ : 0 ≤ betaC-s) (hg : Summable (G (betaC-s))),
      (Cylinder.palmWeights hγ hg 0).avg (maskPrice t s a b) ≤ (√(B t))⁻¹ := by
  filter_upwards [price_time,mask_rapid zero_lt_one (show (0:ℝ)<330 by norm_num) 4,
    radius_bounds (show (0:ℝ)<330 by norm_num)] with t htime hv hr s hs a b hγ hg
  have ht := htime s hs
  have hi : InfraredMajorant (betaC-s) irCost := Sliding.infrared.lower hγ (sub_le_self _ hs.1.le)
  have hh := hr.1
  refine (maskCost_avg hγ hg hi (show 0 < radius 330 t by omega) a b _ _).trans ?_
  apply le_trans (mul_le_mul_of_nonneg_right ht.clock hv.1)
  apply le_trans _ ht.short
  rw [le_div_iff₀ (pow_pos ht.valid.pos 2)]
  rw [mul_right_comm,← pow_add,mul_comm]
  exact hv.2

theorem base_budget {U : ℝ} (hU : 0 ≤ U) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      baseCost (betaC-s) irCost (threshold s) (U / B t) (radius 360 t) (radius 351 t)
        (farRadius s) (binCount s) (radius 299 t) (radius 300 t) (radius 301 t) (radius 350 t) ≤
        (2*U+2) * (√(B t))⁻¹ := by
  have hstrip := Rapid.strip (by norm_num : (0:ℝ)<300)
    (by norm_num : (0:ℝ)<301) (by norm_num : (0:ℝ)<350) (by norm_num)
  filter_upwards [price_time,Physical.cutoff (by norm_num : (0:ℝ)<299),
    Physical.cutoff (by norm_num : (0:ℝ)<360),Physical.bad_cost,rapid_sqrt hstrip 0]
    with t he hu hl hb hd s hs
  have hB := zero_lt_one.trans_le (he s hs).large
  have hd' : boundary irCost (radius 300 t) (radius 301 t) (radius 350 t) ≤ (√(B t))⁻¹ := by
    simpa only [zero_div,add_zero] using hd
  have hh : bubble (G (betaC-s)) (radius 299 t) - bubble (G (betaC-s)) (radius 360 t) ≤
      2*√(B t) := by linarith only [(abs_le.mp (hu s hs)).2,(abs_le.mp (hl s hs)).1]
  have hf := mul_le_mul_of_nonneg_right hh (div_nonneg hU hB.le)
  have hsqrt := sqrt_pos.mpr hB
  have hx : 2 * √(B t) * (U / B t) = 2*U*(√(B t))⁻¹ := by
    field_simp
    nlinarith only [congrArg (· * U) (sq_sqrt hB.le)]
  rw [hx] at hf
  unfold baseCost
  linarith only [hf,hb s hs,hd']

theorem between_budget :
    ∃ C, 0 < C ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      ∀ᶠ S : Finset Site in atTop, ∀ a b : S,
      maxRadius a.val ≤ radius 350 t → maxRadius b.val ≤ radius 350 t →
      radius 350 t ≤ maxRadius (a.val-b.val) →
      ∀ Q : Finset Site, ∀ W : Set Site, W ⊆ (↑Q : Set Site) \ ↑(box (radius 330 t)) →
      let j := eraseSites (spinGraph S) (pullback S W) (fun _ => betaC-s)
      let f := fun x => terminalWeight (palmWeight S (betaC-s)) (pullback S W) x
      between (spinGraph S) j a b (f a) (f b) ∅
        {x | spinRadius S x ≤ radius 300 t + radius 350 t} ≤
        C*(√(B t))⁻¹ + maskPrice t s a.val b.val Q := by
  obtain ⟨U,hU,hv⟩ := small_visits
  refine ⟨2*U+2,by positivity,?_⟩
  filter_upwards [hv,base_budget hU.le,price_region,price_time,
    short_limit.eventually (gap_scale zero_lt_one (by norm_num : (1:ℝ)<2)),layer_rapid 0,
    tiny_room (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ)<350),
    radius_order (by norm_num : (0:ℝ)<299) (by norm_num : (299:ℝ)<300) 4,
    radius_order (by norm_num : (0:ℝ)<300) (by norm_num : (300:ℝ)<301) 4,
    radius_order (by norm_num : (0:ℝ)<301) (by norm_num : (301:ℝ)<350) 1,
    radius_order (by norm_num : (0:ℝ)<350) (by norm_num : (350:ℝ)<360) 1,
    radius_bounds (by norm_num : (0:ℝ)<301)]
      with t h hv' hu ht hg he hm hA hL hD hR hl s hs
  have hB := zero_lt_one.trans_le (ht s hs).large
  obtain ⟨hγ,hc,hg'⟩ := (hu s hs).cut.subcritical
  have hi : InfraredMajorant (betaC-s) irCost := Sliding.infrared.lower hγ hc
  filter_upwards [h s hs] with S hS a b ha hb hsep Q W hw
  have hh := (hu s hs).poles (a.val-b.val) hsep
  have hz : MarkRegion (threshold s) a.val b.val (radius 360 t) (radius 351 t)
      (farRadius s) (binCount s) :=
    ⟨hh.threshold,hh.inner,hh.gap,hh.outer,hh.cover,by simpa using hh.apart,by simpa using hh.twice⟩
  have hd := hl.1
  have g : GapScale betaC 2 irCost (tiny 2 t) (tiny 1 t) := hg
  apply le_trans _ (add_le_add (hv' s hs) le_rfl)
  apply between_price g hγ hg' hc hi he.1 (div_nonneg hU.le hB.le) a b hz
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) _ Q W hw
  intro v hv ha'
  have e := hS v hv
  exact ⟨e.1 a ha'.1,e.1 b ha'.2,e.2⟩

end
end IsingLattice.Gest
