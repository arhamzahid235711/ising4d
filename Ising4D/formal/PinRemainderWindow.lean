import Ising4D.formal.PinShiftPrice
import Ising4D.formal.WindowMatching

/-!
# Ordered removal is the only remaining comparison in the pin deficit

This reduction first transfers the common early charge across the
temperature window. The integrated extension uses the full shifted
normalization before it is combined with the removal. The conclusion
covers arbitrary admissible marks and all pairs of separated poles.
-/

namespace IsingLattice.Thermal.Physical
noncomputable section
open Filter Finset Real Narrow Charges PalmEstimate IsingCurrent Price Ordered
open scoped Classical Topology

theorem window_remainder_of_removal {W : ℝ} (hW : 0 ≤ W)
    (hw : ∀ᶠ t in 𝓝[>] 0, w (betaC-t) (radius 430 t) (radius 425 t) ≤ W/B t)
    (hr : ∀ {A : ℝ}, 0 ≤ A → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      w (betaC-s) (radius 430 t) (radius 425 t) ≤ A/B t →
      ∀ᶠ S : Finset Site in atTop, ∀ z a b : S, z.val = 0 →
      eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) a.val →
      eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) b.val →
      radius 350 t ≤ maxRadius (a.val-b.val) →
      RemovalAt (betaC-s) z a b (radius 385 t) (radius 400 t) (K/B t^2) (1/T t^4)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s → ∀ c y : Site,
      radius 350 t ≤ maxRadius (c-y) → WindowRemainder K t s c y := by
  obtain ⟨A,hA,h⟩ := window_w 425 430 (by norm_num) (by norm_num) hW hw
  obtain ⟨C,hC,he⟩ := extension_price hA
  obtain ⟨D,hD,hd⟩ := hr hA
  refine ⟨4*(C+D),by positivity,?_⟩
  filter_upwards [h,he,hd,CutoffRange.eventually,price_region] with t h he hd ht hr s hs c y hy
  have hh := h s hs
  have hT := ht.pos
  obtain ⟨hγ,_,hG⟩ := (hr s hs).cut.subcritical
  have hε : 2*(1/T t^4) ≤ 1/T t^2 := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      show T t^4=T t^2*T t^2 by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [ht.2.2.1]) (by positivity)
  have hz : CentredDeficit (betaC-s) (threshold s) (1/T t^2) (C/B t^2 + D/B t^2)
      (radius 360 t) (farRadius s) (radius 350 t) (radius 395 t)
      (radius 385 t) (radius 400 t) := by
    filter_upwards [he s hs hh,hd s hs hh] with S h₁ h₂ z a b hz ha hb hp
    exact ((h₂ z a b hz ha hb hp).combined hγ hG (by positivity : 0 ≤ C/B t^2)
      (h₁ z a b hz ha hb)).trans (add_le_add le_rfl hε)
  rw [WindowRemainder,meanDelta,mul_div_assoc,add_div]
  exact hz.transfer hγ hG (by positivity) hy

end
end IsingLattice.Thermal.Physical
