import Ising4D.formal.PinExtendFull
import Ising4D.formal.PinInverse

/-!
# The extension windows at two temperatures

All observation radii are fixed at t. The actual graphs have inverse
temperature βc−s. The far mark can be much further than the mass
length, so the finite-volume limit is taken at each pair (t,s).
-/

namespace IsingLattice
noncomputable section
open Filter Real Charges Narrow PalmEstimate Thermal Grid
open scoped Topology

namespace Narrow
variable {a b : ℝ}

theorem short_gap (ha : 0 < a) (hab : a < b) :
    ∀ᶠ t in 𝓝[>] 0, GapScale betaC 2 irCost (shortRadius b t) (shortRadius a t) := by
  obtain ⟨_,h⟩ := sharp_envelope_lattice
  obtain ⟨m,hm⟩ := uniform_gapScale h Sliding.infrared irCost_pos.le
  filter_upwards [(short_top (ha.trans hab)).eventually_ge_atTop m,short_order ha hab 32]
    with t ht hgap
  exact hm _ _ ht hgap

theorem Rapid.short_gap (ha : 2 ≤ a) (hab : a < b) :
    Rapid (fun t => gapError 2 irCost (shortRadius b t) (shortRadius a t)) := by
  let K := neutralFactor 2 irCost
  have hp : 0 ≤ K := neutralFactor_nonneg (by norm_num) irCost_pos.le
  have h := (Poly.const hp).mul_rapid
    (((Rapid.short_ratio (by linarith only [ha] : 0 < a) hab).square.mul
      (Poly.short_crossing (ha.trans hab.le))).mul (Poly.short_crossing ha))
  refine h.bound (Eventually.of_forall fun t => ?_)
  unfold gapError
  have h₁ := crossingLog_pos (shortRadius a t)
  have h₂ := crossingLog_pos (shortRadius b t)
  exact ⟨mul_nonneg hp (by positivity),le_of_eq (by rw [div_pow]; unfold K; ring)⟩

end Narrow

namespace Thermal.Physical

def pinGap (t : ℝ) := logPrice (radius 420 t) (radius 410 t)

theorem pin_gap_rapid : Rapid pinGap :=
  Rapid.mesh (by norm_num : (0:ℝ)<410) (by norm_num : (410:ℝ)<420)

theorem pin_price_rapid :
    Rapid (fun t => priceError 2 irCost (pinGap t) (radius 428 t) (radius 426 t)
      (shortRadius 20 t) (shortRadius 10 t) (radius 400 t)) := by
  have he := pin_gap_rapid
  have h₁ := Rapid.gap (by norm_num : (0:ℝ)<426) (by norm_num : (426:ℝ)<428)
  have h₂ := Rapid.short_gap (by norm_num : (2:ℝ)≤10) (by norm_num : (10:ℝ)<20)
  have hx := (Poly.const (show (0:ℝ) ≤ 2 by norm_num)).mul_rapid
    (Rapid.exchange (by norm_num : (0:ℝ)<400) (by norm_num : (400:ℝ)<426)
      (by norm_num : (426:ℝ)<428))
  exact (((he.add he).add (h₁.add h₂)).add (hx.add (he.add h₂))).add
    (((he.add he).add h₂).add (he.add h₂))

theorem pin_frame :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      ExtensionFrame betaC (betaC-s) 2 irCost K (radius 428 t) (radius 426 t)
        (shortRadius 20 t) (shortRadius 10 t) (radius 400 t)
        (radius 400 t) (radius 398 t) (radius 395 t) (radius 430 t)
        (radius 425 t) (radius 385 t) (radius 420 t) (radius 410 t) (radius 390 t) := by
  obtain ⟨K,hK,hpath⟩ := path_scales
  refine ⟨K,hK,?_⟩
  filter_upwards [price_region,
    gap_scale (by norm_num : (0:ℝ)<426) (by norm_num : (426:ℝ)<428),
    short_gap (by norm_num : (0:ℝ)<10) (by norm_num : (10:ℝ)<20),
    short_order_radius (by norm_num : (5:ℝ)≤20) (by norm_num : (0:ℝ)<426) 1,
    radius_order (by norm_num : (0:ℝ)<428) (by norm_num : (428:ℝ)<430) 2,
    radius_order (by norm_num : (0:ℝ)<426) (by norm_num : (426:ℝ)<428) 2,
    radius_order (by norm_num : (0:ℝ)<425) (by norm_num : (425:ℝ)<426) 2,
    radius_order (by norm_num : (0:ℝ)<420) (by norm_num : (420:ℝ)<425) 2,
    radius_order (by norm_num : (0:ℝ)<410) (by norm_num : (410:ℝ)<420) 2,
    radius_order (by norm_num : (0:ℝ)<400) (by norm_num : (400:ℝ)<410) 2,
    radius_order (by norm_num : (0:ℝ)<398) (by norm_num : (398:ℝ)<400) 2,
    radius_order (by norm_num : (0:ℝ)<395) (by norm_num : (395:ℝ)<398) 2,
    radius_order (by norm_num : (0:ℝ)<390) (by norm_num : (390:ℝ)<395) 2,
    radius_order (by norm_num : (0:ℝ)<385) (by norm_num : (385:ℝ)<390) 2,
    radius_bounds (by norm_num : (0:ℝ)<430)]
    with t ht h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₀ s hs
  obtain ⟨hγ,hc,_⟩ := (ht s hs).cut.subcritical
  have hh := h₀.1
  refine ⟨⟨h₁,h₂,hγ,hc,by omega,by omega⟩,hpath _ _ (by omega) (by omega),
    hpath _ _ (by omega) (by omega),?_,?_,?_,le_rfl,?_,?_,?_,?_,?_,?_⟩ <;> omega

end Thermal.Physical
end
end IsingLattice
