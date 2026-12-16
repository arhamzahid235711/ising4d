import Ising4D.formal.PinTotals
import Ising4D.formal.RatePins
import Ising4D.formal.PinRadius

/-!
# From the local to global marked cost at fixed temperature

The loss estimate in PinRemainderAt is used only at the two selected
roots. It sums outside R400, strictly inside the detection radius R395.
The earlier holes and local price still use R385. All four deterministic pin moves, including the signed estimate
for the leading cost, are supplied at their thermal radii.
-/

namespace IsingLattice.Narrow
noncomputable section
open Filter Real Thermal PalmEstimate Charges Grid FreeEndpoint
open scoped Topology

variable {D W : ℝ}

/-- The single local-to-global cost comparison used for these roots. -/
def poleRemainder (t D : ℝ) (v y : Site) : Prop :=
  PinRemainderAt (betaC-t) (threshold t) (1/T t^2) (D/B t^2) v y
    (radius 360 t) (farRadius t) (radius 395 t) (radius 385 t) (radius 400 t)

theorem endpoint_lower :
    ∀ᶠ t in 𝓝[>] 0, ∀ D v y, poleRemainder t D v y →
      UniformLower (betaC-t) (threshold t) (w (betaC-t) (radius 395 t) (radius 385 t))
        (2/T t^2) (D/B t^2) v y (radius 360 t) (farRadius t) (radius 400 t) := by
  obtain ⟨K,hK,hpath⟩ := path_scales
  have he := Rapid.mesh (by norm_num : (0:ℝ)<365) (by norm_num : (365:ℝ)<375)
  have hp := Rapid.pin_error (by norm_num : (0:ℝ)<375) (by norm_num : (375:ℝ)<385) hK.le he
  have hd := ((Poly.const (show (0:ℝ)≤16 by norm_num)).mul Poly.thermal).mul_rapid (hp.add he)
  filter_upwards [CutoffRange.eventually,hd 2,
    Physical.pin_products (by norm_num : (0:ℝ)<365) (by norm_num : (365:ℝ)<375),
    radius_order (by norm_num : (0:ℝ)<360) (by norm_num : (360:ℝ)<365) 1,
    radius_order (by norm_num : (0:ℝ)<360) (by norm_num : (360:ℝ)<375) 4,
    radius_order (by norm_num : (0:ℝ)<375) (by norm_num : (375:ℝ)<385) 2,
    radius_order (by norm_num : (0:ℝ)<385) (by norm_num : (385:ℝ)<395) 1,
    radius_bounds (by norm_num : (0:ℝ)<385)] with t ht hh hu hM hR hr hd hv D v y h
  obtain ⟨hβ,hbg,hs⟩ := ht.subcritical
  have hm := hv.1
  have ht' := ht.pos
  have hwin : Physical.Window t t := ⟨ht.1,le_rfl,by linarith only [ht']⟩
  have hi : InfraredMajorant (betaC-t) irCost := Sliding.infrared.lower hβ hbg
  have he' : 0 ≤ logPrice (radius 375 t) (radius 365 t) := (Real.exp_pos _).le
  refine PinRemainderAt.lower h (hu t hwin) (sub_pos.mpr ht.2.1) hs hi he'
    (threshold_pos ht.pos) (hpath _ _ (by omega) (by omega)) hbg
    (by omega) (by omega) hR (by omega) ?_
  have hu' := (le_div_iff₀ (show 0 < T t^2 by positivity)).mpr hh.2
  rw [show 2 / T t^2 = 1/T t^2 + 1/T t^2 by ring]
  exact add_le_add_right hu' _

theorem endpoint_region :
    ∀ᶠ t in 𝓝[>] 0, ∀ v y : Site, radius 350 t ≤ maxRadius (v-y) →
      MarkRegion (threshold t) v y (radius 360 t) (radius 351 t) (farRadius t) (binCount t) := by
  filter_upwards [CutoffRange.eventually,radius_bounds (by norm_num : (0:ℝ)<360),
    radius_order (by norm_num : (0:ℝ)<350) (by norm_num : (350:ℝ)<351) 3,
    radius_order (by norm_num : (0:ℝ)<351) (by norm_num : (351:ℝ)<360) 1]
    with t ht hr hR hP v y hy
  have hm := hr.1
  exact ⟨(threshold_pos ht.pos).le,by omega,by omega,(bin_cover ht).1,
    (bin_cover ht).2,by omega,by omega⟩

theorem endpoint_marked (hW : 0 ≤ W) (hD : 0 ≤ D) :
    ∀ᶠ t in 𝓝[>] 0, ∀ K, pinConstant W D (shellCost 360) (shellCost 400) ≤ K →
    w (betaC-t) (radius 395 t) (radius 385 t) ≤ W/B t →
    ∀ v y : Site, radius 350 t ≤ maxRadius (v-y) → poleRemainder t D v y →
    ∀ f : Site → ℝ, (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
    MarkedAt (betaC-t) v y f (K*relative t/4) ((K*relative t)^2/2) := by
  filter_upwards [CutoffRange.eventually,endpoint_region,endpoint_upper,
    endpoint_lower,pin_totals hW hD] with t ht hr hu hl hc K hK hw v y hy h f h₀ h₁
  obtain ⟨hβ,hbg,hs⟩ := ht.subcritical
  have hi : InfraredMajorant (betaC-t) irCost := Sliding.infrared.lower hβ hbg
  have ht' := ht.pos
  have hrg := hr v y hy
  have hτ : 0 ≤ 1/T t^3 := by positivity
  exact hrg.marked hβ hs hi (markMean_nonneg hβ hs _ _)
    (pinCost_nonneg hβ hs hi hrg.threshold hrg.cover hτ) (by positivity) (by positivity)
    (hc K hK hw) h₀ h₁
    ((hu v y).upper hβ hs hi hrg.threshold hrg.cover hτ h₀ h₁)
    ((hu v y).upper hβ hs hi hrg.threshold hrg.cover hτ (fun x => sub_nonneg.mpr (h₁ x))
      (fun x => sub_le_self _ (h₀ x))) (hl D v y h)

end
end IsingLattice.Narrow
