import Ising4D.formal.RemovalAverage
import Ising4D.formal.LeadingPrice
import Ising4D.formal.PinCovariance
import Ising4D.formal.PinRemainderWindow
import Ising4D.formal.NarrowW

/-!
# The shifted lower mass bound in the physical temperature window

The first loss extends disconnection to the entire lattice. The second
adds the omitted holes. The two bounds use the same earlier price with
offsets 430 and 425. We deduce the required order from the narrow
comparison at those offsets, before applying any spatial limit.
-/

namespace IsingLattice.Thermal.Physical

noncomputable section
open Filter Finset Narrow PalmEstimate Charges
open scoped Classical Topology

theorem removal_price {W : ℝ} (hW : 0 ≤ W) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      w (betaC-s) (radius 430 t) (radius 425 t) ≤ W/B t →
      ∀ᶠ S : Finset Site in atTop, ∀ z a b : S, z.val = 0 →
      eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) a.val →
      eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) b.val →
      radius 350 t ≤ maxRadius (a.val-b.val) →
      RemovalAt (betaC-s) z a b (radius 385 t) (radius 400 t) (K/B t^2) (1/T t^4) := by
  obtain ⟨K,hK,hL⟩ := leading_price hW
  obtain ⟨C,hC⟩ := Removal.frame
  have hJ := (root_bound (half_pos critical_point_bounds.1) le_rfl).pos
  have he := (Poly.const hJ.le).mul_rapid Removal.rapid
  refine ⟨2*rootCost (betaC/2)*K,by positivity,?_⟩
  filter_upwards [hL,hC,pin_covariance,raw_price,he 50,
      T_atTop.eventually_ge_atTop (2*rootCost (betaC/2)),T_atTop.eventually_ge_atTop (betaC*32)]
    with t hl hf hp hr he' hu hb s hs hw
  have hb' : (betaC-s)*32 ≤ T t := by linarith only [hb,hs.1]
  filter_upwards [hl s hs hw,hf s hs,hp s hs] with S ha hc h z x y hz hx hy hxy
  have ht := hc z y hz hy
  have hm := ha z x y hz hx hy hxy (h z x hz hx) (Removal.retained S t s x.val)
    (fun _ hv => (mem_filter.mp hv).2)
  exact ht.average hx he'.2 hu hb' (hr s hs S z x y hz hx hy hxy) hm

theorem window_remainder {W : ℝ} (hW : 0 ≤ W)
    (hw : ∀ᶠ t in 𝓝[>] 0, w (betaC-t) (radius 430 t) (radius 425 t) ≤ W/B t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s → ∀ c y : Site,
      radius 350 t ≤ maxRadius (c-y) → WindowRemainder K t s c y :=
  window_remainder_of_removal hW hw (fun hA => removal_price hA)

theorem actual_remainder :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s → ∀ c y : Site,
      radius 350 t ≤ maxRadius (c-y) → WindowRemainder K t s c y := by
  obtain ⟨W,hW,hw⟩ := narrow_w_at (by norm_num : (0:ℝ)<425) (by norm_num : (425:ℝ)<430)
  exact window_remainder hW.le (hw.mono fun _ h => h.1)

theorem actual_lower :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s → ∀ c y : Site,
      radius 350 t ≤ maxRadius (c-y) → WindowLower K t s c y := by
  obtain ⟨K,hK,h⟩ := actual_remainder
  refine ⟨K,hK,?_⟩
  filter_upwards [h,lower_marks hK] with t ht hl s hs c y hcy
  exact hl s hs c y (ht s hs c y hcy)

end
end IsingLattice.Thermal.Physical
