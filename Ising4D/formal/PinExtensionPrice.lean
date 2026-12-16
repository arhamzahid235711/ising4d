import Ising4D.formal.PinSample
import Ising4D.formal.PinFringe
import Ising4D.formal.ShiftedSingle

/-!
# The extension price with one deterministic terminal

This is the earlier-detector contribution to the signed loss. The
last term, paid only for marks close to the first component, remains
to be averaged under the first-pair law. All bounds are uniform in
the interpolation parameter and in the finite set of earlier holes.
-/

namespace IsingLattice.Thermal.Physical
noncomputable section

open Filter Finset Real Charges Grid Narrow PalmEstimate IsingCurrent Price
open scoped Classical Topology

theorem extension_budget {J K A B C X Y Z F R D H : ℝ}
    (ht : 8 ≤ H) (hb : 0 < B) (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z)
    (hk : J^2 ≤ K) (hu : J^2*A ≤ K)
    (hc : J^2*C ≤ 1/H^10) (hr : R ≤ 1/H^11) (hf : F ≤ 1/H^11)
    (hd : 2*D ≤ 1/H^11) :
    X*(J^2*(Y*(A/B)+C))+R+F+J^2*Z+2*D ≤ X*(Y*(K/B)+1/H^10)+1/H^10+K*Z := by
  have hp : 0 < H := by linarith
  have ha : J^2*(Y*(A/B)+C) ≤ Y*(K/B)+1/H^10 := by
    rw [mul_add,show J^2*(Y*(A/B))=Y*(J^2*A/B) by ring]
    exact add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu hb.le) hy) hc
  have hh : 3*(1/H^11) ≤ 1/H^10 := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
      show H^11 = H*H^10 by ring,one_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left ha hx,mul_le_mul_of_nonneg_right hk hz,hr,hf,hd,hh]

theorem pin_extension :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      ∀ᶠ S : Finset Site in atTop, ∀ z a b x : S, z.val = 0 →
      l1 a.val ≤ 1 → l1 b.val ≤ 1 →
      eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) x.val →
      ∀ u ∈ Set.Icc 0 (betaC-s), ∀ P : Set S,
      let γ := betaC-s
      let j := incidentPath (spinGraph S) γ z u
      let F := beforeMark S z (radius 385 t) P
      let F' := beforeMark S z (radius 425 t) P
      nearby (spinGraph S) F j a b (atPin γ z x) (palmWeight S γ) (radiusAt S z.val)
          (radius 395 t) -
        apart (spinGraph S) j a b (atPin γ z x) (palmWeight S γ) F ≤
      shiftedTail γ x.val (radius 400 t) *
        (nearby (spinGraph S) F' j a b (palmWeight S γ) (palmWeight S γ) (radiusAt S z.val)
          (radius 430 t) * (K/B t) + 1/T t^10) + 1/T t^10 +
      K * shiftedObstacles γ x.val (radius 400 t) (rounded (T t/10)) P := by
  obtain ⟨U,hU,hS⟩ := pin_samples
  obtain ⟨C,hC,hF⟩ := pin_frame
  let J := rootCost (betaC/2)
  let K := max (J^2) (J^2 * U)
  have hK : J^2 ≤ K := le_max_left _ _
  have hprice := (Poly.const (sq_nonneg J)).mul_rapid pin_price_rapid
  have hroute := (Poly.const (show (0:ℝ)≤2 by norm_num)).mul_rapid
    (Rapid.route (by norm_num : (0:ℝ)<395) (by norm_num : (395:ℝ)<398)
      (by norm_num : (398:ℝ)<400) hC.le)
  refine ⟨K,(sq_nonneg J).trans hK,?_⟩
  filter_upwards [hS,hF,shifted_single,pin_near,pin_fringe,price_time,price_region,
    hprice 10,hroute 11,(eventually_lt_nhds (half_pos critical_point_bounds.1)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))]
    with t hS hF hR hT hD ht hf hp hd hsmall s hs
  have hw := ht s hs
  have hb := zero_lt_one.trans_le hw.large
  obtain ⟨hγ,_,hG⟩ := (hf s hs).cut.subcritical
  have he : 0 ≤ pinGap t := (Real.exp_pos _).le
  have hr : RootBound (betaC-s) J := root_bound (half_pos critical_point_bounds.1)
    (by linarith only [hsmall,hs.2.1])
  have hclock := hw.valid.pos
  filter_upwards [hS s hs (box (farRadius s))] with S h z a b x hz ha hb' hx u hu P
  obtain ⟨H,η,hη,hx'⟩ := hT s hs x.val hx
  have hg := h a b x ha hb' (mem_sdiff.mp hx.1).1 x.val
  have hh := (hF s hs).full hr hG hu hz ha hb' he hη hx' (div_nonneg hU hb.le) _ hg P
  have hm := (nearby_bounds hγ hG hu z (beforeMark S z (radius 425 t) P) a b (radius 430 t)).1
  exact hh.trans (extension_budget hw.valid.2.2.1 hb (shiftedTail_nonneg hγ _ _) hm
    (shiftedObstacles_nonneg hγ _ _ _ _) hK (le_max_right _ _)
    ((le_div_iff₀ (by positivity)).mpr hp.2)
    (hR s hs _ _ _ hx ha hb' _ fun _ hv => beyond_mem hv)
    (hD s hs _ _ _ hx ha hb' S) ((le_div_iff₀ (by positivity)).mpr hd.2))

end
end IsingLattice.Thermal.Physical
