import Ising4D.formal.RetainedVisit

/-!
# Average price at a retained remote mark of the generating pin

The reciprocal applies to the full tested generating law including
the visit, with a second exact displaced kernel. Only an inadequate
shift of the generating pin incurs a raw error. Two shifted rejection
budgets suffice. The finite observation range is allowed to vary
after the finite volume has been chosen.
-/

namespace IsingLattice.Thermal.Physical

open Filter Real Charges Grid Narrow PalmEstimate Loss
open scoped Classical Topology
noncomputable section

variable {t s K C : ℝ}

open IsingCurrent Ordered Price Finset

private theorem small_drop {X Y T : ℝ} (ht : 2 ≤ T) (hx : X ≤ 1/T^11) (hy : Y ≤ 1/T^11) :
    2*X + Y ≤ 1/T^9 := by
  have hp : 0 < T := by linarith
  have h : 3 * (1/T^11) ≤ 1/T^9 := by
    rw [show 11 = 9+2 by decide,pow_add]
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm 3]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [ht]) (by positivity)
  linarith only [hx,hy,h]

theorem retained_price :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
    ∀ᶠ S : Finset Site in atTop, ∀ z a b : S, z.val = 0 →
      eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) a.val →
      eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) b.val →
      radius 350 t ≤ maxRadius (a.val-b.val) →
      ∀ V : Finset S, (∀ v ∈ V, radius 385 t < maxRadius v.val ∧
        eligible (betaC-s) (1/T t^80) (radius 405 t) (farRadius s ^ 2) v.val ∧
        v.val-a.val ∉ box (radius 405 t)) →
      let β := betaC-s
      let m := rounded (T t/20)
      integral (pinVisit β z a) (fun P => ∑ v ∈ V, pinKernel β b.val v.val *
        if v ∈ P then singleInverse (markRef S β v m) (P ∩ hitRegion S v.val m) else 0) ≤
      (K/B t)*dualTail β a.val b.val (radius 400 t) + 1/T t^9 := by
  obtain ⟨K,hK,h⟩ := pinVisit_local_range
  refine ⟨K,hK,?_⟩
  filter_upwards [h,shifted_single,shifted_double,price_region,price_time,
    Temperature.radius_lt (by norm_num : (0:ℝ)<385) (by norm_num : (385:ℝ)<400),
    T_atTop.eventually_ge_atTop 2] with t h₁ h₂ h₃ hr ht he hp s hs
  obtain ⟨hβ,_,hg⟩ := (hr s hs).cut.subcritical
  have hb := zero_lt_one.trans_le (ht s hs).large
  let F := box (farRadius s ^ 2)
  filter_upwards [h₁ s hs F (farRadius s ^ 2)] with S hS z a b hz ha hb' hab V hV
  have h₄ (v : S) (hv : v ∈ V) : radius 400 t < maxRadius v.val := he.trans (hV v hv).1
  let H := V.map (embedSites S)
  have hH : ∀ p ∈ H, radius 400 t < maxRadius p := by
    intro p hP
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hP
    exact h₄ v hv
  have hu := h₂ s hs a.val 0 0 ha (by simp [l1]) (by simp [l1]) H hH
  have hw := h₃ s hs a.val b.val 0 0 ha hb' hab (by simp [l1]) (by simp [l1]) H hH
  simp only [sub_zero] at hu hw
  refine (retained_sum (η:=pinSlack t) (r:=pinWidth t) (A:=farRadius s^2) (m:=pinRadius t)
    hβ hg (div_nonneg hK.le hb.le) z a b V h₄ ?_).trans
    (add_le_add le_rfl (small_drop hp hu hw))
  intro v hv
  obtain ⟨hd,hm,hn⟩ := hV v hv
  exact hS z a v hz ha (mem_sdiff.mp hm.1).1 hd.le hm.2
    (lt_of_not_ge (fun h => hn (maxRadius_le.mp h))).le

end
end IsingLattice.Thermal.Physical
