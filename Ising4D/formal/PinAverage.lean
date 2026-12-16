import Ising4D.formal.RatePins
import Ising4D.formal.RateTime
import Ising4D.formal.PinBudget

/-!
# Averaging a local mark under one retained pin

The prior set comes from the entire visited component. Divide the
local charge by 16β before applying the signed pin comparison and
multiply back only after averaging. No conditioning on a disconnection
event or on the size of a component enters the argument.
-/

namespace IsingLattice.Charges
noncomputable section
open IsingCurrent Price ConnectedHit Detector Ordered Finset
open scoped Classical

variable {S : Finset Site} {β γ ε ξ I K B : ℝ} {R N r m M : ℕ} {z a : S}

theorem one_pin_price (hβ : 0 < β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (he : 0 ≤ ε) (hξ : 0 < ξ) (hh : PathScales γ B I K r m)
    (hbg : β ≤ γ) (hrm : r ≤ m) (hfar : 4*m ≤ R)
    (hp : PinAt S β z.val a.val m M ε) (hc : eligible β ξ R N (a.val-z.val)) (d : ℕ) :
    integral (pinVisit β z a) (localMark β S z d r) ≤
      markPrice β S z d r + 16*β*pinError I ξ K ε r m := by
  let f := localMark β S z d r
  have hb : 0 < 16*β := by positivity
  have hf (P) : 0 ≤ f P / (16*β) ∧ f P / (16*β) ≤ 1 := by
    have h := localMark_bounds hβ.le hs z d r P
    exact ⟨div_nonneg h.1 hb.le,(div_le_one hb).mpr h.2⟩
  have hl : ReadsNear (radiusAt S z.val) r (fun P => f P / (16*β)) :=
    fun P Q h => congrArg (· / (16*β)) (localMark_reads β z d r P Q h)
  have ha := PinRow.fixed hβ.le hs hir he hξ hfar hp hc
  have hu := PinRow.star hβ.le hs hir he hξ z m
  have h := ha.transfer hu hβ.le hs he hh hbg hrm _ hf hl
  have hv (μ : Set S → ℝ) : integral μ (fun P => f P / (16*β)) = integral μ f / (16*β) := by
    simp only [integral,div_eq_mul_inv,mul_assoc,sum_mul]
  rw [hv,hv,div_le_iff₀ hb,add_mul,div_mul_cancel₀ _ hb.ne',mul_comm _ (16*β)] at h
  exact h

end
end IsingLattice.Charges

namespace IsingLattice.Thermal.Physical
noncomputable section
open Real Filter Charges Narrow PalmEstimate Grid IsingCurrent
open scoped Topology

theorem pinVisit_mean {W : ℝ} (hW : 0 ≤ W) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      w (betaC-s) (radius 430 t) (radius 425 t) ≤ W / B t →
      ∀ c : Site, ∀ᶠ S : Finset Site in atTop, ∀ a z : S, a.val = c →
        eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) (a.val-z.val) →
        Ordered.integral (pinVisit (betaC-s) z a)
          (localMark (betaC-s) S z (radius 430 t) (radius 425 t)) ≤ K / B t := by
  obtain ⟨K,hK,hpath⟩ := path_scales
  have hβ := critical_point_bounds.1
  have he := Rapid.mesh (by norm_num : (0:ℝ)<365) (by norm_num : (365:ℝ)<375)
  have hp := Rapid.pin_error_shifted (by norm_num : (0:ℝ)<375)
    (by norm_num : (375:ℝ)<425) hK.le he 2
  refine ⟨W+1+16*betaC,by positivity,?_⟩
  filter_upwards [hp,price_region,price_time,
    pin_products (by norm_num : (0:ℝ)<365) (by norm_num : (365:ℝ)<375),
    radius_order (by norm_num : (0:ℝ)<375) (by norm_num : (375:ℝ)<425) 1,
    radius_bounds (by norm_num : (0:ℝ)<425)] with t h hreg htime hu hr hv s hs hw c
  have g := hreg s hs
  have f := htime s hs
  obtain ⟨hγ,hbg,hg⟩ := g.cut.subcritical
  have hi : InfraredMajorant (betaC-s) irCost := Sliding.infrared.lower hγ hbg
  have hB := zero_lt_one.trans_le f.large
  have hm := hv.1
  have he' : 0 ≤ logPrice (radius 375 t) (radius 365 t) := (Real.exp_pos _).le
  have hx := h s g.cut.pos (by linarith only [hs.2.2,f.one])
  have hu' := hx.2.trans (one_div_le_one_div_of_le hB (f.mono.trans f.clock))
  let A := box (maxRadius c + farRadius s)
  filter_upwards [markPrice_eventually hγ hg (radius 430 t) (radius 425 t) A
      (show 0 < 1 / B t by positivity),
    pins_on_box (hu s hs).family g.outer (maxRadius c + farRadius s) (farRadius s)]
      with S hS hpin a z ha hz
  have hv' : z.val ∈ A := by
    have hd := maxRadius_triangle 0 c z.val
    rw [sub_zero,sub_zero,maxRadius_symm z.val c,← ha] at hd
    unfold A
    rw [← ha]
    exact maxRadius_le.mp (hd.trans (Nat.add_le_add_left
      (maxRadius_le.mpr (Finset.mem_sdiff.mp hz.1).1) _))
  have ht := hpin _ hv' _ hz
  apply (one_pin_price (sub_pos.mpr g.cut.2.1) hg hi he' (threshold_pos g.cut.pos)
    (hpath (radius 425 t) (radius 375 t) (by omega) (by omega)) hbg (by omega) g.shift ht hz
    (radius 430 t)).trans
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left hbg (show (0:ℝ) ≤ 16 by norm_num))
    hu' hx.1 (by positivity)
  rw [add_div,add_div,show 16*betaC / B t = 16*betaC * (1 / B t) by ring]
  exact add_le_add (by linarith only [hw,(abs_le.mp (hS z hv')).2]) hh

end
end IsingLattice.Thermal.Physical
