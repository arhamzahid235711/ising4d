import Ising4D.formal.PriceWindowActual
import Ising4D.formal.FullStep
import Ising4D.formal.GlobalPrice
import Ising4D.formal.PriceNarrow
import Ising4D.formal.ThermalLaw

/-!
# One complete step of the integrated charge comparison

Evaluate the two ordered costs at the original warmer temperature.
The earlier density survives the integration as w at the smaller
window. The absolute errors are paid separately in units of 1/B.
For the reverse inequality we keep the diagonal term χ⁻² explicitly.
-/

namespace IsingLattice.Narrow
noncomputable section

open Filter Real Thermal Grid PalmEstimate Thermal.Physical Charges
open scoped Topology

variable {a b t γ C C' : ℝ} {d r D R : ℕ}

theorem Rapid.chi_inverse : Rapid (fun t => (chi (betaC-t))⁻¹) := by
  apply ((Poly.const (show (0:ℝ)≤8 by norm_num)).mul_rapid
    (Rapid.exp zero_lt_one zero_lt_one)).bound
  filter_upwards [CutoffRange.eventually] with t ht
  have hp := ht.1
  have hh := chi_lower hp ht.2.1
  have he : Real.exp (-(1*T t^(1:ℝ))) = t := by
    rw [rpow_one,one_mul,T,one_div,log_inv,neg_neg,exp_log hp]
  rw [he]
  refine ⟨inv_nonneg.mpr ((by positivity : 0 ≤ 1/(8*t)).trans hh),?_⟩
  simpa only [one_div,inv_inv] using one_div_le_one_div_of_le
    (show 0 < 1/(8*t) by positivity) hh

theorem g_le_local (ha : 0 < a) (hab : a < b) :
    ∀ᶠ t in 𝓝[>] 0,
      g (betaC-t) ≤ w (betaC-t) (radius b t) (radius a t) + relative t/B t := by
  have hc := critical_point_bounds.1
  have he := (((Poly.const (show 0 ≤ 32*betaC by positivity)).mul_rapid
    (Rapid.gap ha hab)).add Rapid.chi_inverse.square).budget 0
  filter_upwards [he,gap_scale ha hab,CutoffRange.eventually] with t h g' ht
  obtain ⟨hγ,hub,hs⟩ := ht.subcritical
  simp only [zero_div,add_zero] at h
  have h' := g_le_w g' hγ hs hub
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hub (by norm_num :
    (0:ℝ) ≤ 32)) g'.error_nonneg
  linarith only [h,h',hm]

theorem charge_step_mono (hγ : 0 ≤ γ) (hs : Summable (G γ))
    (h : WStep γ d r D R C) (hle : C ≤ C') : WStep γ d r D R C' :=
  le_trans h (add_le_add (mul_le_mul_of_nonneg_right hle (w_uniform hγ hs D R).1)
    (div_le_div_of_nonneg_right hle (tsum_nonneg fun _ => sq_nonneg _)))

theorem charge_step (ha : 0 < a) (hab : a < b) :
    ∃ K, 1 ≤ K ∧ ∀ᶠ t in 𝓝[>] 0,
      WStep (betaC-t) (radius b t) (radius a t) (radius (b+60) t)
        (radius (b+50) t) (K*relative t) := by
  obtain ⟨J,hJ,hpath⟩ := path_scales
  obtain ⟨C,hC,h⟩ := physical_price ha hab
  have hb := ha.trans hab
  have hm : 0 < b+5 := by linarith
  have hl : 0 < b+10 := by linarith
  have h₀ := critical_point_bounds.1
  have hbudget := ((Poly.const (show 0 ≤ 16*betaC by positivity)).mul_rapid
    (Rapid.route hb (show b < b+5 by linarith) (show b+5 < b+10 by linarith) hJ.le)).budget
    (3*(16*betaC))
  let K := max 1 (3*C)
  refine ⟨K,le_max_left _ _,?_⟩
  filter_upwards [h,radius_order hb (show b < b+5 by linarith) 2,
    radius_order hm (show b+5 < b+10 by linarith) 2,radius_bounds hl,
    shell_bound hl,radius_order ha (show a < b+10 by linarith) 2,
    CutoffRange.eventually,hbudget] with t hu h₁ h₂ h₃ hf ho ht he
  have hp := ht.pos
  obtain ⟨hγ,hub,hs⟩ := ht.subcritical
  have hw : Window t t := ⟨ht.1,le_rfl,by linarith only [hp]⟩
  have havg := hu t hw hγ hs
  have h₄ := h₃.1
  have ha₁ := hpath (radius (b+10) t) (radius (b+5) t) (by omega) (by omega)
  have ha₂ := hpath (radius (b+5) t) (radius b t) (by omega) (by omega)
  have ht₁ : infiniteBubble (betaC-t) - bubble (G (betaC-t)) (radius (b+10) t) ≤
      bandMass b t t := hf
  have ht₂ : infiniteBubble (betaC-t) - bubble (G (betaC-t)) (radius a t) ≤
      bandMass b t t :=
    (sub_le_sub_left (bubble_mono _ (show radius (b+10) t ≤ radius a t by omega)) _).trans ht₁
  have hr : 0 ≤ relative t := by unfold relative width; positivity
  have hz : 0 ≤ 3*(1/T t^3) + routeError J (radius (b+10) t) (radius (b+5) t) (radius b t) := by
    unfold routeError pathProfile
    positivity
  have hd := step_of_full hγ hs (show 0 ≤ 3*(C*relative t) by positivity) hz
    (havg.mono fun S g => g.full hub (by omega) (by omega) (by omega) ha₁ ha₂ ht₁ ht₂)
  have hq := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hub
    (show (0:ℝ) ≤ 16 by norm_num)) hz
  have hx := mul_le_mul_of_nonneg_right (show 3*C ≤ K from le_max_right _ _) hr
  rw [mul_assoc] at hx
  have hx' := mul_le_mul_of_nonneg_right hx (w_uniform hγ hs (radius (b+60) t)
    (radius (b+50) t)).1
  have hB : 0 ≤ B t := zero_le_one.trans (ht.clock_bounds.1.trans ht.clock_bounds.2.1)
  have hk := div_le_div_of_nonneg_right (le_mul_of_one_le_left hr
    (show 1 ≤ K from le_max_left _ _)) hB
  unfold WStep
  unfold B at he hk
  rw [show 3*(16*betaC)/T t^3 = 16*betaC*(3*(1/T t^3)) by ring] at he
  linarith only [hd,he,hq,hx',hk]

end
end IsingLattice.Narrow
