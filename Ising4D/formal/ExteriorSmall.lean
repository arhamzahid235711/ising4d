import Ising4D.formal.ExteriorHoles
import Ising4D.formal.RateTime

/-!
# Room for the local inverse in a wide window

Use a distinct clock T/8 to make a union bound over a marked ball
effective against a Palm visit. Sliding gives a fixed fraction of the
ordinary spin bubble even at this smaller clock. The outer shell of
the sum is still placed using T, not T/8.
-/

namespace IsingLattice.Gest
noncomputable section
open Real Filter Narrow Thermal PalmEstimate Thermal.Physical
open scoped Topology

variable {a b t s : ℝ} {f : ℝ → ℝ}

def shortTime (t : ℝ) := exp ((-1/8)*T t)

def tiny (a t : ℝ) := radius a (shortTime t)

theorem short_clock (t : ℝ) : T (shortTime t) = T t/8 := by
  rw [show T (shortTime t) = log (1/shortTime t) from rfl,one_div,log_inv,shortTime,log_exp]
  ring

theorem short_limit : Tendsto shortTime (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_exp_atBot.comp
    (Tendsto.const_mul_atTop_of_neg (show (-1:ℝ)/8 < 0 by norm_num) T_atTop),
    Eventually.of_forall fun _ => exp_pos _⟩

theorem short_rapid (h : Rapid f) : Rapid (fun t => f (shortTime t)) := by
  intro n
  filter_upwards [short_limit.eventually (h (n+1)),
    (T_atTop.comp short_limit).eventually_ge_atTop ((8:ℝ)^n),CutoffRange.eventually]
    with t he hu ht
  change 8^n ≤ T (shortTime t) at hu
  have hm : T t = 8 * T (shortTime t) := by rw [short_clock]; ring
  refine ⟨he.1,le_trans (mul_le_mul_of_nonneg_left ?_ he.1) he.2⟩
  rw [hm,mul_pow,pow_succ']
  exact mul_le_mul_of_nonneg_right hu
    (pow_nonneg (by rw [short_clock]; exact div_nonneg ht.pos.le (by norm_num)) _)

theorem tiny_bounds (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] 0, 2 ≤ tiny a t ∧ T t/32 ≤ log (tiny a t) ∧
      log (tiny a t) ≤ T t/16 := by
  filter_upwards [short_limit.eventually (radius_bounds ha)] with t h
  unfold tiny
  rw [short_clock] at h
  exact ⟨h.1,by linarith only [h.2.2.2.1],by linarith only [h.2.2.2.2.1]⟩

theorem tiny_room (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ t in 𝓝[>] 0, 2 * tiny a t ≤ radius b t := by
  filter_upwards [tiny_bounds ha,radius_bounds hb,T_atTop.eventually_ge_atTop (8*log 2)]
    with t hu hv ht
  have hm := hu.1
  have hn := hv.1
  exact_mod_cast ratio_from_log (show 0 < tiny a t by omega)
    (show 0 < radius b t by omega) (show 0 < (2:ℝ) by norm_num)
    (by linarith only [hu.2.2,hv.2.2.2.1,ht,log_pos (by norm_num : (1:ℝ) < 2)])

theorem mask_rapid (ha : 0 < a) (hb : 0 < b) :
    Rapid (fun t => nearMask irCost (radius b t) (tiny a t)) := by
  have hi := irCost_pos
  apply ((Poly.const (show 0 ≤ 162*irCost by positivity)).mul_rapid
    (Rapid.exp (show (0:ℝ)<1/4 by norm_num) zero_lt_one)).bound
  filter_upwards [tiny_bounds ha,radius_bounds hb] with t hn hu
  have hx : 1 ≤ (tiny a t:ℝ) := by exact_mod_cast (show 1 ≤ tiny a t by have := hn.1; omega)
  have hp := zero_lt_one.trans_le hx
  have hq : 0 < (radius b t:ℝ) := by exact_mod_cast (show 0 < radius b t by have := hu.1; omega)
  have he : (tiny a t:ℝ)^4 / (radius b t:ℝ)^2 ≤ Real.exp (-(1/4*T t^(1:ℝ))) := by
    rw [← log_le_log_iff (by positivity) (exp_pos _),log_div (by positivity) (by positivity),
      log_pow,log_pow,log_exp,rpow_one]
    push_cast
    linarith only [hn.2.2,hu.2.2.2.1]
  unfold nearMask
  refine ⟨by positivity,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 162*irCost))
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (show 2*(tiny a t:ℝ)+1 ≤ 3*tiny a t by linarith only [hx]) 4)
      (by positivity : 0 ≤ 2*(irCost/(radius b t:ℝ)^2))).trans_eq (by ring)

def tinyFactor := 2*(1+32*relativeCost)

theorem tinyFactor_pos : 0 < tinyFactor := by
  have := relativeCost_nonneg
  unfold tinyFactor
  positivity

theorem tiny_fraction (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, s ≤ t →
      B t ≤ tinyFactor * bubble (G (betaC-s)) (tiny a t) := by
  filter_upwards [tiny_bounds ha,tiny_room ha zero_lt_one,shell_half zero_lt_one,
    radius_bounds zero_lt_one,CutoffRange.eventually] with t hr hu hl hw ht s hs
  let k := bubble (G (betaC-t)) (tiny a t)
  let d := bubble (G (betaC-t)) (radius 1 t) - k
  have hd : 0 ≤ d := sub_nonneg.mpr (bubble_mono _ (show tiny a t ≤ radius 1 t by omega))
  have hk : 0 ≤ k := zero_le_one.trans (bubble_one _ (G_zero ht.subcritical.1) _)
  have hi := (mul_le_mul_of_nonneg_left hr.2.1 hd).trans
    (Sliding.slide ht.subcritical.1 ht.subcritical.2.1 hr.1 hu)
  have hj : log (radius 1 t) - log (tiny a t) ≤ T t := by
    linarith only [hw.2.2.2.2.1,hr.2.1,ht.pos]
  have h : d ≤ 32*relativeCost*k := by
    apply (mul_le_mul_right ht.pos).mp
    have hf : d*(T t/32) ≤ relativeCost*k*T t := hi.trans
      (mul_le_mul_of_nonneg_left hj (mul_nonneg relativeCost_nonneg hk))
    rw [← mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℝ)<32)] at hf
    exact hf.trans_eq (by ring)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (inner_mono ht.subcritical.1 (sub_le_sub_left hs betaC) (tiny a t)) tinyFactor_pos.le)
  unfold tinyFactor
  unfold d k at h
  linarith only [h,hl]

end
end IsingLattice.Gest
