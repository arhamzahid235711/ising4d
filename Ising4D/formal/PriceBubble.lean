import Ising4D.formal.PriceFast

/-!
# Ordinary spin sums at unequal clocks

The mark observations are taken at clock T(t)/8. Sliding shows that
they contain a fixed fraction of the entire spin bubble at the actual
temperature s. In the same comparison, a restricted annulus with both
ends at clock t costs only a relative O(T(t)^(-99/100)).
-/

namespace IsingLattice.Narrow
noncomputable section

open Filter Real Thermal PalmEstimate Thermal.Physical
open scoped Topology

variable {s t a b : ℝ}

theorem slide_relative {γ τ c H : ℝ} {n m : ℕ}
    (hγ : 0 ≤ γ) (hu : γ ≤ betaC) (hn : 2 ≤ n) (hm : 2*n ≤ m)
    (ht : 0 < τ) (hc : 0 < c) (hl : τ/c ≤ log n)
    (hh : log m - log n ≤ H) :
    bubble (G γ) m - bubble (G γ) n ≤
      c*relativeCost*bubble (G γ) n * H / τ := by
  let f := bubble (G γ)
  have hd := sub_nonneg.mpr (bubble_mono (G γ) (show n ≤ m by omega))
  have hk : 0 ≤ f n := zero_le_one.trans (bubble_one _ (G_zero hγ) _)
  have he : (f m - f n)*(τ/c) ≤ relativeCost*f n*H :=
    ((mul_le_mul_of_nonneg_left hl hd).trans (Sliding.slide hγ hu hn hm)).trans
      (mul_le_mul_of_nonneg_left hh (mul_nonneg relativeCost_nonneg hk))
  rw [← mul_div_assoc,div_le_iff₀ hc] at he
  exact (le_div_iff₀ ht).mpr (he.trans_eq (by ring))

theorem restricted_band (ha : 0 < a) (hab : a < b) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      bubble (G (betaC-s)) (radius a t) - bubble (G (betaC-s)) (radius b t) ≤
        shellCost b * B s * relative t := by
  have hb := ha.trans hab
  filter_upwards [radius_bounds ha,radius_bounds hb,radius_order ha hab 2,
    eventually_prefix CutoffRange.eventually,CutoffRange.eventually,width_top.eventually_ge_atTop 1]
    with t hu hv hr hs ht hw s h
  obtain ⟨hγ,hγ',hG⟩ := (hs s ⟨h.1,h.2.1⟩).subcritical
  have hl : log (radius a t) - log (radius b t) ≤ (b+2)*width t := by
    linarith only [hu.2.2.2.2.1,hv.2.1,hw]
  have hm : bubble (G (betaC-s)) (radius b t) ≤ B s :=
    (G_sq_summable hγ hG).sum_le_tsum _ (fun _ _ => sq_nonneg _)
  have hk := zero_le_one.trans (bubble_one _ (G_zero hγ) (radius b t))
  have hp := relativeCost_nonneg
  have hw' : 0 ≤ relative t := div_nonneg (zero_le_one.trans hw) ht.pos.le
  apply (slide_relative hγ hγ' hv.1 hr ht.pos (by norm_num : (0:ℝ)<4) hv.2.2.2.1 hl).trans
  rw [show 4*relativeCost*bubble (G (betaC-s)) (radius b t)*((b+2)*width t)/T t =
      4*relativeCost*(b+2)*bubble (G (betaC-s)) (radius b t)*relative t by unfold relative; ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (le_add_of_nonneg_left farCost_pos.le) hm hk (shellCost_pos hb).le) hw'

def markFactor := 2*(1+32*relativeCost)

theorem markFactor_pos : 0 < markFactor := by
  have := relativeCost_nonneg
  unfold markFactor
  positivity

theorem small_fraction :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      B s ≤ markFactor * bubble (G (betaC-s)) (smallRadius 3 t) := by
  filter_upwards [micro_bounds (by norm_num : (0:ℝ)<3),eventually_prefix
    ((radius_bounds zero_lt_one).and ((shell_half zero_lt_one).and CutoffRange.eventually)),
    T_atTop.eventually_ge_atTop (8*log 2),CutoffRange.eventually]
    with t h hh ht ht' s hs
  obtain ⟨hu,hv,hc⟩ := hh s ⟨hs.1,hs.2.1⟩
  obtain ⟨hγ,hγ',_⟩ := hc.subcritical
  have h₁ : 2*smallRadius 3 t ≤ radius 1 s := by
    have hr : 0 < smallRadius 3 t := by have := h.1; omega
    have hr' : 0 < radius 1 s := by have := hu.1; omega
    exact_mod_cast ratio_from_log hr hr' zero_lt_two
      (by linarith only [h.2.2,hu.2.2.2.1,T_antitone hs.1 hs.2.1,ht,ht'.pos])
  have h₂ : log (radius 1 s) - log (smallRadius 3 t) ≤ T t := by
    linarith only [h.2.1,hu.2.2.2.2.1,hs.2.2,ht'.pos]
  have he := slide_relative hγ hγ' h.1 h₁ ht'.pos (by norm_num : (0:ℝ)<32) h.2.1 h₂
  rw [mul_div_cancel_right₀ _ ht'.pos.ne'] at he
  unfold markFactor
  linarith only [he,hv]

theorem mark_reciprocal :
    ∃ U, 0 ≤ U ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      meanReciprocal (betaC-s) (smallRadius 3 t) ≤ U / B s := by
  obtain ⟨V,hV,h⟩ := reciprocal_near
  refine ⟨V*markFactor,mul_nonneg hV markFactor_pos.le,?_⟩
  filter_upwards [small_fraction,eventually_prefix h,eventually_prefix CutoffRange.eventually,
    price_time] with t hf hm hc ht s hs
  have hγ := (hc s ⟨hs.1,hs.2.1⟩).subcritical.1
  have hB := zero_lt_one.trans_le ((ht s hs).large.trans (ht s hs).mono)
  apply (hm s ⟨hs.1,hs.2.1⟩ _).trans
  rw [div_le_div_iff₀ (zero_lt_one.trans_le (bubble_one _ (G_zero hγ) _)) hB,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf s hs) hV

end
end IsingLattice.Narrow
