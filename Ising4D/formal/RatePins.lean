import Ising4D.formal.PinDeficit
import Ising4D.formal.NarrowGrid
import Ising4D.formal.PhysicalCutoff

/-!
# Two signed pin comparisons in a physical-temperature window

Choose the radii with t and all correlations with s. The lower bound
on a retained pole may be weakened to (4/T(s))^8. The logarithm at
the smaller available displacement still pays for the reference pin.
-/

namespace IsingLattice.Thermal.Physical
noncomputable section

open Real Filter Charges Narrow PalmEstimate Grid
open scoped Topology

variable {a b c t s : ℝ}

theorem threshold_price (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      c ≤ threshold s * log (2+(radius a t:ℝ))^(16:ℝ) := by
  filter_upwards [radius_bounds ha,T_atTop.eventually_ge_atTop (6*(c+1))]
    with t h ht s hs
  have hp : 0 < T t := by linarith only [hc,ht]
  have hp' := hp.trans_le (T_antitone hs.1 hs.2.1)
  have hr : 0 < (radius a t:ℝ) := by exact_mod_cast (show 0 < radius a t by have := h.1; omega)
  have hl := h.2.2.2.1.trans (log_le_log hr (le_add_of_nonneg_left zero_le_two))
  have hx : c ≤ (T t/6)^8 :=
    le_trans (by linarith only [ht] : c ≤ T t/6)
      (le_self_pow₀ (by linarith only [ht,hc]) (by decide))
  rw [threshold,show (16:ℝ) = ↑(16:ℕ) by norm_num,Real.rpow_natCast,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact (mul_le_mul hx (pow_le_pow_left₀ hp'.le hs.2.2 8) (by positivity) (by positivity)).trans
    (le_trans (le_of_eq (by ring) : (T t/6)^8*(3/2*T t)^8 ≤ 4^8*(T t/4)^16)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 16) (by norm_num)))

theorem pin_products (ha : 0 < a) (hab : a < b) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      PinProducts (betaC-s) (radius b t) (radius a t)
        (logPrice (radius b t) (radius a t)) (threshold s) := by
  obtain ⟨J,hJ⟩ := admissible_gap (show 0 < 2/(b-a) from div_pos (by norm_num)
    (sub_pos.mpr hab)) (show (0:ℝ)<1/100 by norm_num) zero_lt_one (by norm_num : (0:ℝ) ≤ 16)
  filter_upwards [CutoffRange.eventually,grid_cutoff,radius_bounds ha,
    radius_bounds (ha.trans hab),Temperature.radius_lt ha hab,Temperature.radius_gap_le ha hab,
    (radius_log_top ha).eventually_ge_atTop J,threshold_price ha zero_lt_one,
    (eventually_le_nhds (half_pos critical_point_bounds.1)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))]
    with t ht hcut hu hv hr hg hj he hβ s hs o y hy hh
  have hM := uniform_cutoff (hcut.restrict ht.1.le hu.2.2.2.2.2) hs.2.1
  refine hJ o _ hs.1 (hs.2.1.trans hβ) hM ((by decide : 1 ≤ 2).trans hv.1) hr hj hg ?_
  refine Or.inr (Or.inl ⟨y,hy,(he s hs).trans ?_,rfl⟩)
  have hl : 0 ≤ log (2+(radius a t:ℝ)) :=
    log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) (radius a t)])
  apply mul_le_mul hh _ (Real.rpow_nonneg hl _) ((threshold_pos
    (ht.pos.trans_le (T_antitone hs.1 hs.2.1))).le.trans hh)
  exact Real.rpow_le_rpow hl
    (Real.log_le_log (by positivity) (add_le_add_left (Nat.cast_le.mpr hy) _)) (by norm_num)

end
end IsingLattice.Thermal.Physical
