import Ising4D.formal.NarrowCosts
import Ising4D.formal.TemperatureScale
import Ising4D.formal.GridDraw

/-!
# Uniform annular comparisons at fixed offsets below the thermal scale

The radii are selected using t. Every smaller positive deficit s
admits the same comparison at βc−s, with no comparison of T(s) and
T(t) required. The terminal rule is evaluated at the actual deficit.
-/

namespace IsingLattice.Narrow

noncomputable section

open Filter Real Thermal PalmEstimate Grid
open scoped Topology

variable {a b c₀ C₀ t s : ℝ} {m : ℕ}

theorem uniform_cutoff (hc : Cutoff t m) (hst : s ≤ t) : Cutoff s m :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left hst (by
    have := criticalIR_pos
    positivity)) hc

theorem deep_admissible (ha : 0 < a) (hab : a < b) (hc : 0 < c₀) (hC : 0 ≤ C₀)
    (P : ℕ) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s : ℝ, 0 < s → s ≤ t → ∀ (o : Site) (h : Site → ℝ),
      Admissible (betaC-s) o (radius a t) c₀ C₀ h →
      Comparison (betaC-s) o h (radius b t) (radius b t) (radius a t) (1/T t^P) := by
  obtain ⟨J,hJ⟩ := admissible_gap (show 0 < 2/(b-a) from div_pos (by norm_num)
    (sub_pos.mpr hab)) (show (0:ℝ)<1/100 by norm_num) hc hC
  filter_upwards [CutoffRange.eventually,grid_cutoff,radius_bounds ha,
    radius_bounds (ha.trans hab),Temperature.radius_lt ha hab,Temperature.radius_gap_le ha hab,
    (radius_log_top ha).eventually_ge_atTop J,Rapid.mesh ha hab P,
    (eventually_le_nhds (half_pos critical_point_bounds.1)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))]
    with t ht hcut hu hv hr hg hj he hβ s hs hst o h hh
  have hM := uniform_cutoff (hcut.restrict ht.1.le hu.2.2.2.2.2) hst
  have hx := hJ o h hs (hst.trans hβ) hM
    ((by decide : 1 ≤ 2).trans hv.1) hr hj hg hh
  exact hx.restrict le_rfl le_rfl le_rfl
    ((le_div_iff₀ (pow_pos ht.pos P)).mpr he.2)

theorem deep_comparison (ha : 0 < a) (hab : a < b) (P : ℕ) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s : ℝ, 0 < s → s ≤ t → ∀ o : Site,
      Comparison (betaC-s) o (fun _ => (chi (betaC-s))⁻¹)
        (radius b t) (radius b t) (radius a t) (1/T t^P) := by
  filter_upwards [deep_admissible ha hab zero_lt_one zero_le_one P]
    with t h s hs hst o
  exact h s hs hst o _ (Or.inl rfl)

theorem radius_power (ha : 0 < a) (hab : a < b) (P : ℕ) :
    ∀ᶠ t in 𝓝[>] 0, (radius b t:ℝ)*T t^P ≤ radius a t := by
  filter_upwards [Rapid.radius_ratio ha hab P,radius_bounds ha] with t hr hu
  have hp : 0 < (radius a t:ℝ) := by exact_mod_cast (by have := hu.1; omega : 0 < radius a t)
  rw [div_mul_eq_mul_div,div_le_iff₀ hp,one_mul] at hr
  exact hr.2

end
end IsingLattice.Narrow
