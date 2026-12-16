import Ising4D.formal.SingleOverlap
import Ising4D.formal.CouplingG
import Ising4D.formal.Sharpness

/-!
# The pivotal interaction estimate on ℤ⁴

This instantiates every input of IsingOverlap.pivotal_bound with the
free nearest-neighbour Ising model. The only assumptions of the main
result are nonnegative coupling and summable G, or equivalently here
a strictly subcritical nonnegative inverse temperature. In particular
there is no mixing assumption or lower bound on g.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent MeasureTheory Filter Cylinder
open scoped Topology ENNReal Classical

variable {β : ℝ}

theorem susceptibility_eq_ofReal (hβ : 0 ≤ β) (hs : Summable (G β)) :
    ∑' x, ENNReal.ofReal (G β x) = ENNReal.ofReal (chi β) :=
  (ENNReal.ofReal_tsum_of_nonneg (G_nonneg hβ) hs).symm

theorem bubble_eq_ofReal (hβ : 0 ≤ β) (hs : Summable (G β)) :
    ∑' x, ENNReal.ofReal (G β x) ^ 2 = ENNReal.ofReal (infiniteBubble β) := by
  rw [infiniteBubble,ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (G_sq_summable hβ hs)]
  exact tsum_congr fun x => (ENNReal.ofReal_pow (G_nonneg hβ x) 2).symm

theorem single_size_upper (hβ : 0 ≤ β) (hs : Summable (G β)) :
    (∑' v, starCurrent β 0 (visits 0 v)) ≤ ENNReal.ofReal (chi β) := by
  rw [← susceptibility_eq_ofReal hβ hs]
  exact ENNReal.tsum_le_tsum fun v => by simpa only [sub_zero] using star_visit_le hβ hs 0 v

theorem pivotal_q_upper (hβ : 0 ≤ β) (hs : Summable (G β)) :
    4 * Real.sinh (2*β) * q β ≤ 1 - (chi β)⁻¹ := by
  have h := (single_size_lower hβ hs).trans (single_size_upper hβ hs)
  have hp := chi_pos hβ hs
  rw [← ENNReal.ofReal_mul hp.le,ENNReal.ofReal_le_ofReal_iff hp.le] at h
  rw [le_sub_iff_add_le']
  apply le_of_mul_le_mul_left _ hp
  rw [mul_one]
  exact h

theorem pivotal_factor_nonneg (hβ : 0 ≤ β) (hs : Summable (G β)) :
    0 ≤ (chi β)⁻¹ + 4 * Real.sinh (2*β) * q β := by
  have h := mul_nonneg zero_le_two hβ
  exact add_nonneg (inv_nonneg.mpr (chi_pos hβ hs).le)
    (mul_nonneg (mul_nonneg (by norm_num) (h.trans (self_le_sinh h))) (q_nonneg hβ))

theorem pivotal_factor_le (hβ : 0 ≤ β) (hs : Summable (G β)) :
    8 * β * q β ≤ (chi β)⁻¹ + 4 * Real.sinh (2*β) * q β := by
  refine le_add_of_nonneg_of_le (inv_nonneg.mpr (chi_pos hβ hs).le)
    (mul_le_mul_of_nonneg_right ?_ (q_nonneg hβ))
  linarith only [self_le_sinh (mul_nonneg zero_le_two hβ)]

theorem pivotal_lower (hβ : 0 ≤ β) (hs : Summable (G β)) :
    ((chi β)⁻¹ + 4 * Real.sinh (2*β) * q β)^4 ≤ 4 * infiniteBubble β * g β := by
  have hp := chi_pos hβ hs
  have he := IsingOverlap.pivotal_bound (singleLaw β 0) profile (fun x => ENNReal.ofReal (G β x))
    (ENNReal.ofReal (chi β)) (ENNReal.ofReal ((chi β)⁻¹ + 4 * Real.sinh (2*β) * q β))
    (ENNReal.ofReal (g β)) (susceptibility_eq_ofReal hβ hs)
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    ((single_size_lower hβ hs).trans_eq (profile_size hβ hs 0).symm)
    ((profile_hits hβ hs).trans_eq (star_hit_total hβ hs))
    (profile_visit_bound hβ hs)
  have hb : 0 ≤ infiniteBubble β := tsum_nonneg fun _ => sq_nonneg _
  rw [bubble_eq_ofReal hβ hs,← ENNReal.ofReal_pow (pivotal_factor_nonneg hβ hs)] at he
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (by norm_num) hb)
    (g_nonneg hβ hs)),ENNReal.ofReal_mul (mul_nonneg (by norm_num) hb),
    ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ))]
  norm_num
  exact he

/-- Proposition (pivlower), including the first term of the fourth power. -/
theorem pivlower (hβ : 0 < β) (hc : β < betaC) :
    4 * infiniteBubble β * g β ≥ ((chi β)⁻¹ + 4 * Real.sinh (2*β) * q β)^4 ∧
    ((chi β)⁻¹ + 4 * Real.sinh (2*β) * q β)^4 ≥ (8 * β * q β)^4 := by
  have hs := summable_of_lt_betaC hβ.le hc
  exact ⟨pivotal_lower hβ.le hs,pow_le_pow_left₀
    (mul_nonneg (mul_nonneg (by norm_num) hβ.le) (q_nonneg hβ.le)) (pivotal_factor_le hβ.le hs) _⟩

theorem g_pos (hβ : 0 ≤ β) (hs : Summable (G β)) : 0 < g β := by
  have h := mul_nonneg zero_le_two hβ
  have hp := add_pos_of_pos_of_nonneg (inv_pos.mpr (chi_pos hβ hs))
    (mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (4:ℝ)) (h.trans (self_le_sinh h))) (q_nonneg hβ))
  have hm := (pow_pos hp 4).trans_le (pivotal_lower hβ hs)
  have hb : 0 ≤ infiniteBubble β := tsum_nonneg fun _ => sq_nonneg _
  exact pos_of_mul_pos_right hm (mul_nonneg (by norm_num) hb)

/-- A pointwise premise for the nonzero-amplitude reduction, before
approximating either observable along a scale sequence. -/
theorem flow_pivotal {γ : ℝ} (hγ : 0 < γ) (hγβ : γ ≤ β) (hc : β < betaC) :
    (8 * γ)^4 / 4 * q β ^ 4 ≤ infiniteBubble β * g β := by
  have hβ := hγ.trans_le hγβ
  obtain ⟨h₁,h₂⟩ := pivlower hβ hc
  have h := (pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (8:ℝ)) hγ.le)
      (q_nonneg hβ.le))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγβ (by norm_num : 0 ≤ (8:ℝ)))
      (q_nonneg hβ.le)) 4).trans (h₂.trans h₁)
  rw [mul_pow] at h
  linarith only [h]

end
end IsingLattice
