import Ising4D.formal.PinScale

/-!
# Discarded terminal costs before spatial inversion

Use the original free infrared estimate, the rough susceptibility
bounds and the weighted first-exit second moment. The far cutoff is
the integer part of t^(-1/2) T². The resulting O(T⁻²) error is small
enough after multiplication by the outer square sum.
-/

namespace IsingLattice.Narrow
noncomputable section
open Filter Real Thermal PalmEstimate Charges
open scoped Topology

variable {t a C : ℝ} {k : ℕ}

theorem far_volume (ht : CutoffRange t) :
    (1+(farRadius t:ℝ))^2 ≤ 32 * (T t)^4 * chi (betaC-t) := by
  have hf : 1 ≤ (farRadius t:ℝ) := by exact_mod_cast (bin_cover ht).1
  have he : (farRadius t:ℝ) ≤ exp (T t/2) * (T t)^2 := by
    have he : (farRadius t:ℝ) ≤ exp (T t/2 + 2*log (T t)) := Nat.floor_le (exp_pos _).le
    rw [exp_add,two_mul,exp_add,exp_log ht.pos] at he
    simpa only [exp_log ht.pos,sq] using he
  have hu : exp (T t/2)^2 ≤ 8*chi (betaC-t) := by
    apply (mul_le_mul_right ht.1).mp
    rw [exp_clock ht.1]
    have hh := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<8) ht.1)).mp
      (chi_lower ht.1 ht.2.1)
    linarith only [hh]
  have h1 : 1+(farRadius t:ℝ) ≤ 2 * (exp (T t/2) * (T t)^2) := by linarith
  exact (pow_le_pow_left₀ (by positivity) h1 2).trans (by
    rw [mul_pow,mul_pow]
    linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ (T t)^4 by positivity)])

theorem thin_volume (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] 0, (radius a t:ℝ)^2 * (T t)^2 ≤ 8 * chi (betaC-t) := by
  filter_upwards [CutoffRange.eventually,radius_bounds (half_pos ha),
    (Rapid.radius_ratio (half_pos ha) (half_lt_self ha)).square 2] with t ht h hh
  have hp : 0 < (radius (a/2) t:ℝ) := by
    exact_mod_cast (show 0 < radius (a/2) t by have := h.1; omega)
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul] at hh
  exact hh.2.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h.2.2.2.2.2) 2).trans
    ht.terminal)

theorem close_terminal (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] 0, irCost * (1+40*(radius a t:ℝ)*(radius a t+1)) / chi (betaC-t) ≤
      648 * irCost / (T t)^2 := by
  filter_upwards [CutoffRange.eventually,radius_bounds ha,thin_volume ha] with t ht h hh
  have hp := ht.pos
  have hχ := chi_pos ht.subcritical.1 ht.subcritical.2.2
  have hR : 1 ≤ (radius a t:ℝ) := by exact_mod_cast (show 1 ≤ radius a t by have := h.1; omega)
  have hb : (1+40*(radius a t:ℝ)*(radius a t+1)) ≤ 81*(radius a t:ℝ)^2 := by
    nlinarith only [hR]
  rw [div_le_div_iff₀ hχ (by positivity)]
  have hi := irCost_pos
  linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ irCost*(T t)^2 by positivity),
    mul_le_mul_of_nonneg_left hh hi.le]

theorem weak_terminal_bound (ht : CutoffRange t) :
    threshold t * (1+(farRadius t:ℝ))^2 * (81+625*(binCount t:ℝ)) / chi (betaC-t) ≤
      (4^8*32*weakCost) / (T t)^2 := by
  have hp := ht.pos
  have hχ := chi_pos ht.subcritical.1 ht.subcritical.2.2
  have h1 : 1 ≤ T t := by linarith only [ht.2.2.1]
  have hu : (binCount t:ℝ) < T t * (log 2)⁻¹ + 1 := by
    rw [← div_eq_mul_inv]
    exact Nat.ceil_lt_add_one (div_nonneg hp.le (log_pos (by norm_num : 1 < (2:ℝ))).le)
  have hb : 81+625*(binCount t:ℝ) ≤ weakCost * (T t)^2 := by
    refine le_trans (b := weakCost * T t) ?_
      (mul_le_mul_of_nonneg_left (by nlinarith only [h1]) weakCost_pos.le)
    unfold weakCost
    have hc : 0 < bubbleBudget irCost := coarse_budget Sliding.infrared
    linarith only [hu,h1,mul_pos hc hp]
  have ht' := threshold_pos hp
  refine (div_le_div_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left (far_volume ht) ht'.le) hb (by positivity) (by positivity)) hχ.le).trans_eq ?_
  rw [threshold]
  field_simp
  ring

theorem tail_terminal (ht : CutoffRange t) (h : (2*(k:ℝ)+1)*√t ≤ C*T t) :
    304 * (2*(k:ℝ)+1)^2 / ((farRadius t:ℝ)+1)^2 ≤ 1216*C^2/(T t)^2 := by
  have h₁ := ht.pos
  have h₂ := ht.1
  have h₃ := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow,sq_sqrt ht.1.le,mul_pow] at h₃
  have hf : (T t)^4 ≤ 4*((farRadius t:ℝ)+1)^2*t := by
    refine ht.far.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (by norm_num)) ht.1.le)
    exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply (mul_le_mul_right (mul_pos h₂ (sq_pos_of_pos h₁))).mp
  linarith only [mul_le_mul_of_nonneg_right h₃
    (show 0 ≤ (T t)^4 by positivity),
    mul_le_mul_of_nonneg_left hf (show 0 ≤ C^2*(T t)^2 by positivity)]

theorem terminal_estimate (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] 0, terminalCost (betaC-t) irCost
      (threshold t) (radius a t) (farRadius t) (binCount t) ≤ C / T t^2 := by
  obtain ⟨C,hC,h⟩ := envelope_witness near_axial
    (div_pos dpConstant_pos (mul_pos (by norm_num) critical_point_bounds.1))
    sharp_axial_lattice Sliding.infrared
  have hi := irCost_pos
  have hw := weakCost_pos
  refine ⟨648*irCost+4^8*32*weakCost+1216*C^2,by positivity,?_⟩
  filter_upwards [CutoffRange.eventually,close_terminal ha,h] with t ht hn hh
  obtain ⟨k,⟨S,hS⟩,hk⟩ := hh
  refine (terminalCost_le ht.subcritical.1 ht.subcritical.2.2 hS).trans ?_
  rw [add_div,add_div,add_div]
  exact add_le_add (add_le_add hn (weak_terminal_bound ht)) (tail_terminal ht hk)

end
end IsingLattice.Narrow
