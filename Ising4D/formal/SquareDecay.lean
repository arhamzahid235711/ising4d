import Ising4D.formal.SquareScales

/-!
# Comparison errors decay faster than any inverse power of T

The two exceptional events need only the elementary sphere sum
and the one-visit cost in a translated box. Their powers are
controlled separately before multiplying by the bubble clock.
-/

namespace IsingLattice.Thermal.Physical

open Filter Real Charges Grid Narrow PalmEstimate Loss
open scoped Classical Topology
noncomputable section

variable {t s K C : ℝ}

theorem sq_price_rapid : Rapid sqPrice := by
  have hc : 0 < decayRate * ((1:ℝ)/1024)^((1:ℝ)/4) := by
    have := decayRate_pos; positivity
  apply (Rapid.exp hc (by norm_num : (0:ℝ)<1/4)).bound
  filter_upwards [square_scales] with t h
  refine ⟨(sqPrice_pos t).le,?_⟩
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  rw [mul_assoc,← Real.mul_rpow (by norm_num) h.T_pos.le]
  apply mul_le_mul_of_nonneg_left _ decayRate_pos.le
  have hp := h.T_pos
  exact Real.rpow_le_rpow (by positivity) (by
    change 1/1024*T t ≤ sqGap t
    linarith only [h.price]) (by norm_num)

theorem sq_path_rapid : Rapid (fun t => pathProfile (sqLow t) (sqTest t)) := by
  have hcross : Poly (fun t => crossingLog (sqTest t)) := by
    apply (Poly.clock.pow 8).bound
    filter_upwards [square_scales] with t h
    have h₁ : (2:ℝ) ≤ sqTest t := by exact_mod_cast h.test_pos
    have h₂ : (sqTest t:ℝ)+2 ≤ 2*(sqTest t:ℝ) := by linarith
    have h₃ := log_le_log (by positivity) h₂
    rw [log_mul (by norm_num) (by linarith)] at h₃
    refine ⟨(crossingLog_pos _).le,?_⟩
    apply pow_le_pow_left₀ (log_nonneg (by linarith : (1:ℝ) ≤ sqTest t+(2:ℝ)))
    linarith only [h₃,h.upper₂,h.clock,log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  apply (hcross.pow 2).mul_rapid
  apply Rapid.sqrt
  apply (Rapid.exp (by norm_num : (0:ℝ)<1/1024) zero_lt_one).bound
  filter_upwards [square_scales] with t h
  have hl := h.low_pos
  have hm := h.test_pos
  refine ⟨by positivity,?_⟩
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_div (by positivity) (by positivity),
    log_exp,rpow_one]
  linarith only [h.lower₂,h.upper₁,h.clock]

def sqFalse (t : ℝ) := falseBudget irCost (2*sqEnd t) (sqClear t)
def sqClose (t : ℝ) := closeBudget irCost (sqClear t) (sqRadius t)

theorem sq_false_rapid : Rapid sqFalse := by
  have hratio : Rapid (fun t => (sqEnd t:ℝ)^4/sqClear t) := by
    apply (Rapid.exp (by norm_num : (0:ℝ)<1/64) zero_lt_one).bound
    filter_upwards [square_scales] with t h
    have hp := h.end_pos; have hd := h.clear_pos
    refine ⟨by positivity,?_⟩
    rw [← log_le_log_iff (by positivity) (exp_pos _),log_div (by positivity) (by positivity),
      log_pow,log_exp,rpow_one]
    push_cast
    linarith only [h.upper₃,h.lower₄,h.clock]
  have hi := irCost_pos
  apply ((Poly.const (by positivity : 0 ≤ 81*2^4*(80*(4*irCost)^2))).mul_rapid hratio).bound
  filter_upwards [square_scales] with t h
  have hd := h.clear_pos
  unfold sqFalse falseBudget
  push_cast
  refine ⟨by positivity,le_of_eq ?_⟩
  field_simp
  ring

theorem sq_close_rapid : Rapid sqClose := by
  have hratio : Rapid (fun t => (sqClear t:ℝ)^4/(sqRadius t:ℝ)^2) := by
    apply (Rapid.exp (by norm_num : (0:ℝ)<1/4) zero_lt_one).bound
    filter_upwards [square_scales] with t h
    have hd := h.clear_pos; have hr := h.radius_pos
    refine ⟨by positivity,?_⟩
    rw [← log_le_log_iff (by positivity) (exp_pos _),log_div (by positivity) (by positivity),
      log_pow,log_pow,log_exp,rpow_one]
    push_cast
    linarith only [h.upper₄,h.lo]
  have hi := irCost_pos
  apply ((Poly.const (by positivity : 0 ≤ 81*(4*irCost))).mul_rapid hratio).bound
  refine Eventually.of_forall fun t => ?_
  unfold sqClose closeBudget
  exact ⟨by positivity,le_of_eq (by ring)⟩

theorem sq_error (hK : 0 ≤ K) :
    Rapid (fun t => T t^2 * (K*sqFalse t + 3*sqPrice t + sqClose t)) :=
  (Poly.clock.pow 2).mul_rapid (((Poly.const hK).mul_rapid sq_false_rapid).add
    ((Poly.const (by norm_num : (0:ℝ)≤3)).mul_rapid sq_price_rapid) |>.add sq_close_rapid)

theorem sq_path_error (hK : 0 ≤ K) :
    Rapid (fun t => 2*(K * pathProfile (sqLow t) (sqTest t)) + sqPrice t) :=
  ((Poly.const zero_le_two).mul_rapid ((Poly.const hK).mul_rapid sq_path_rapid)).add sq_price_rapid

end
end IsingLattice.Thermal.Physical
