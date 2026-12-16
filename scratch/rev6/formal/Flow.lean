import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Filter Topology Finset Real

/-!
Analytic stability of the two discrete flows. The random-current estimates
are hypotheses here. Index zero can always be taken at the start of a tail.
No positive lower bound on the marginal coordinate is assumed.
-/

namespace IsingFlow

noncomputable section

def defect (u d : ℕ → ℝ) (n : ℕ) : ℝ :=
  u (n+1) - u n - d n * u n * (1 - 3 * u n)

def gap (u : ℕ → ℝ) (n : ℕ) : ℝ := |u n - 1/3|

theorem contraction (u d : ℕ → ℝ) (n : ℕ) (h : 3 * d n * u n ≤ 1) :
    gap u (n+1) ≤ gap u n - 3 * d n * u n * gap u n + |defect u d n| := by
  unfold gap
  have he : u (n+1) - 1/3 = (1-3*d n*u n) * (u n-1/3) + defect u d n := by
    unfold defect
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr h)]
  exact le_of_eq (by ring)

theorem variable_contraction (u d : ℕ → ℝ) (n : ℕ) (h : 3 * d n * u n ≤ 1)
    (a : ℝ) (hu : a ≤ u n) (hd : 0 ≤ d n) :
    gap u (n+1) ≤ (1-3*a*d n) * gap u n + |defect u d n| := by
  apply (contraction u d n h).trans
  have hg : 0 ≤ gap u n := abs_nonneg _
  have aux := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hd) hg
  linarith


theorem movement (u d : ℕ → ℝ) (n : ℕ)
    (hu : 0 ≤ u n) (hd : 0 ≤ d n) :
    |u (n+1) - u n| ≤ 3 * d n * u n * gap u n + |defect u d n| := by
  have he : u (n+1) - u n = 3*d n*u n * (1/3-u n) + defect u d n := by
    unfold defect
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  have h3 : (0:ℝ) ≤ 3 := by norm_num
  rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg h3 hd) hu), abs_sub_comm]
  exact le_rfl

/-- Extract a summable positive drift without knowing that the coordinate
    has a nonzero limit. The initial segment does not need to be monotone. -/
theorem summable_drift {X g e : ℕ → ℝ}
    (hX : ∀ n, 0 ≤ X n) (hg : ∀ n, 0 ≤ g n) (he : ∀ n, 0 ≤ e n)
    (hs : Summable e) (h : ∀ n, g n ≤ X n - X (n+1) + e n) :
    Summable g := by
  refine ⟨⨆ s : Finset ℕ, ∑ j ∈ s, g j,
          tendsto_atTop_ciSup (Finset.sum_mono_set_of_nonneg hg) ?_⟩
  refine ⟨X 0 + (∑' j, e j), ?_⟩
  rintro a ⟨s, rfl⟩
  obtain ⟨n, hn⟩ := s.exists_nat_subset_range
  calc
    _ ≤ ∑ i ∈ range n, g i := sum_le_sum_of_subset_of_nonneg hn (fun i _ _ => hg i)
    _ ≤ ∑ i ∈ range n, (X i - X (i+1) + e i) := sum_le_sum (fun i _ => h i)
    _ = X 0 - X n + ∑ i ∈ range n, e i := by rw [sum_add_distrib, sum_range_sub']
    _ ≤ _ := add_le_add (sub_le_self _ (hX n)) (hs.sum_le_tsum _ (fun i _ => he i))

theorem limit_of_increments (x : ℕ → ℝ)
    (hs : Summable (fun n => x (n+1) - x n)) :
    ∃ a, Tendsto x atTop (𝓝 a) := by
  have h := hs.tendsto_sum_tsum_nat.add_const (x 0)
  simp only [Finset.sum_range_sub, sub_add_cancel] at h
  exact ⟨_, h⟩

theorem summable_weighted_gap (u d : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n)
    (hd : ∀ n, 0 ≤ d n) (h : ∀ n, 3 * d n * u n ≤ 1)
    (herr : Summable (defect u d)) :
    Summable (fun n => 3 * d n * u n * gap u n) := by
  apply summable_drift (X := gap u) (e := fun n => |defect u d n|)
  · exact fun n => abs_nonneg _
  · exact fun n => mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hd n)) (hu n)) (abs_nonneg _)
  · exact fun n => abs_nonneg _
  · exact herr.abs
  · intro n
    linarith [contraction u d n (h n)]

theorem limit_of_marginal (u d : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n)
    (hd : ∀ n, 0 ≤ d n) (h : ∀ n, 3 * d n * u n ≤ 1)
    (herr : Summable (defect u d)) (hInf : ¬ Summable (fun n => d n * u n)) :
    Tendsto u atTop (𝓝 (1/3)) := by
  have hW := summable_weighted_gap u d hu hd h herr
  have hsum : Summable (fun n => u (n+1) - u n) := by
    apply Summable.of_norm_bounded _ (hW.add herr.abs)
    intro n
    rw [Real.norm_eq_abs]
    exact movement u d n (hu n) (hd n)
  obtain ⟨c, hc⟩ := limit_of_increments u hsum
  suffices c = 1/3 by rwa [← this]
  by_contra hne
  have hp : 0 < |c-1/3| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have ev : ∀ᶠ n in atTop, |c-1/3|/2 < gap u n :=
    ((hc.sub_const (1/3)).abs).eventually_const_lt (half_lt_self hp)
  apply hInf
  apply Summable.of_norm_bounded_eventually _ (hW.div_const |c-1/3|)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [ev] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hd n) (hu n)), le_div_iff₀ hp]
  have ha := mul_le_mul_of_nonneg_left (show |c-1/3| ≤ 3 * gap u n by linarith)
               (mul_nonneg (hd n) (hu n))
  linarith

theorem summable_adjustment (u d : ℕ → ℝ)
    (hd : ∀ n, 0 ≤ d n) (hlim : Tendsto u atTop (𝓝 (1/3)))
    (hW : Summable (fun n => 3 * d n * u n * gap u n)) :
    Summable (fun n => d n * (1/3 - u n)) := by
  apply Summable.of_norm_bounded_eventually _ (hW.mul_left 2)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hlim.eventually_const_lt (show (1:ℝ)/6 < 1/3 by norm_num)] with n hn
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hd n), abs_sub_comm]
  have ha := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show 1 ≤ 6 * u n by linarith) (hd n))
    (abs_nonneg (u n - 1/3))
  unfold gap
  linarith


/-- The lower bound on the fourth-order interaction rules out
    integrability of the first-order drift. Its error need only vanish. -/
theorem persistent_drift (u d v err : ℕ → ℝ)
    (hd : ∀ n, 0 ≤ d n) (htop : ¬ Summable d)
    (hv : ∀ n, 0 < v n)
    (hthermal : Summable (fun n => log (v (n+1)) - log (v n) + d n * u n))
    (c : ℝ) (hc : 0 < c) (he : Tendsto err atTop (𝓝 0))
    (hpiv : ∀ᶠ n in atTop, c * v n ^ 4 ≤ u n + err n) :
    ¬ Summable (fun n => d n * u n) := by
  intro hf
  have hs : Summable (fun n => log (v (n+1)) - log (v n)) := by
    simpa only [add_sub_cancel_right] using hthermal.sub hf
  obtain ⟨L, hL⟩ := limit_of_increments (fun i => log (v i)) hs
  have hvlim : Tendsto v atTop (𝓝 (exp L)) := by
    apply ((continuous_exp.tendsto L).comp hL).congr'
    exact Eventually.of_forall fun i => exp_log (hv i)
  let a := c * exp L ^ 4 / 2
  have ha : 0 < a := half_pos (mul_pos hc (pow_pos (exp_pos L) 4))
  have hb := (((hvlim.pow 4).const_mul c).sub he).eventually_const_lt
                 (show a < c * exp L ^ 4 - 0 by unfold a at *; linarith)
  apply htop
  apply Summable.of_norm_bounded_eventually _ (hf.div_const a)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hpiv, hb] with n hn hn'
  rw [Real.norm_eq_abs, abs_of_nonneg (hd n), le_div_iff₀ ha]
  apply mul_le_mul_of_nonneg_left _ (hd n)
  linarith

#print axioms persistent_drift

/-- Here h and b denote logarithms of positive sequences. -/
theorem log_amplitude (u d h b : ℕ → ℝ)
    (hu : ∀ n, 0 ≤ u n) (hd : ∀ n, 0 ≤ d n) (hc : ∀ n, 3 * d n * u n ≤ 1)
    (herr : Summable (defect u d))
    (hthermal : Summable (fun n => h (n+1) - h n + d n * u n))
    (hbubble : Summable (fun n => b (n+1) - b n - d n))
    (hdv : ¬ Summable (fun n => d n * u n)) :
    Tendsto u atTop (𝓝 (1/3)) ∧
    ∃ L, Tendsto (fun n => h n + b n / 3) atTop (𝓝 L) := by
  have hl := limit_of_marginal u d hu hd hc herr hdv
  have hs := summable_adjustment u d hd hl (summable_weighted_gap u d hu hd hc herr)
  refine ⟨hl, limit_of_increments _ ?_⟩
  apply ((hthermal.add (hbubble.div_const 3)).add hs).congr
  intro n
  ring

#print axioms log_amplitude

/-- A logarithm estimate valid even outside a perturbative neighbourhood on
    the positive side. Use the tangent inequality twice, also at 1/x. -/
theorem log_error (x : ℝ) (hx : 1/2 ≤ x) :
    |log x - (x-1)| ≤ 2 * (x-1)^2 := by
  have hp : 0 < x := by linarith
  have hu := log_le_sub_one_of_pos hp
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hl
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  calc
    _ ≤ (x-1)^2 / x := by
      have he : (x-1)^2 / x = x-1 + (x⁻¹-1) := by
        field_simp
        ring
      rw [he]
      linarith
    _ ≤ _ := by
      rw [div_le_iff₀ hp]
      nlinarith [mul_nonneg (sq_nonneg (x-1)) (sub_nonneg.mpr hx)]

def ratioError (x p : ℕ → ℝ) (n : ℕ) : ℝ := x (n+1) / x n - 1 - p n

theorem log_increment_bound (x p : ℝ) (hp : -(1/3) ≤ p)
    (he : |x - 1 - p| ≤ 1/6) :
    |log x - p| ≤ 4 * p^2 + 5 * |x - 1 - p| := by
  have hle := (abs_le.mp he).1
  have hx : 1/2 ≤ x := by linarith
  apply (abs_sub_le (log x) (x-1) p).trans
  have hs : (x - 1 - p)^2 ≤ |x - 1 - p| := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (x - 1 - p)]
  nlinarith [log_error x hx, sq_nonneg (x - 1 - 2*p)]

theorem summable_log_error (x p : ℕ → ℝ) (hx : ∀ i, 0 < x i)
    (hp : ∀ i, -(1/3) ≤ p i)
    (hc : Summable (fun i => p i ^ 2)) (he : Summable (ratioError x p)) :
    Summable (fun i => log (x (i+1)) - log (x i) - p i) := by
  apply Summable.of_norm_bounded_eventually _ ((hc.mul_left 4).add (he.abs.mul_left 5))
  rw [Nat.cofinite_eq_atTop]
  have ha := he.abs.tendsto_atTop_zero.eventually_lt_const (show (0:ℝ) < 1/6 by norm_num)
  filter_upwards [ha] with n hn
  rw [Real.norm_eq_abs, ← log_div (hx (n+1)).ne' (hx n).ne']
  exact log_increment_bound _ _ (hp n) hn.le

/-- Positive amplitude from the original multiplicative recursion, without
    presupposing a power-rate upper bound on v. The symbol B is the bubble
    along the selected sequence of scales. -/
theorem positive_amplitude (u v B d err : ℕ → ℝ) (C : ℝ)
    (hu : ∀ i, 0 ≤ u i) (hC : ∀ i, u i ≤ C) (hd : ∀ i, 0 ≤ d i)
    (hsmall : ∀ i, 3 * d i * u i ≤ 1)
    (hv : ∀ i, 0 < v i) (hB : ∀ i, 0 < B i)
    (hscale : ∀ i, B (i+1)/B i - 1 = d i)
    (hd2 : Summable (fun i => d i ^ 2))
    (hquartic : Summable (defect u d))
    (hthermal : Summable (fun i => v (i+1) / v i - 1 + d i * u i))
    (htop : ¬ Summable d)
    (c : ℝ) (hc : 0 < c) (he : Tendsto err atTop (𝓝 0))
    (hpiv : ∀ᶠ n in atTop, c * v n ^ 4 ≤ u n + err n) :
    Tendsto u atTop (𝓝 (1/3)) ∧
    ∃ Q : ℝ, 0 < Q ∧ Tendsto (fun i => v i * B i ^ ((1:ℝ)/3)) atTop (𝓝 Q) := by
  have hpb : Summable (fun i => log (B (i+1)) - log (B i) - d i) := by
    refine summable_log_error B d hB (fun i => by linarith [hd i]) hd2 ?_
    apply (summable_zero : Summable (fun _ : ℕ => (0:ℝ))).congr
    intro i
    simp only [ratioError, hscale, sub_self]
  have hs : Summable (fun i => (-(d i * u i)) ^ 2) := by
    apply Summable.of_norm_bounded _ (hd2.mul_left (C^2))
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), neg_sq, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hu i) (hC i) 2) (sq_nonneg _)
  have hpv : Summable (fun i => log (v (i+1)) - log (v i) + d i * u i) := by
    have het : Summable (ratioError v (fun i => -(d i * u i))) := by
      apply hthermal.congr
      intro i
      simp only [ratioError, sub_neg_eq_add]
    have hlow : ∀ i, -(1/3) ≤ -(d i * u i) := by
      intro i
      linarith [hsmall i]
    simpa only [sub_neg_eq_add] using summable_log_error v _ hv hlow hs het
  have hdiv := persistent_drift u d v err hd htop hv hpv c hc he hpiv
  obtain ⟨hl, L, hL⟩ := log_amplitude u d (fun i => log (v i)) (fun i => log (B i))
    hu hd hsmall hquartic hpv hpb hdiv
  refine ⟨hl, exp L, exp_pos L, ?_⟩
  have hlim := (continuous_exp.tendsto L).comp hL
  apply hlim.congr'
  apply Eventually.of_forall
  intro i
  simp only [Function.comp_apply, exp_add, exp_log (hv i), Real.rpow_def_of_pos (hB i)]
  congr 2
  ring

#print axioms positive_amplitude

end
end IsingFlow
