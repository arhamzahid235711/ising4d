import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

open Finset Real

/-!
Repeated insertion of localised markers. P starts at index 0 here.
The analytic hypothesis is a one-visit formula uniform over later endpoints.
The conclusion does not presume independent markers, nor control of the
conditional law of one marker after conditioning on earlier ones.
-/

namespace IsingResidual

noncomputable section

def residual (a : ℝ) (v : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∏ l ∈ range i, (1 - a * v l)

theorem capped {a : ℝ} {v : ℕ → ℝ} (i : ℕ)
    (h : ∀ l < i, 0 ≤ a * v l ∧ a * v l ≤ 1) :
    0 ≤ residual a v i ∧ residual a v i ≤ 1 := by
  have hlo : ∀ l ∈ range i, 0 ≤ 1 - a * v l :=
    fun l hl => sub_nonneg.mpr (h l (mem_range.mp hl)).2
  exact ⟨prod_nonneg hlo, prod_le_one hlo (fun l hl =>
    sub_le_self _ (h l (mem_range.mp hl)).1)⟩

theorem telescope (a : ℝ) (v : ℕ → ℝ) (k : ℕ) :
    1 = residual a v k + a * ∑ i ∈ range k, residual a v i * v i := by
  induction k with
  | zero => simp [residual]
  | succ k ih =>
    rw [sum_range_succ]
    have hp : residual a v (k+1) = residual a v k * (1-a*v k) :=
      Finset.prod_range_succ _ _
    rw [hp]
    calc
      _ = _ := ih
      _ = _ := by ring

variable {Y Z : Type*} [Fintype Z] {k : ℕ} {a ε : ℝ}

/-- S i is the set of admissible endpoints after the first i insertions.
    The row mu i is a probability on the sites of band i. In that row
    next i z designates a terminal used at the preceding stage. -/
structure Estimates (Y Z : Type*) [Fintype Z] (k : ℕ) (a ε : ℝ) where
  S : ℕ → Set Y
  P : ℕ → Y → ℝ
  L : ℕ → Y → ℝ
  mu : ℕ → Z → ℝ
  next : ℕ → Z → Y
  a0 : 0 ≤ a
  a1 : a ≤ 1
  err : 0 ≤ ε
  prob : ∀ i < k, ∑ z, mu i z = 1
  nonneg : ∀ i < k, ∀ z, 0 ≤ mu i z
  start : ∀ y ∈ S 0, P 0 y = 1
  nested : ∀ i < k, S (i+1) ⊆ S i
  landing : ∀ i < k, ∀ z, next i z ∈ S i
  recur : ∀ i < k, ∀ y ∈ S (i+1), P (i+1) y = P i y - a * L i y
  insert : ∀ i < k, ∀ y ∈ S (i+1),
           |L i y - ∑ z, mu i z * P i (next i z)| ≤ ε

namespace Estimates

variable (E : Estimates Y Z k a ε)

theorem endpoint_variation (i : ℕ) (hi : i ≤ k) {y y' : Y}
    (hy : y ∈ E.S i) (hy' : y' ∈ E.S i) :
    |E.P i y - E.P i y'| ≤ 2 * i * a * ε := by
  induction i with
  | zero => simp [E.start y hy, E.start y' hy']
  | succ i ih =>
    have h : i < k := hi
    have hl : |E.L i y - E.L i y'| ≤ ε + ε := by
      apply (abs_sub_le _ (∑ z, E.mu i z * E.P i (E.next i z)) _).trans
      apply add_le_add (E.insert i h y hy)
      rw [abs_sub_comm]
      exact E.insert i h y' hy'
    rw [E.recur i h y hy, E.recur i h y' hy',
        show E.P i y - a * E.L i y - (E.P i y' - a * E.L i y') =
          E.P i y - E.P i y' - a * (E.L i y - E.L i y') by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_nonneg E.a0]
    have ho := ih h.le (E.nested i h hy) (E.nested i h hy')
    apply (add_le_add ho (mul_le_mul_of_nonneg_left hl E.a0)).trans
    push_cast
    exact le_of_eq (by ring)

theorem averaged_gap (i : ℕ) (h : i < k) {y : Y} (hy : y ∈ E.S i) :
    |(∑ z, E.mu i z * E.P i (E.next i z)) - E.P i y| ≤ 2 * i * a * ε := by
  calc
    _ = |∑ z, E.mu i z * (E.P i (E.next i z) - E.P i y)| := by
          simp_rw [mul_sub]
          rw [sum_sub_distrib, ← sum_mul, E.prob i h, one_mul]
    _ ≤ ∑ z, |E.mu i z * (E.P i (E.next i z) - E.P i y)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ z, E.mu i z * (2 * i * a * ε) := by
      apply sum_le_sum
      intro z _
      rw [abs_mul, abs_of_nonneg (E.nonneg i h z)]
      exact mul_le_mul_of_nonneg_left
        (E.endpoint_variation i h.le (E.landing i h z) hy) (E.nonneg i h z)
    _ = _ := by rw [← sum_mul, E.prob i h, one_mul]

theorem geometric_approximation (i : ℕ) (hi : i ≤ k) {y : Y} (hy : y ∈ E.S i) :
    |E.P i y - (1-a)^i| ≤ (i:ℝ)^2 * a * ε := by
  induction i with
  | zero => simp [E.start y hy]
  | succ i ih =>
    have h : i < k := hi
    have yo := E.nested i h hy
    have ho := ih h.le yo
    have hl : |E.L i y - E.P i y| ≤ ε + 2 * i * a * ε :=
      (abs_sub_le _ _ _).trans (add_le_add (E.insert i h y hy) (E.averaged_gap i h yo))
    have ident : E.P (i+1) y - (1-a)^(i+1) =
        (1-a) * (E.P i y - (1-a)^i) - a * (E.L i y - E.P i y) := by
      rw [E.recur i h y hy, pow_succ]
      ring
    rw [ident]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg E.a0, abs_of_nonneg (sub_nonneg.mpr E.a1)]
    have hp := mul_le_mul_of_nonneg_left hl E.a0
    have hq := mul_le_of_le_one_left (abs_nonneg (E.P i y - (1-a)^i))
      (sub_le_self 1 E.a0)
    apply (add_le_add (hq.trans ho) hp).trans
    push_cast
    have hn := mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) i)
      E.a0) E.err) (sub_nonneg.mpr E.a1)
    linarith

theorem remainder_bound {y : Y} (hy : y ∈ E.S k) :
    E.P k y ≤ Real.exp (-(k:ℝ)*a) + (k:ℝ)^2 * a * ε := by
  have hu := (abs_le.mp (E.geometric_approximation k le_rfl hy)).2
  have h : (1-a)^k ≤ Real.exp (-(k:ℝ)*a) := by
    rw [neg_mul, ← mul_neg, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr E.a1) (by linarith [Real.add_one_le_exp (-a)]) _
  linarith

end Estimates
end

#print axioms telescope
#print axioms capped
#print axioms Estimates.geometric_approximation
#print axioms Estimates.remainder_bound

end IsingResidual
