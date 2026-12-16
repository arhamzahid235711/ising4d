import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

open Finset Real


/-!
Bilinear composition of the middle-annulus test. X,Y can be any finite
partitions of the two endpoint spaces. U,V only need to record the supports
of the two currents on the finite middle edge set. The four approximation
hypotheses are the respective *single* marked comparisons, projected to
the tested coordinates. Errors are in mass, not in a conditional density.
-/

namespace AnnulusTransfer

noncomputable section

variable {X Y U V Z : Type*}
variable [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype Z]

def join (μ : Z → ℝ) (ψ : Z → U → V → ℝ) (F : X → Y → ℝ)
    (L : Z → X → U → ℝ) (R : Z → Y → V → ℝ) : ℝ :=
  ∑ z, μ z * (∑ x, ∑ u, ∑ y, ∑ v, L z x u * R z y v * ψ z u v * F x y)

variable (μ : Z → ℝ) (ψ : Z → U → V → ℝ) (F : X → Y → ℝ)
    (L L₀ : Z → X → U → ℝ) (R R₀ : Z → Y → V → ℝ)

theorem double_subtract :
    join μ ψ F (L - L₀) (R - R₀)
    = join μ ψ F L R - join μ ψ F L₀ R - join μ ψ F L R₀ + join μ ψ F L₀ R₀ := by
  simp only [join, Pi.sub_apply, ← sum_sub_distrib, ← sum_add_distrib,
    ← mul_sub, ← mul_add]
  apply sum_congr rfl
  intro z _
  congr 1
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro v _
  ring

theorem point_bound {l r p f K : ℝ} (hp : |p| ≤ K) (hf : |f| ≤ 1) :
    |l * r * p * f| ≤ K * (|l| * |r|) := by
  rw [abs_mul]
  apply (mul_le_of_le_one_right (abs_nonneg _) hf).trans
  rw [abs_mul, abs_mul, mul_comm K]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

omit [Fintype Z] in
theorem bound_sum (z : Z) (K : ℝ)
    (hψ : ∀ z u v, |ψ z u v| ≤ K) (hF : ∀ x y, |F x y| ≤ 1) :
    |∑ x, ∑ u, ∑ y, ∑ v, L z x u * R z y v * ψ z u v * F x y|
    ≤ K * ((∑ x, ∑ u, |L z x u|) * (∑ y, ∑ v, |R z y v|)) := by
  simp_rw [sum_mul, mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro x _
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro u _
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro y _
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro v _
  exact point_bound (hψ z u v) (hF x y)

theorem signed_bound {K a b : ℝ}
    (hn : ∀ z, 0 ≤ μ z) (ht : ∑ z, μ z = 1)
    (hk : 0 ≤ K) (ha : 0 ≤ a)
    (hψ : ∀ z u v, |ψ z u v| ≤ K) (hF : ∀ x y, |F x y| ≤ 1)
    (hL : ∀ z, (∑ x, ∑ u, |L z x u|) ≤ a)
    (hR : ∀ z, (∑ y, ∑ v, |R z y v|) ≤ b) :
    |join μ ψ F L R| ≤ K * (a*b) := by
  unfold join
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ z, μ z * (K * (a*b)) := by
      apply sum_le_sum
      intro z _
      rw [abs_mul, abs_of_nonneg (hn z)]
      apply mul_le_mul_of_nonneg_left _ (hn z)
      refine (bound_sum ψ F L R z K hψ hF).trans ?_
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hL z) (hR z) (sum_nonneg fun _ _ =>
          sum_nonneg fun _ _ => abs_nonneg _) ha) hk
    _ = _ := by rw [← sum_mul, ht, one_mul]

/-- m is the integral of the joint test, p its integral under the reference
    product. The two distributions at the exposed middle edges need not agree.
    Errors are in unnormalised mass. -/
theorem quadratic_error {m p K a b ε : ℝ}
    (hn : ∀ z, 0 ≤ μ z) (ht : ∑ z, μ z = 1)
    (hk : 0 ≤ K) (ha : 0 ≤ a)
    (hψ : ∀ z u v, |ψ z u v| ≤ K) (hF : ∀ x y, |F x y| ≤ 1)
    (hL : ∀ z, (∑ x, ∑ u, |L z x u - L₀ z x u|) ≤ a)
    (hR : ∀ z, (∑ y, ∑ v, |R z y v - R₀ z y v|) ≤ b)
    (h11 : |m - join μ ψ F L R| ≤ ε)
    (h10 : |p - join μ ψ F L R₀| ≤ ε)
    (h01 : |p - join μ ψ F L₀ R| ≤ ε)
    (h00 : |p - join μ ψ F L₀ R₀| ≤ ε) :
    |m - p| ≤ K * (a*b) + 4*ε := by
  have hs := signed_bound μ ψ F (L-L₀) (R-R₀) hn ht hk ha hψ hF hL hR
  rw [double_subtract] at hs
  rw [abs_le] at h11 h10 h01 h00 hs ⊢
  constructor <;> linarith

/-- The dyadic amplification step with the polynomial loss in the middle
    reciprocal. J is replaced by a general base q≥2 and the target is
    q^(-12) times a repeated square. -/
theorem dyadic_decay (E : ℕ → ℝ) (q r : ℝ) (hq : 2 ≤ q)
    (hE : ∀ i, 0 ≤ E i)
    (h0 : E 0 ≤ (r / q^12))
    (hstep : ∀ i, E (i+1) ≤ q^10 * (E i)^2 + r^(2^(i+1):ℕ) / q^14) (k : ℕ) :
    E k ≤ r^(2^k:ℕ) / q^12 := by
  have hq0 : 0 < q := by linarith
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    apply (hstep k).trans
    apply (add_le_add_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hE k) ih 2) (show 0 ≤ q^10 by positivity)) _).trans
    rw [show 2^(k+1) = 2^k * 2 by rw [pow_succ], pow_mul]
    have hq2 : 2 ≤ q^2 := by nlinarith
    have hpow : 0 ≤ (r^(2^k:ℕ))^2 := by positivity
    have hc (x : ℝ) : q^10 * (x / q^12)^2 = x^2 / q^14 := by
      rw [div_pow, ← mul_div_assoc]
      apply (div_eq_div_iff (by positivity) (by positivity)).mpr
      ring
    rw [hc, ←add_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq2 hpow)
              (show 0 ≤ q^12 by positivity)]

#print axioms quadratic_error
#print axioms dyadic_decay
end
end AnnulusTransfer
