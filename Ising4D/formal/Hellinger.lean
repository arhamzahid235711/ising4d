import Ising4D.formal.Domination
import Ising4D.formal.Monotonicity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Hellinger comparison for finite currents

The two masses use their own sourceless partition functions. The
geometric mean identity holds for arbitrary ferromagnetic profiles,
even with different zero sets. The bound on signed tests keeps the
total masses explicit, so a common external normaliser may be used.
-/

namespace IsingCurrent.Hellinger
noncomputable section
open CurrentSwitch Finset Filter Real

variable {ι E V : Type*}

/-- No factor 1/2 in the squared distance. -/
def square (p q : ι → ℝ) (n : ι) := (√(p n) - √(q n)) ^ 2

theorem square_sum {p q : ι → ℝ} {P Q A : ℝ} (hp : ∀ n, 0 ≤ p n) (hq : ∀ n, 0 ≤ q n)
    (hP : HasSum p P) (hQ : HasSum q Q)
    (hA : HasSum (fun n => √(p n) * √(q n)) A) :
    HasSum (square p q) (P + Q - 2*A) := by
  refine ((hP.add hQ).sub (hA.mul_left 2)).congr_fun fun n => ?_
  rw [square, sub_sq, sq_sqrt (hp n), sq_sqrt (hq n)]
  ring

theorem test_sq_le {p q : ι → ℝ} {P Q H : ℝ} (hp : ∀ n, 0 ≤ p n) (hq : ∀ n, 0 ≤ q n)
    (hP : HasSum p P) (hQ : HasSum q Q) (hH : HasSum (square p q) H)
    (F : ι → ℝ) (hf : ∀ n, |F n| ≤ 1) :
    ((∑' n, p n * F n) - ∑' n, q n * F n)^2 ≤ 2 * (P + Q) * H := by
  have ht {r : ι → ℝ} (hr : Summable r) : Summable (fun n => r n * F n) := by
    apply Summable.of_norm_bounded _ (summable_real_norm hr)
    intro n
    rw [norm_mul, Real.norm_eq_abs (F n)]
    exact mul_le_of_le_one_right (norm_nonneg _) (hf n)
  let f := fun n => (√(p n) + √(q n)) * F n
  let g := fun n => √(p n) - √(q n)
  have hsum : HasSum (fun n => f n * g n) ((∑' n, p n * F n) - ∑' n, q n * F n) := by
    refine ((ht hP.summable).hasSum.sub (ht hQ.summable).hasSum).congr_fun fun n => ?_
    dsimp only [f,g]
    rw [mul_right_comm, ← sq_sub_sq, sq_sqrt (hp n), sq_sqrt (hq n), sub_mul]
  refine le_of_tendsto (hsum.pow 2) (Eventually.of_forall fun S => ?_)
  apply (sum_mul_sq_le_sq_mul_sq S f g).trans
  have h₁ : ∑ n ∈ S, f n ^ 2 ≤ 2 * (P + Q) := by
    have h := (hP.add hQ).mul_left 2
    rw [← h.tsum_eq]
    refine le_trans (sum_le_sum fun n _ => ?_) (h.summable.sum_le_tsum S
      (fun n _ => mul_nonneg zero_le_two (add_nonneg (hp n) (hq n))))
    rw [show f n = _ from rfl, mul_pow]
    apply (mul_le_of_le_one_right (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr (hf n))).trans
    nlinarith only [sq_sqrt (hp n), sq_sqrt (hq n), sq_nonneg (√(p n) - √(q n))]
  have h₂ : ∑ n ∈ S, g n ^ 2 ≤ H := by
    rw [← hH.tsum_eq]
    exact hH.summable.sum_le_tsum S (fun n _ => sq_nonneg _)
  exact mul_le_mul h₁ h₂ (sum_nonneg fun _ _ => sq_nonneg _)
    ((sum_nonneg fun _ _ => sq_nonneg _).trans h₁)

def midpoint (J K : E → ℝ) (e : E) : ℝ := √(J e * K e)

theorem midpoint_nonneg (J K : E → ℝ) (e : E) : 0 ≤ midpoint J K e := sqrt_nonneg _

theorem midpoint_bounds (J K : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (hJK : J ≤ K) :
    J ≤ midpoint J K ∧ midpoint J K ≤ K := by
  have hK (e : E) := (hJ e).trans (hJK e)
  constructor
  · intro e
    exact le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul_of_nonneg_left (hJK e) (hJ e))
  · intro e
    exact sqrt_le_iff.mpr ⟨hK e, by rw [sq]; exact mul_le_mul_of_nonneg_right (hJK e) (hK e)⟩

variable [Fintype E]

theorem weight_midpoint (J K : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e)
    (n : Counts E) : √(weight J n * weight K n) = weight (midpoint J K) n := by
  have he : weight J n * weight K n = weight (midpoint J K) n ^ 2 := by
    rw [weight, weight, ← prod_mul_distrib, weight, ← prod_pow]
    apply prod_congr rfl
    intro e _
    rw [div_mul_div_comm, ← mul_pow, div_pow, ← pow_mul, Nat.mul_comm, pow_mul,
      midpoint, sq_sqrt (mul_nonneg (hJ e) (hK e)), sq]
  rw [he, sqrt_sq (weight_nonneg _ (midpoint_nonneg _ _) _)]

variable [DecidableEq V] (G : Bonds E V) (J K : E → ℝ)

def ratio : ℝ := Z G (midpoint J K) 0 / √(Z G J 0 * Z G K 0)

theorem hasSum_W (A : Bits V) : HasSum (W G J A) (correlation G J A) :=
  (tsum_W G J A) ▸ (summable_W G J A).hasSum

theorem affinity (A : Bits V) (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e) :
    HasSum (fun n => √(W G J A n) * √(W G K A n))
      (correlation G (midpoint J K) A * ratio G J K) := by
  refine ((hasSum_W G (midpoint J K) A).mul_right _).congr_fun fun n => ?_
  rw [← sqrt_mul (W_nonneg G J A hJ n), W, W, div_mul_div_comm,
    sqrt_div (mul_nonneg (mass_nonneg G J A hJ n) (mass_nonneg G K A hK n)), W, ratio,
    div_mul_div_cancel₀ (Z_pos G _ (midpoint_nonneg J K)).ne']
  by_cases hn : G.boundary n = A
  · simp only [mass, if_pos hn, weight_midpoint J K hJ hK n]
  · simp [mass, hn]

theorem distance (A : Bits V) (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e) :
    HasSum (square (W G J A) (W G K A))
      (correlation G J A + correlation G K A -
        2 * (correlation G (midpoint J K) A * ratio G J K)) :=
  square_sum (W_nonneg G J A hJ) (W_nonneg G K A hK) (hasSum_W G J A) (hasSum_W G K A)
    (affinity G J K A hJ hK)

theorem ratio_le_one (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e) : ratio G J K ≤ 1 := by
  have h := distance G J K 0 hJ hK
  have h₀ := tsum_nonneg (fun n => show 0 ≤ square (W G J 0) (W G K 0) n from sq_nonneg _)
  rw [h.tsum_eq, correlation_zero G J hJ, correlation_zero G K hK,
    correlation_zero G _ (midpoint_nonneg J K)] at h₀
  linarith

theorem ratio_pos (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e) : 0 < ratio G J K :=
  div_pos (Z_pos G _ (midpoint_nonneg J K))
    (sqrt_pos_of_pos (mul_pos (Z_pos G J hJ) (Z_pos G K hK)))

end
end IsingCurrent.Hellinger
