import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
open scoped ENNReal NNReal
open ENNReal

/-!
A translation-summed second moment estimate. No finite group or finite-support
approximation is imposed. All changes of sums are made in the extended
nonnegative reals. The samples in the application are finite vertex sets,
their weights are the probabilities of the single source component,
and the functions on the group are their indicators.
-/

namespace IsingOverlap

noncomputable section

variable {Ω V : Type*}

def hit (z : ℝ≥0∞) : ℝ≥0∞ := if z = 0 then 0 else 1

theorem amgm (x y : ℝ≥0∞) :
    2 * x * y ≤ x^2 * hit y + hit x * y^2 := by
  by_cases hx : x = 0
  · simp [hx, hit]
  by_cases hy : y = 0
  · simp [hy, hit]
  simp only [hit, if_neg hx, if_neg hy, one_mul, mul_one]
  clear hx hy
  induction x using ENNReal.recTopCoe with
  | top => simp
  | coe x =>
    induction y using ENNReal.recTopCoe with
    | top => simp
    | coe y => exact_mod_cast two_mul_le_add_sq x y

theorem tsum_product {ι κ : Type*} (u : ι → ℝ≥0∞) (v : κ → ℝ≥0∞) :
    (∑' i, u i) * (∑' j, v j) = ∑' i, ∑' j, u i * v j := by
  simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

theorem second_moment (w z : Ω → ℝ≥0∞) :
    (∑' i, w i * z i)^2 ≤ (∑' i, w i * z i ^ 2) * (∑' i, w i * hit (z i)) := by
  let p := fun i => w i * z i
  let q := fun i => w i * z i ^ 2
  let r := fun i => w i * hit (z i)
  change (∑' i, p i)^2 ≤ (∑' i, q i) * (∑' i, r i)
  apply (ENNReal.mul_le_mul_left (by norm_num : (2:ℝ≥0∞) ≠ 0) (by simp)).mp
  calc
    _ = ∑' i, ∑' j, 2 * (p i * p j) := by
      rw [sq, tsum_product]
      simp_rw [ENNReal.tsum_mul_left]
    _ ≤ ∑' i, ∑' j, (q i * r j + r i * q j) := by
      refine ENNReal.tsum_le_tsum (fun i => ENNReal.tsum_le_tsum (fun j => ?_))
      calc
        _ = w i * w j * (2 * z i * z j) := by unfold p; ring
        _ ≤ w i * w j * (z i ^ 2 * hit (z j) + hit (z i) * z j ^ 2) :=
          mul_le_mul' le_rfl (amgm _ _)
        _ = _ := by unfold q r; ring
    _ = _ := by
      simp_rw [ENNReal.tsum_add, ← tsum_product]
      ring

variable [AddCommGroup V]

def overlap (u v : V → ℝ≥0∞) (b : V) := ∑' x, u x * v (x-b)

def corr (u : V → ℝ≥0∞) (d : V) := ∑' x, u x * u (x+d)

theorem sum_overlap (u v : V → ℝ≥0∞) :
    ∑' b, overlap u v b = (∑' x, u x) * ∑' y, v y := by
  unfold overlap
  rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_right]
  refine tsum_congr (fun x => ?_)
  rw [ENNReal.tsum_mul_left]
  exact congrArg (u x * ·) ((Equiv.subLeft x).tsum_eq v)

theorem square_expansion (u v : V → ℝ≥0∞) (b : V) :
    overlap u v b ^ 2 = ∑' d, overlap (fun x => u x * u (x+d))
                                       (fun y => v y * v (y+d)) b := by
  unfold overlap
  rw [sq, tsum_product, ENNReal.tsum_comm (f := fun d x =>
    u x * u (x+d) * (v (x-b) * v (x-b+d)))]
  refine tsum_congr (fun x => ?_)
  rw [← (Equiv.addLeft x).tsum_eq (fun y => u x * v (x-b) * (u y * v (y-b)))]
  refine tsum_congr (fun d => ?_)
  rw [show (Equiv.addLeft x) d = x + d from rfl, add_sub_right_comm]
  ring

theorem sum_overlap_sq (u v : V → ℝ≥0∞) :
    ∑' b, overlap u v b ^ 2 = ∑' d, corr u d * corr v d := by
  simp_rw [square_expansion]
  rw [ENNReal.tsum_comm]
  exact tsum_congr (fun _ => sum_overlap _ _)

def pairW (p : Ω → ℝ≥0∞) (z : Ω × Ω × V) := p z.1 * p z.2.1

def mark (S : Ω → V → ℝ≥0∞) (z : Ω × Ω × V) :=
   overlap (S z.1) (S z.2.1) z.2.2

omit [AddCommGroup V] in
theorem pair_sum (p : Ω → ℝ≥0∞) (f : Ω × Ω × V → ℝ≥0∞) :
    (∑' z, pairW p z * f z) = ∑' i, ∑' j, p i * p j * ∑' b, f (i,j,b) := by
  unfold pairW
  rw [ENNReal.tsum_prod']
  exact tsum_congr fun i => by
    rw [ENNReal.tsum_prod']
    exact tsum_congr fun j => ENNReal.tsum_mul_left (a := p i * p j) (f := fun b => f (i,j,b))

theorem pair_product (p u : Ω → ℝ≥0∞) :
    (∑' i, ∑' j, p i * p j * (u i * u j)) = (∑' i, p i * u i) ^ 2 := by
  rw [sq, tsum_product]
  exact tsum_congr fun _ => tsum_congr fun _ => by ring

theorem mean_overlap (p : Ω → ℝ≥0∞) (S : Ω → V → ℝ≥0∞) :
    (∑' z, pairW p z * mark S z) = (∑' i, p i * ∑' x, S i x) ^ 2 := by
  rw [pair_sum]
  simp_rw [mark, sum_overlap]
  exact pair_product _ _

theorem square_overlap (p : Ω → ℝ≥0∞) (S : Ω → V → ℝ≥0∞) :
    (∑' z, pairW p z * mark S z ^ 2) =
      ∑' d, (∑' i, p i * corr (S i) d)^2 := by
  rw [pair_sum]
  simp_rw [mark, sum_overlap_sq, ← ENNReal.tsum_mul_left]
  have hr (f : Ω → Ω → V → ℝ≥0∞) :
      (∑' i, ∑' j, ∑' d, f i j d) = ∑' d, ∑' i, ∑' j, f i j d := by
    rw [ENNReal.tsum_comm (f := fun d i => ∑' j, f i j d)]
    exact tsum_congr fun i => ENNReal.tsum_comm (f := f i)
  rw [hr]
  exact tsum_congr fun d => pair_product p (fun i => corr (S i) d)

theorem corr_bound (p : Ω → ℝ≥0∞) (S : Ω → V → ℝ≥0∞) (G : V → ℝ≥0∞)
    (h : ∀ x d, ∑' i, p i * (S i x * S i (x+d)) ≤ G x * G d + G (x+d) * G d)
    (d : V) :
    ∑' i, p i * corr (S i) d ≤ 2 * (∑' x, G x) * G d := by
  unfold corr
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  apply (ENNReal.tsum_le_tsum fun x => h x d).trans
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]
  rw [show (∑' x, G (x+d)) = ∑' x, G x from (Equiv.addRight d).tsum_eq G, ENNReal.tsum_mul_left]
  exact le_of_eq (by ring)

theorem sum_square_bound (p : Ω → ℝ≥0∞) (S : Ω → V → ℝ≥0∞) (G : V → ℝ≥0∞)
    (h : ∀ x d, ∑' i, p i * (S i x * S i (x+d)) ≤ G x * G d + G (x+d) * G d) :
    (∑' z, pairW p z * mark S z ^ 2) ≤ 4 * (∑' x, G x)^2 * ∑' d, G d ^ 2 := by
  rw [square_overlap, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro d
  apply (pow_le_pow_left' (corr_bound p S G h d) 2).trans
  exact le_of_eq (by ring)

/-- Bound from one expected size and the two-visit inequality. In the Ising
    application chi = susceptibility, g = integrated interaction / chi^4 and
    a = 1 / chi + 4 sinh(2 beta) q. The three input inequalities are the
    expected size lower bound, the total weight of a hit and the two-visit
    bound. No a priori lower bound for g is required. -/
theorem pivotal_bound (p : Ω → ℝ≥0∞) (S : Ω → V → ℝ≥0∞) (G : V → ℝ≥0∞)
    (χ a g : ℝ≥0∞)
    (hχ : ∑' x, G x = χ) (hpos : χ ≠ 0) (hfin : χ ≠ ⊤)
    (hsize : χ * a ≤ ∑' i, p i * ∑' x, S i x)
    (hhit : ∑' z, pairW p z * hit (mark S z) ≤ χ^2 * g)
    (hvisit : ∀ x d, ∑' i, p i * (S i x * S i (x+d)) ≤ G x * G d + G (x+d) * G d) :
    a ^ 4 ≤ 4 * (∑' d, G d ^ 2) * g := by
  have hsq := sum_square_bound p S G hvisit
  rw [hχ] at hsq
  apply (ENNReal.mul_le_mul_left (pow_ne_zero 4 hpos) (ENNReal.pow_ne_top hfin)).mp
  calc
    _ = (χ * a)^4 := by rw [mul_pow]
    _ ≤ (∑' i, p i * ∑' x, S i x)^4 := pow_le_pow_left' hsize 4
    _ = (∑' z, pairW p z * mark S z)^2 := by rw [mean_overlap]; ring
    _ ≤ _ := (second_moment (pairW p) (mark S)).trans (mul_le_mul' hsq hhit)
    _ = _ := by ring

end

#print axioms second_moment
#print axioms mean_overlap
#print axioms square_overlap
#print axioms pivotal_bound

end IsingOverlap

