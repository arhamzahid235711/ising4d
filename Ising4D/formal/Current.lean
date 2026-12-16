import Ising4D.formal.Switch
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.MetricSpace.CauSeqFilter
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Finite-volume random currents

Each unoriented bond has one label. Distinct labels may have the same ends.
Deleting an edge amounts to setting its coupling to zero. A graph with a
deleted vertex is represented by keeping it isolated **and discarding terms
with that terminal**, before forming a source string, even for a repeated
terminal.

The unrestricted sum is over all nonnegative integer counts, with factorial
weights. We prove summability for arbitrary real couplings, to allow the
spin expansion too. Positivity and probabilistic assertions require
nonnegative couplings.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset

abbrev Counts (E : Type*) := E → ℕ

structure Bonds (E V : Type*) where
  left : E → V
  right : E → V
  ne : ∀ e, left e ≠ right e

variable {E V : Type*} [Fintype E] [DecidableEq V]

def site (v : V) : Bits V := fun u => if u = v then 1 else 0

def pair (u v : V) : Bits V := site u + site v

@[simp] theorem pair_self (v : V) : pair v v = 0 := by
  simpa [pair] using CurrentSwitch.add_cancel 0 (site v)

theorem pair_comm (a b : V) : pair a b = pair b a := add_comm _ _

@[simp] theorem pair_chain (a b c : V) : pair a b + pair b c = pair a c := by
  unfold pair
  rw [← add_assoc, CurrentSwitch.add_cancel]

def Bonds.inc (G : Bonds E V) (v : V) : Finset E :=
  univ.filter fun e => v = G.left e ∨ v = G.right e

@[simp] theorem Bonds.mem_inc (G : Bonds E V) (v : V) (e : E) :
    e ∈ G.inc v ↔ v = G.left e ∨ v = G.right e := by
  simp [Bonds.inc]

def Bonds.boundary (G : Bonds E V) (n : Counts E) : Bits V :=
  fun v => ∑ e ∈ G.inc v, (n e : Fin 2)

@[simp] theorem Bonds.boundary_zero (G : Bonds E V) : G.boundary 0 = 0 := by
  funext v
  simp [Bonds.boundary]

theorem Bonds.boundary_add (G : Bonds E V) (n m : Counts E) :
    G.boundary (n + m) = G.boundary n + G.boundary m := by
  funext v
  simp [Bonds.boundary, sum_add_distrib]

def weight (J : E → ℝ) (n : Counts E) : ℝ :=
  ∏ e, J e ^ n e / ((n e).factorial : ℝ)

@[simp] theorem weight_zero (J : E → ℝ) : weight J 0 = 1 := by
  simp [weight]

theorem weight_nonneg (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (n : Counts E) :
    0 ≤ weight J n :=
  prod_nonneg fun e _ => div_nonneg (pow_nonneg (hJ e) _) (Nat.cast_nonneg _)

theorem weight_equiv {E' : Type*} [Fintype E'] (e : E ≃ E') (J : E' → ℝ)
    (n : Counts E) :
    weight J ((e.arrowCongr (Equiv.refl ℕ)) n) = weight (J ∘ e) n := by
  unfold weight
  apply Fintype.prod_equiv e.symm
  intro y
  simp

theorem weight_option (J : Option E → ℝ) (n : Counts (Option E)) :
    weight J n = J none ^ n none / ((n none).factorial : ℝ) *
      weight (J ∘ some) (n ∘ some) :=
  Fintype.prod_option (fun i => J i ^ n i / ((n i).factorial : ℝ))

-- Use the defining partial sums of Real.exp and the absolute convergence
-- theorem, without importing the general theory of analytic functions.
theorem hasSum_single_edge (x : ℝ) :
    HasSum (fun k : ℕ => x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
  have hs := Real.summable_pow_div_factorial x
  rw [hs.hasSum_iff]
  apply Complex.ofReal_injective
  have h := (Complex.continuous_ofReal.tendsto _).comp hs.hasSum.tendsto_sum_nat
  simp only [Function.comp_def, Complex.ofReal_sum, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_natCast] at h
  rw [Complex.ofReal_exp]
  have : CauSeq.IsComplete ℂ norm := Complex.instIsComplete
  exact tendsto_nhds_unique h (Complex.exp' x).tendsto_limit

theorem summable_real_norm {ι : Type*} {f : ι → ℝ} (hf : Summable f) :
    Summable (fun i => ‖f i‖) := by
  simpa only [Real.norm_eq_abs] using hf.abs

theorem hasSum_real_mul {ι κ : Type*} {f : ι → ℝ} {g : κ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun p : ι × κ => f p.1 * g p.2) (a * b) :=
  hf.mul hg (summable_mul_of_summable_norm
    (summable_real_norm hf.summable) (summable_real_norm hg.summable))

/-- Absolute convergence and value of the unrestricted factorial expansion.
Induction splits off one bond. -/
theorem hasSum_weight (J : E → ℝ) :
    HasSum (weight J) (∏ e, Real.exp (J e)) := by
  revert J
  refine Fintype.induction_empty_option
    (P := fun X => ∀ J : X → ℝ, HasSum (weight J) (∏ e, Real.exp (J e)))
    (fun X Y _ e ih => ?_) ?_ (fun X _ ih => ?_) E
  · letI := Fintype.ofEquiv Y e.symm
    intro J
    rw [← e.prod_comp (fun y => Real.exp (J y))]
    apply (e.arrowCongr (Equiv.refl ℕ)).hasSum_iff.mp
    exact (ih (J ∘ e)).congr_fun (weight_equiv e J)
  · intro J
    simpa [weight] using hasSum_unique (weight J)
  · intro J
    have h := hasSum_single_edge (J none)
    have h' := ih (J ∘ some)
    have hp := hasSum_real_mul h h'
    rw [Fintype.prod_option]
    exact ((Equiv.piOptionEquivProd (β := fun _ : Option X => ℕ)).hasSum_iff.mpr hp).congr_fun
      (weight_option J)

def mass (G : Bonds E V) (J : E → ℝ) (A : Bits V) (n : Counts E) : ℝ := by
  classical
  exact if G.boundary n = A then weight J n else 0

def Z (G : Bonds E V) (J : E → ℝ) (A : Bits V) : ℝ :=
  ∑' n, mass G J A n

/-- The manuscript's unnormalised single-current mass. -/
def W (G : Bonds E V) (J : E → ℝ) (A : Bits V) (n : Counts E) : ℝ :=
  mass G J A n / Z G J 0

/-- This is a probability when the source partition function is positive.
At a zero partition function it is the zero function. -/
def prob (G : Bonds E V) (J : E → ℝ) (A : Bits V) (n : Counts E) : ℝ :=
  mass G J A n / Z G J A

def correlation (G : Bonds E V) (J : E → ℝ) (A : Bits V) : ℝ :=
  Z G J A / Z G J 0

variable (G : Bonds E V) (J : E → ℝ) (A : Bits V)

theorem mass_nonneg (hJ : ∀ e, 0 ≤ J e) (n : Counts E) : 0 ≤ mass G J A n := by
  unfold mass
  split
  · exact weight_nonneg _ hJ _
  · exact le_rfl

theorem summable_mass : Summable (mass G J A) := by
  apply Summable.of_norm_bounded _ (summable_real_norm (hasSum_weight J).summable)
  intro n
  unfold mass
  split
  · exact le_rfl
  · simp

theorem mass_le_Z (hJ : ∀ e, 0 ≤ J e) (n : Counts E) : mass G J A n ≤ Z G J A :=
  (summable_mass G J A).le_tsum n fun m _ => mass_nonneg G J A hJ m

theorem Z_nonneg (hJ : ∀ e, 0 ≤ J e) : 0 ≤ Z G J A :=
  tsum_nonneg (mass_nonneg G J A hJ)

theorem one_le_Z (hJ : ∀ e, 0 ≤ J e) : 1 ≤ Z G J 0 := by
  simpa [mass] using mass_le_Z G J 0 hJ 0

theorem Z_pos (hJ : ∀ e, 0 ≤ J e) : 0 < Z G J 0 :=
  zero_lt_one.trans_le (one_le_Z G J hJ)

theorem summable_W : Summable (W G J A) := (summable_mass G J A).div_const _

theorem W_nonneg (hJ : ∀ e, 0 ≤ J e) (n : Counts E) : 0 ≤ W G J A n :=
  div_nonneg (mass_nonneg G J A hJ _) (Z_pos G J hJ).le

theorem tsum_W : ∑' n, W G J A n = correlation G J A := by
  unfold W correlation Z
  rw [tsum_div_const]

theorem tsum_prob (h : 0 < Z G J A) : ∑' n, prob G J A n = 1 := by
  unfold prob
  rw [tsum_div_const]
  exact div_self h.ne'

theorem W_eq_correlation_mul_prob (hJ : ∀ e, 0 ≤ J e) (n : Counts E) :
    W G J A n = correlation G J A * prob G J A n := by
  by_cases h : Z G J A = 0
  · have hm := (mass_nonneg G J A hJ n).antisymm' ((mass_le_Z G J A hJ n).trans_eq h)
    simp [W, correlation, hm, h]
  · unfold W correlation prob
    rw [div_mul_div_comm, mul_comm (Z G J A), mul_div_mul_right _ _ h]

section Double

variable (K : E → ℝ) (B : Bits V)

/-- A signed test against the two source masses *before* either division. -/
def pairTerm (G : Bonds E V) (J K : E → ℝ) (A B : Bits V)
    (F : Counts E → Counts E → ℝ) (p : Counts E × Counts E) : ℝ :=
  mass G J A p.1 * mass G K B p.2 * F p.1 p.2

def pairRaw (G : Bonds E V) (J K : E → ℝ) (A B : Bits V)
    (F : Counts E → Counts E → ℝ) : ℝ :=
  ∑' p, pairTerm G J K A B F p

/-- Product current measure with each sourceless normaliser for its own graph. -/
def pairW (G : Bonds E V) (J K : E → ℝ) (A B : Bits V)
    (F : Counts E → Counts E → ℝ) : ℝ :=
  pairRaw G J K A B F / (Z G J 0 * Z G K 0)

theorem summable_pairTerm (F : Counts E → Counts E → ℝ)
    {M : ℝ} (hF : ∀ n m, |F n m| ≤ M) :
    Summable (pairTerm G J K A B F) := by
  have h := summable_mul_of_summable_norm
    (summable_real_norm (summable_mass G J A)) (summable_real_norm (summable_mass G K B))
  apply Summable.of_norm_bounded _ ((summable_real_norm h).mul_right M)
  intro p
  rw [pairTerm, norm_mul, Real.norm_eq_abs (F p.1 p.2)]
  exact mul_le_mul_of_nonneg_left (hF _ _) (norm_nonneg _)

theorem pairW_eq_tsum (F : Counts E → Counts E → ℝ) :
    pairW G J K A B F =
      ∑' p : Counts E × Counts E, W G J A p.1 * W G K B p.2 * F p.1 p.2 := by
  unfold pairW pairRaw
  rw [← tsum_div_const]
  refine tsum_congr fun p => ?_
  rw [pairTerm, W, W, div_mul_div_comm, div_mul_eq_mul_div]

theorem pairRaw_one :
    pairRaw G J K A B (fun _ _ => 1) = Z G J A * Z G K B := by
  simp only [pairRaw, pairTerm, mul_one, Z]
  exact (tsum_mul_tsum_of_summable_norm
    (summable_real_norm (summable_mass G J A)) (summable_real_norm (summable_mass G K B))).symm

theorem pairW_one :
    pairW G J K A B (fun _ _ => 1) = correlation G J A * correlation G K B := by
  rw [pairW, pairRaw_one, correlation, correlation, div_mul_div_comm]

end Double
end

end IsingCurrent
