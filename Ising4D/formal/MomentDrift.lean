import Ising4D.formal.MomentResponse
import Ising4D.formal.Direction
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

/-!
# The axial second moment and its exact spatial drift

D is M₂ / χ². Its logarithmic derivative in logarithmic susceptibility
time is the conditional endpoint second moment divided by m₂, minus
two. The unrestricted second moment has a residual 1/4 from the
orientation of the tested nearest-neighbour bond.
-/

namespace IsingLattice
noncomputable section
open IsingCurrent Finset Endpoint
open scoped Classical

variable {β : ℝ}

def m2 (i : Fin 4) (β : ℝ) : ℝ := axialMoment i 2 β / chi β

def spatialD (i : Fin 4) (β : ℝ) : ℝ := axialMoment i 2 β / (chi β)^2

def unrestrictedEndpoint (β : ℝ) (φ : Site → ℝ) : ℝ :=
  directions (testMass (majorant (G β)) φ) / (8 * (chi β)^2)

/-- Squared second-moment length in four dimensions. -/
def lengthSq (β : ℝ) : ℝ :=
  (∑' x : Site, (∑ i : Fin 4, (x i : ℝ)^2) * G β x) / (8 * chi β)

/-- A single occupied current gives a positive contribution on one bond. -/
theorem G_step_pos (hβ : 0 < β) (i : Fin 4) : 0 < G β (step i) := by
  let S : Finset Site := {0,step i}
  have he : (0,step i) ∈ bonds S := by
    apply mem_bonds.mpr
    exact ⟨by simp [S],i,by simp⟩
  let e : bonds S := ⟨(0,step i),he⟩
  let n : Counts (bonds S) := fun f => if f = e then 1 else 0
  have hn : (graph S).boundary n = pair 0 (step i) := by
    have h := boundary_single (graph S) e 1
    simpa only [Nat.cast_one, one_ne_zero, if_false] using h
  have hm : 0 < mass (graph S) (fun _ => β) (pair 0 (step i)) n := by
    rw [mass,if_pos hn,weight]
    exact prod_pos fun _ _ => div_pos (pow_pos hβ _) (by positivity)
  apply lt_of_lt_of_le _ (finiteCorr_le S hβ.le _)
  exact div_pos (hm.trans_le (mass_le_Z _ _ _ (fun _ => hβ.le) n))
    (Z_pos _ _ (fun _ => hβ.le))

theorem axialMoment_two_pos (hβ : 0 < β) (hs : Summable (G β)) (i : Fin 4) :
    0 < axialMoment i 2 β := by
  refine (axialMoment_summable hβ.le hs i 2).tsum_pos
    (fun _ => mul_nonneg (sq_nonneg _) (G_nonneg hβ.le _)) (step i) ?_
  simpa [coordinatePower] using G_step_pos hβ i

theorem m2_pos (hβ : 0 < β) (hs : Summable (G β)) (i : Fin 4) : 0 < m2 i β :=
  div_pos (axialMoment_two_pos hβ hs i) (chi_pos hβ.le hs)

theorem spatialD_pos (hβ : 0 < β) (hs : Summable (G β)) (i : Fin 4) : 0 < spatialD i β :=
  div_pos (axialMoment_two_pos hβ hs i) (pow_pos (chi_pos hβ.le hs) _)

theorem axialMoment_relabel (hβ : 0 ≤ β) (i j : Fin 4) (k : ℕ) :
    axialMoment i k β = axialMoment j k β := by
  rw [axialMoment, axialMoment, ← (relabel (Equiv.swap i j)).tsum_eq]
  refine tsum_congr fun x => ?_
  rw [G_relabel hβ]
  simp [coordinatePower, relabel]

theorem lengthSq_eq (hβ : 0 ≤ β) (hs : Summable (G β)) (i : Fin 4) :
    lengthSq β = spatialD i β * chi β / 2 := by
  have hsum : (∑' x : Site, (∑ j : Fin 4, (x j : ℝ)^2) * G β x) =
      ∑ j : Fin 4, axialMoment j 2 β := by
    simp only [sum_mul]
    exact Summable.tsum_finsetSum (f := fun j x => coordinatePower j 2 x * G β x)
      (fun j _ => axialMoment_summable hβ hs j 2)
  have he : (∑ j : Fin 4, axialMoment j 2 β) = 4 * axialMoment i 2 β := by
    rw [sum_congr rfl (g := fun _ => axialMoment i 2 β)
      (fun j _ => axialMoment_relabel hβ j i 2)]
    simp
  have hχ := chi_pos hβ hs
  rw [lengthSq, hsum, he, spatialD]
  field_simp
  ring

theorem spatialD_hasDerivAt (hβ : 0 < β) (hs : Summable (G β)) (i : Fin 4) :
    HasDerivAt (spatialD i)
      (8 * q β * (conditionedEndpoint β (coordinatePower i 2) - 2 * m2 i β)) β := by
  have hχ := chi_pos hβ.le hs
  have hq := q_pos hβ.le hs
  have hd := (axialMoment_hasDerivAt hβ hs i 2).div
    ((chi_hasDerivAt_of_summable hβ hs).pow 2) (pow_pos hχ _).ne'
  apply hd.congr_deriv
  norm_num [conditionedEndpoint, m2]
  field_simp
  ring

theorem spatialD_log_deriv (hβ : 0 < β) (hs : Summable (G β)) (i : Fin 4) :
    deriv (fun b => Real.log (spatialD i b)) β / deriv (fun b => Real.log (chi b)) β =
      conditionedEndpoint β (coordinatePower i 2) / m2 i β - 2 := by
  have hχ := chi_pos hβ.le hs
  have hq := q_pos hβ.le hs
  have hm := axialMoment_two_pos hβ hs i
  rw [((spatialD_hasDerivAt hβ hs i).log (spatialD_pos hβ hs i).ne').deriv,
    ((chi_hasDerivAt_of_summable hβ hs).log hχ.ne').deriv, spatialD, m2]
  field_simp
  ring


theorem axialMoment_one_zero (hβ : 0 ≤ β) (i : Fin 4) :
    axialMoment i 1 β = 0 := by
  have h : axialMoment i 1 β = - axialMoment i 1 β := by
    let f := fun x => coordinatePower i 1 x * G β x
    calc
      _ = ∑' x, f (-x) := ((Equiv.neg Site).tsum_eq f).symm
      _ = _ := by
        rw [axialMoment, ← tsum_neg]
        exact tsum_congr fun x => by simp [f, coordinatePower, G_neg hβ]
  linarith

theorem shifted_square_hasSum (hβ : 0 ≤ β) (hs : Summable (G β)) (i : Fin 4) (a : ℝ) :
    HasSum (fun x => ((x i : ℝ)-a)^2 * G β x)
      (axialMoment i 2 β + a^2 * chi β) := by
  have h1 : HasSum (fun x => coordinatePower i 1 x * G β x) 0 := by
    rw [← axialMoment_one_zero hβ i]
    exact (axialMoment_summable hβ hs i 1).hasSum
  have h2 : HasSum (fun x => coordinatePower i 2 x * G β x) (axialMoment i 2 β) :=
    (axialMoment_summable hβ hs i 2).hasSum
  have h := (h2.sub (h1.mul_left (2*a))).add (hs.hasSum.mul_left (a^2))
  rw [mul_zero, sub_zero] at h
  refine h.congr_fun (fun x => ?_)
  unfold coordinatePower
  ring

theorem unrestricted_second_mass (hβ : 0 ≤ β) (hs : Summable (G β)) (i : Fin 4) (e : Site) :
    testMass (majorant (G β)) (coordinatePower i 2) e =
      2 * axialMoment i 2 β * chi β + (e i : ℝ)^2 * (chi β)^2 := by
  have hp := endpoint_polynomial_summable hβ hs zero_le_one (coordinatePower_bound i 2) e
  have he (x : Site) :
      (∑' y, tested (majorant (G β)) (coordinatePower i 2) e (x,y)) =
      (axialMoment i 2 β + ((x i : ℝ) - e i)^2 * chi β) * G β x := by
    rw [← (shifted_square_hasSum hβ hs i ((x i : ℝ) - e i)).tsum_eq,
        ← tsum_mul_right]
    rw [← (Equiv.subRight e).tsum_eq (fun z : Site =>
      (((z i : ℝ)-((x i : ℝ)-e i))^2 * G β z) * G β x)]
    apply tsum_congr
    intro y
    simp only [tested, majorant, coordinatePower, sub_zero, Equiv.subRight_apply,
      Pi.sub_apply, Int.cast_sub]
    ring
  rw [testMass, hp.tsum_prod]
  simp_rw [he]
  have h := (hs.hasSum.mul_left (axialMoment i 2 β)).add
    ((shifted_square_hasSum hβ hs i (e i)).mul_left (chi β))
  refine Eq.trans (b := axialMoment i 2 β * chi β +
      chi β * (axialMoment i 2 β + (e i : ℝ)^2 * chi β)) ?_ (by ring)
  exact (h.congr_fun (g := fun x : Site =>
    (axialMoment i 2 β + ((x i : ℝ) - e i)^2 * chi β) * G β x)
    (fun x => by ring)).tsum_eq

/-- The +1/4 is the average squared displacement of the two roots
in one coordinate, including both signs of all four axes. -/
theorem unrestricted_second (hβ : 0 ≤ β) (hs : Summable (G β)) (i : Fin 4) :
    unrestrictedEndpoint β (coordinatePower i 2) = 2 * m2 i β + 1/4 := by
  have hχ := chi_pos hβ hs
  have he : (∑ j : Fin 4, ((step j) i : ℝ)^2 * (chi β)^2) = (chi β)^2 := by
    simp [step, ite_pow]
  unfold unrestrictedEndpoint directions
  simp only [unrestricted_second_mass hβ hs, Pi.neg_apply, Int.cast_neg, neg_sq,
    sum_add_distrib, he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  unfold m2
  field_simp
  ring

/-- This is the precise signed endpoint defect that must be integrated. -/
theorem spatialD_log_defect (hβ : 0 < β) (hs : Summable (G β)) (i : Fin 4) :
    deriv (fun b => Real.log (spatialD i b)) β / deriv (fun b => Real.log (chi b)) β =
      (conditionedEndpoint β (coordinatePower i 2) -
        unrestrictedEndpoint β (coordinatePower i 2)) / m2 i β + 1 / (4 * m2 i β) := by
  have hm := m2_pos hβ hs i
  rw [spatialD_log_deriv hβ hs i, unrestricted_second hβ.le hs i]
  field_simp
  ring

end
end IsingLattice
