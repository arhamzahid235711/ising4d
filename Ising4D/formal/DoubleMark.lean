import Ising4D.formal.ArmTransport

/-!
# Two ordinary arms marked at a common site

Sum over all roots of the second ordinary arm before moving the mark
on the first arm to zero. Each operation gives one full-lattice χ.
The test can depend jointly on both components and the position of
the mark. All infinite rearrangements have summability proofs.
-/

namespace IsingLattice.DoubleMark

open Finset Depleted
open scoped Classical
noncomputable section

variable {β : ℝ}

abbrev Score := Finset Site → Finset Site → Site → ℝ

def Bounded (F : Score) : Prop := ∀ P Q z, 0 ≤ F P Q z ∧ F P Q z ≤ 1

def Covariant (F : Score) : Prop :=
  ∀ P Q z, F (shiftCluster z P) (shiftCluster z Q) z = F P Q 0

def secondMean (β : ℝ) (F : Score) (P : Finset Site) (z : Site) : ℝ :=
  ∑' Q, palmLaw β z Q * F P Q z

def marks (F : Score) (P Q : Finset Site) : ℝ := ∑ z ∈ P ∩ Q, F P Q z

def row (β : ℝ) (F : Score) (P : Finset Site) (b : Site) : ℝ :=
  ∑' Q, ordinaryLaw β b Q * marks F P Q

def total (β : ℝ) (F : Score) (b : Site) : ℝ :=
  ∑' P, ordinaryLaw β 0 P * row β F P b

variable {F : Score}

theorem second_summable (hβ : 0 ≤ β) (hs : Summable (G β)) (hf : Bounded F)
    (P : Finset Site) (z : Site) :
    Summable (fun Q => palmLaw β z Q * F P Q z) :=
  Summable.of_nonneg_of_le
    (fun Q => mul_nonneg (palmLaw_nonneg hβ z Q) (hf P Q z).1)
    (fun Q => mul_le_of_le_one_right (palmLaw_nonneg hβ z Q) (hf P Q z).2)
    (palmLaw_summable hβ hs z)

theorem second_bounds (hβ : 0 ≤ β) (hs : Summable (G β)) (hf : Bounded F)
    (P : Finset Site) (z : Site) :
    0 ≤ secondMean β F P z ∧ secondMean β F P z ≤ 1 := by
  refine ⟨tsum_nonneg fun Q => mul_nonneg (palmLaw_nonneg hβ z Q) (hf P Q z).1,?_⟩
  exact ((second_summable hβ hs hf P z).tsum_le_tsum
    (fun Q => mul_le_of_le_one_right (palmLaw_nonneg hβ z Q) (hf P Q z).2)
    (palmLaw_summable hβ hs z)).trans_eq (palmLaw_mass hβ hs z).tsum_eq

theorem second_shift (hβ : 0 ≤ β) (ht : Covariant F) (P : Finset Site) (z : Site) :
    secondMean β F (shiftCluster z P) z = secondMean β F P 0 := by
  rw [secondMean,secondMean,← (shiftCluster z).tsum_eq]
  refine tsum_congr fun Q => ?_
  rw [ht P Q z,show palmLaw β z (shiftCluster z Q) = palmLaw β 0 Q from
    by simpa only [zero_add] using palmLaw_shift hβ 0 z Q]

theorem marks_nonneg (hf : Bounded F) (P Q : Finset Site) : 0 ≤ marks F P Q :=
  sum_nonneg fun z _ => (hf P Q z).1

/-- With both shapes fixed, the second root ranges over the second
shape. Its weight sum is χ times the Palm weight at any common mark. -/
theorem second_root_sum (hβ : 0 ≤ β) (hs : Summable (G β)) (F : Score)
    (P Q : Finset Site) :
    (∑' b, ordinaryLaw β b Q * marks F P Q) =
      chi β * ∑ z ∈ P, palmLaw β z Q * F P Q z := by
  have hz (b) (hb : b ∉ Q) : ordinaryLaw β b Q = 0 :=
    Classical.byContradiction fun h => hb (ordinaryLaw_root hβ hs _ _ h)
  rw [tsum_mul_right,tsum_eq_sum hz,marks,← filter_mem_eq_inter,sum_filter,mul_sum,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [palmLaw_eq_ordinary hβ]
  split
  · rw [← mul_assoc,← mul_assoc,mul_one_div_cancel (chi_pos hβ hs).ne',one_mul]
  · simp

theorem second_joint (hβ : 0 ≤ β) (hs : Summable (G β)) (hf : Bounded F)
    (P : Finset Site) :
    Summable (fun t : Finset Site × Site => ordinaryLaw β t.2 t.1 * marks F P t.1) := by
  have hn (t : Finset Site × Site) : 0 ≤ ordinaryLaw β t.2 t.1 * marks F P t.1 :=
    mul_nonneg (ordinaryLaw_nonneg hβ hs _ _) (marks_nonneg hf _ _)
  refine (summable_prod_of_nonneg hn).mpr ⟨?_,?_⟩
  · intro Q
    refine summable_of_ne_finset_zero (s := Q) fun b hb => ?_
    have hz : ordinaryLaw β b Q = 0 :=
      Classical.byContradiction fun h => hb (ordinaryLaw_root hβ hs _ _ h)
    rw [hz,zero_mul]
  · simp only [second_root_sum hβ hs]
    exact (summable_sum (s := P) (fun z _ => second_summable hβ hs hf P z)).mul_left _

theorem row_nonneg (hβ : 0 ≤ β) (hs : Summable (G β)) (hf : Bounded F)
    (P : Finset Site) (b : Site) : 0 ≤ row β F P b :=
  tsum_nonneg fun Q => mul_nonneg (ordinaryLaw_nonneg hβ hs b Q) (marks_nonneg hf P Q)

theorem row_sum (hβ : 0 ≤ β) (hs : Summable (G β)) (hf : Bounded F)
    (P : Finset Site) :
    HasSum (row β F P) (chi β * ∑ z ∈ P, secondMean β F P z) := by
  have hj := second_joint hβ hs hf P
  have hr : (∑' b, row β F P b) = chi β * ∑ z ∈ P, secondMean β F P z := by
    unfold row
    rw [Summable.tsum_comm (f := fun Q b => ordinaryLaw β b Q * marks F P Q) hj]
    simp_rw [second_root_sum hβ hs]
    rw [tsum_mul_left,Summable.tsum_finsetSum (s := P)
      (fun z _ => second_summable hβ hs hf P z)]
    rfl
  rw [← hr]
  exact (show Summable (row β F P) from hj.prod_symm.prod).hasSum

theorem row_upper (hβ : 0 ≤ β) (hs : Summable (G β)) (hf : Bounded F) (P : Finset Site) :
    (∑' b, ordinaryLaw β 0 P * row β F P b) ≤ ordinaryLaw β 0 P * (P.card : ℝ) * chi β := by
  have hu : (∑ z ∈ P, secondMean β F P z) ≤ (P.card : ℝ) := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      sum_le_sum (s := P) (fun z _ => (second_bounds hβ hs hf P z).2)
  rw [tsum_mul_left,(row_sum hβ hs hf P).tsum_eq,mul_assoc,mul_comm (chi β)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (chi_pos hβ hs).le)
    (ordinaryLaw_nonneg hβ hs 0 P)

theorem first_joint (hβ : 0 ≤ β) (hs : Summable (G β)) (hf : Bounded F) :
    Summable (fun t : Finset Site × Site => ordinaryLaw β 0 t.1 * row β F t.1 t.2) := by
  have hn (t : Finset Site × Site) : 0 ≤ ordinaryLaw β 0 t.1 * row β F t.1 t.2 :=
    mul_nonneg (ordinaryLaw_nonneg hβ hs 0 t.1) (row_nonneg hβ hs hf t.1 t.2)
  have ha (P : Finset Site) : Summable (fun b => ordinaryLaw β 0 P * row β F P b) :=
    (row_sum hβ hs hf P).summable.mul_left (ordinaryLaw β 0 P)
  have hc := Summable.of_nonneg_of_le (fun P => tsum_nonneg fun b => hn (P,b))
    (row_upper hβ hs hf) ((size_summable hβ hs 0).mul_right (chi β))
  exact (summable_prod_of_nonneg hn).mpr ⟨ha,hc⟩

theorem total_nonneg (hβ : 0 ≤ β) (hs : Summable (G β)) (hf : Bounded F) (b : Site) :
    0 ≤ total β F b :=
  tsum_nonneg fun P => mul_nonneg (ordinaryLaw_nonneg hβ hs 0 P) (row_nonneg hβ hs hf P b)

theorem total_summable (hβ : 0 ≤ β) (hs : Summable (G β)) (hf : Bounded F) (b : Site) :
    Summable (fun P => ordinaryLaw β 0 P * row β F P b) :=
  (first_joint hβ hs hf).prod_symm.prod_factor b

theorem first_sum (hβ : 0 ≤ β) (hs : Summable (G β)) (hf : Bounded F) (ht : Covariant F) :
    (∑' b, total β F b) = chi β ^ 2 * ∑' P, palmLaw β 0 P * secondMean β F P 0 := by
  unfold total
  rw [Summable.tsum_comm (f := fun P b => ordinaryLaw β 0 P * row β F P b)
    (first_joint hβ hs hf)]
  have he (P) : (∑' b, ordinaryLaw β 0 P * row β F P b) =
      chi β * (ordinaryLaw β 0 P * ∑ z ∈ P, secondMean β F P z) := by
    rw [tsum_mul_left,(row_sum hβ hs hf P).tsum_eq,mul_left_comm]
  simp_rw [he]
  rw [tsum_mul_left,ordinary_transport hβ hs (fun P z _ => second_bounds hβ hs hf P z)
    (second_shift hβ ht),sq,mul_assoc]

/-- Two independent ordinary arms, summed over the second root and
marked at every common site, become the rooted product Palm law. -/
theorem transport (hβ : 0 ≤ β) (hs : Summable (G β)) (hf : Bounded F) (ht : Covariant F) :
    HasSum (total β F) (chi β ^ 2 * ∑' P, commonLaw β 0 P * F P.1 P.2 0) := by
  have hc := common_test_summable hβ hs 0 (fun P => F P.1 P.2 0) (M := 1)
    (fun P => by rw [abs_of_nonneg (hf _ _ _).1]; exact (hf _ _ _).2)
  have he : (∑' P, commonLaw β 0 P * F P.1 P.2 0) =
      ∑' P, palmLaw β 0 P * secondMean β F P 0 := by
    rw [hc.tsum_prod]
    simp only [commonLaw,mul_assoc,tsum_mul_left,secondMean]
  rw [he,← first_sum hβ hs hf ht]
  exact (show Summable (total β F) from (first_joint hβ hs hf).prod_symm.prod).hasSum

end
end IsingLattice.DoubleMark
