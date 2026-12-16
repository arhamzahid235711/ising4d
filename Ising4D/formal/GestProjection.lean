import Ising4D.formal.GestPricesAt

/-!
# Integrating costs that see only a finite projection of a random component

Use the pushforward of the actual law on all lattice components. This
avoids both an infinite Fubini argument and any requirement of
measurability in the interpolation parameter for the intermediate
bounds. Only the three densities to be integrated require it.
-/

namespace IsingLattice.Gest
noncomputable section
open Finset MeasureTheory
open scoped Classical

variable (W : PalmWeights (Finset Site)) (S : Finset Site)
variable {f g : Finset Site → ℝ}

def project (f : Finset Site → ℝ) : ℝ :=
  ∑ K ∈ S.powerset, W.point (S ∩ ·) K * f K

theorem projected_eq {α : Type*} (P : PalmWeights α) (π : α → α)
    (T : Finset α) (hm : ∀ i, π i ∈ T) (F : α → ℝ) (hf : ∀ i, F (π i) = F i) :
    ∑ x ∈ T, P.point π x * F x = P.avg F := by
  let term (x i : α) := P.w i * (if π i = x then (1:ℝ) else 0) * F x
  have hs : ∀ x ∈ T, Summable (term x) := fun x _ =>
    (P.integrable (PalmWeights.indicator_bound π x)).mul_right (F x)
  have he (x) : P.point π x * F x = ∑' i, term x i := tsum_mul_right.symm
  simp_rw [he]
  rw [← Summable.tsum_finsetSum hs]
  refine tsum_congr fun i => ?_
  rw [sum_eq_single_of_mem (π i) (hm i)]
  · simp [term,hf i]
  · exact fun x _ hn => by simp [term,Ne.symm hn]

theorem project_eq (hf : ∀ P, f (S ∩ P) = f P) : project W S f = W.avg f :=
  projected_eq W (S ∩ ·) S.powerset (fun _ => mem_powerset.mpr inter_subset_left) f hf

theorem project_const (c : ℝ) : project W S (fun _ => c) = c :=
  (project_eq W S (fun _ => rfl)).trans (W.avg_const c)

theorem project_mono (h : ∀ P, f P ≤ g P) : project W S f ≤ project W S g := by
  refine sum_le_sum fun K _ => mul_le_mul_of_nonneg_left (h K) ?_
  exact tsum_nonneg fun P => mul_nonneg (W.nonneg P) (by dsimp; split <;> simp)

theorem project_add (f g : Finset Site → ℝ) :
    project W S (fun P => f P + g P) = project W S f + project W S g := by
  simp only [project,mul_add,sum_add_distrib]

theorem project_sub (f g : Finset Site → ℝ) :
    project W S (fun P => f P - g P) = project W S f - project W S g := by
  simp only [project,mul_sub,sum_sub_distrib]

theorem project_mul (c : ℝ) (f : Finset Site → ℝ) :
    project W S (fun P => c * f P) = c * project W S f := by
  unfold project
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem project_sum {ι : Type*} (K : Finset ι) (f : ι → Finset Site → ℝ) :
    project W S (fun P => ∑ i ∈ K, f i P) = ∑ i ∈ K, project W S (f i) := by
  simp only [project,mul_sum]
  rw [sum_comm]

theorem project_diff {c : ℝ} (h : ∀ P, |f P - g P| ≤ c) :
    |project W S f - project W S g| ≤ c := by
  rw [← project_sub]
  apply abs_le.mpr
  constructor
  · exact (project_const W S (-c)).symm.le.trans (project_mono W S fun P => (abs_le.mp (h P)).1)
  · exact (project_mono W S (g := fun _ => c) fun P => (abs_le.mp (h P)).2).trans_eq
      (project_const W S c)

variable {γ : ℝ} {F : Finset Site → ℝ → ℝ}

theorem project_integrable (h : ∀ P, IntervalIntegrable (F P) volume 0 γ) :
    IntervalIntegrable (fun u => project W S (fun P => F P u)) volume 0 γ := by
  convert
    IntervalIntegrable.sum S.powerset (f := fun P u => W.point (S ∩ ·) P * F P u)
      (fun P _ => (h P).const_mul _) using 1
  ext u
  simp only [Finset.sum_apply,project]

theorem integral_project (h : ∀ P, IntervalIntegrable (F P) volume 0 γ) :
    (∫ u in (0:ℝ)..γ, project W S (fun P => F P u)) =
      project W S (fun P => ∫ u in (0:ℝ)..γ, F P u) := by
  unfold project
  rw [intervalIntegral.integral_finset_sum (f := fun P u => W.point (S ∩ ·) P * F P u)
    (fun P _ => (h P).const_mul _)]
  simp only [intervalIntegral.integral_const_mul]

end
end IsingLattice.Gest
