import Ising4D.formal.PSD
import Ising4D.formal.SpinPSD
import Ising4D.formal.Translation

/-!
# Reflection positivity in the free thermodynamic limit

The quadratic form has signed coefficients, so enlarge *all*
volumes along the same cofinal map and take a common limit.
An integer axial or diagonal plane separates the open halves.
-/

namespace IsingLattice
noncomputable section
open CurrentSwitch IsingCurrent Finset Filter
open scoped Topology

namespace LatticeMirror

variable (R : LatticeMirror) {ι : Type}

def Separates : Prop := ∀ x i, R.Separated x (x+step i)

theorem finite_psd (hs : R.Separates) {S : Finset Site} (h : R.Closed S)
    (β : ℝ) (D : Finset ι) (a : ι → Site) (c : ι → ℝ)
    (ha : ∀ i ∈ D, 0 ≤ R.height (a i)) (hm : ∀ i ∈ D, a i ∈ S) :
    0 ≤ ∑ i ∈ D, ∑ j ∈ D, c i * c j * finiteCorr S β (pair (a i) (R.reflect (a j))) := by
  have hl (e : bonds S) : (R.onSet h).Separated ((spinGraph S).left e)
      ((spinGraph S).right e) := by
    obtain ⟨i, hi⟩ := (mem_bonds.mp e.property).2
    have hx := hs e.val.1 i
    rw [← hi] at hx
    exact hx
  let b : D → S := fun i => ⟨a i,hm i i.property⟩
  have hp := (R.onSet h).reflected_psd (spinGraph S) (R.symmetric h β) hl
    b (fun i => c i) (fun i => ha i i.property)
  refine hp.trans_eq ?_
  rw [← sum_attach D]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_attach D]
  refine sum_congr rfl fun j _ => ?_
  exact congrArg (fun z => c i * c j * z)
    ((twoPoint_spin S β (b i) ((R.onSet h).reflect (b j))).trans
      (twoPoint_current _ _ _ _)).symm

theorem positive (hs : R.Separates) {β : ℝ} (hβ : 0 ≤ β) : R.Positive β := by
  intro ι D a c ha
  classical
  choose T hT hcl using R.close
  let A : Finset Site → Finset Site := fun S => T (D.image a ∪ S)
  have hA : Tendsto A atTop atTop := tendsto_atTop_mono
    (fun S => (subset_union_right : S ⊆ D.image a ∪ S).trans (hT _)) tendsto_id
  have ht : Tendsto (fun S => ∑ i ∈ D, ∑ j ∈ D, c i * c j *
      finiteCorr (A S) β (pair (a i) (R.reflect (a j)))) atTop
      (𝓝 (∑ i ∈ D, ∑ j ∈ D, c i * c j * G β (R.reflect (a j) - a i))) := by
    refine tendsto_finset_sum D fun i _ => tendsto_finset_sum D fun j _ => ?_
    rw [← freeCorr_pair hβ]
    exact tendsto_const_nhds.mul ((finiteCorr_tendsto hβ _).comp hA)
  exact ge_of_tendsto ht (Eventually.of_forall fun S =>
    R.finite_psd hs (hcl (D.image a ∪ S)) β D a c ha
      (fun i hi => hT _ (mem_union_left _ (mem_image_of_mem a hi))))

end LatticeMirror

namespace Plane

theorem axis_positive (i : Fin 4) (n : ℤ) {β : ℝ} (hβ : 0 ≤ β) :
    (axisPlane i (2*n)).Positive β := by
  refine LatticeMirror.positive _ ?_ hβ
  intro x j
  simp only [Mirror.Separated,axisPlane,axial,Pi.add_apply,step]
  split_ifs <;> omega

theorem diagonal_positive (i j : Fin 4) (h : i ≠ j) (n : ℤ) {β : ℝ} (hβ : 0 ≤ β) :
    (diagonalPlane i j h n).Positive β := by
  refine LatticeMirror.positive _ ?_ hβ
  intro x k
  simp only [Mirror.Separated,diagonalPlane,diagonal,Pi.add_apply,step]
  split_ifs <;> omega

end Plane
end
end IsingLattice
