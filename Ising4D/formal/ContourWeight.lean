import Ising4D.formal.MinimalWall

/-!
# Peierls estimate for a prescribed subset of disagreeing bonds

Flip the unique spin increment furnished by the ray construction.
All bonds of the contour go from antiparallel to parallel and all
other products stay fixed. The map is an involution on the full spin
space. Only its injectivity is used.
-/

namespace IsingLattice.Contour
noncomputable section
open CurrentSwitch IsingCurrent Finset
open scoped Classical

variable {R : ℕ} {C S : Finset Edge} {T : Finset Site}

theorem extBit_add (σ τ : Bits T) (x : Site) :
    extBit (σ + τ) x = extBit σ x + extBit τ x := by
  by_cases h : x ∈ T
  · simp [h]
  · simp [extBit_out _ h]

theorem bond_product (σ : Bits T) (e : Edge) (he : e ∈ plusBonds T) :
    exteriorPlus T σ e.1 * exteriorPlus T σ e.2 = if e ∈ wall σ then -1 else 1 := by
  rw [← sign_extBit,← sign_extBit,← sign_add]
  simp only [wall,mem_filter,he,true_and]
  rcases bit_cases (extBit σ e.1 + extBit σ e.2) with h|h <;> simp [h]

theorem bond_flip (σ τ : Bits T) (e : Edge) :
    exteriorPlus T (σ+τ) e.1 * exteriorPlus T (σ+τ) e.2 =
      (exteriorPlus T σ e.1 * exteriorPlus T σ e.2) *
      (exteriorPlus T τ e.1 * exteriorPlus T τ e.2) := by
  simp only [← sign_extBit, extBit_add, sign_add]
  ring

theorem flip_weight (σ τ : Bits T) (β : ℝ) (hc : wall τ ⊆ wall σ) :
    plusWeight T β (σ+τ) = Real.exp (2 * β * (wall τ).card) * plusWeight T β σ := by
  rw [plusWeight,plusWeight,← Real.exp_add]
  congr 1
  have hs : 2 * β * (wall τ).card = ∑ e ∈ plusBonds T, if e ∈ wall τ then 2 * β else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (wall_sub τ),
        sum_const,nsmul_eq_mul,mul_comm]
  rw [hs,← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  rw [bond_flip,bond_product σ e he,bond_product τ e he]
  by_cases h : e ∈ wall τ
  · rw [if_pos h,if_pos (hc h),if_pos h]
    ring
  · rw [if_neg h,if_neg h]
    ring

def partition (T : Finset Site) (β : ℝ) := ∑ σ, plusWeight T β σ

theorem weight_pos (σ : Bits T) (β : ℝ) : 0 < plusWeight T β σ := Real.exp_pos _

theorem partition_pos (T : Finset Site) (β : ℝ) : 0 < partition T β :=
  sum_pos (fun σ _ => weight_pos σ β) univ_nonempty

def charge (T : Finset Site) (β : ℝ) (C : Finset Edge) : ℝ :=
  ∑ σ : Bits T, if C ⊆ wall σ then plusWeight T β σ else 0

theorem charge_le_of_wall (τ : Bits T) (ht : wall τ = C) (β : ℝ) :
    Real.exp (2 * β * C.card) * charge T β C ≤ partition T β := by
  rw [charge,← sum_filter,mul_sum]
  let U := univ.filter (fun σ : Bits T => C ⊆ wall σ)
  calc
    _ = ∑ σ ∈ U, plusWeight T β (σ + τ) := by
      refine sum_congr rfl fun σ hσ => ?_
      have hh : wall τ ⊆ wall σ := by rw [ht]; exact (mem_filter.mp hσ).2
      rw [flip_weight σ τ β hh,ht]
    _ = ∑ σ ∈ U.image (· + τ), plusWeight T β σ :=
      (sum_image (fun _ _ _ _ h => add_right_cancel h)).symm
    _ ≤ _ := by
      unfold partition
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun σ _ _ => (weight_pos σ β).le)

theorem charge_le (hc : C ⊆ plusBonds (box R)) (hm : Minimal C) (β : ℝ) :
    Real.exp (2 * β * C.card) * charge (box R) β C ≤ partition (box R) β := by
  exact charge_le_of_wall (integrate R C) (wall_integrate hc hm.cuts.1) β

end
end IsingLattice.Contour
