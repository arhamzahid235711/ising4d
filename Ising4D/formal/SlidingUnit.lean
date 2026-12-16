import Ising4D.formal.SlidingFirst
import Ising4D.formal.SlidingInfrared

/-!
# Unit differences in arbitrary directions

In the positive orthant, reflection about xⱼ-xᵢ=m-n compares an
outward step in direction i to a step in the largest coordinate j.
All signs can be restored after this comparison. The sharp axial
pointwise value is retained until the infrared bound is applied.
-/

namespace IsingLattice.Sliding

open Finset Filter
open scoped Classical Topology
noncomputable section

variable {β : ℝ} {r p k m : ℕ}

open PalmEstimate

variable {x : Site} {i j : Fin 4}

theorem compare_step (hβ : 0 ≤ β) (x : Site) (i j : Fin 4) (h : x i ≤ x j) :
    G β (x+step j) ≤ G β (x+step i) := by
  by_cases he : j = i
  · rw [he]
  have ht : Plane.diag j i (x j-x i) (x+step i) = x+step j := by
    funext k
    by_cases hj : k = j
    · subst k
      simp [Plane.diag,step,he]
      omega
    by_cases hi : k = i
    · subst k
      simp [Plane.diag,step,he,Ne.symm he]

    simp [Plane.diag,step,hj,hi]
  rw [← ht]
  exact G_diagonal hβ _ _ _ he _ (sub_nonneg.mpr h) (by simp [step,he]; omega)

theorem abs_radius (x : Site) : maxRadius (fun j => |x j|) = maxRadius x := by
  have he (j : Fin 4) : (|x j|).natAbs = (x j).natAbs := by
    rcases le_total 0 (x j) with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,Int.natAbs_neg]
  simp only [maxRadius,he]

theorem outward_step (hβ : 0 ≤ β) (x : Site) (i : Fin 4) (hx : 0 ≤ x i)
    (hm : 0 < maxRadius x) :
    (maxRadius x:ℝ)*(G β x-G β (x+step i)) ≤ 15*G β (axis (maxRadius x/2)) := by
  let y : Site := fun j => |x j|
  have hy : maxRadius y = maxRadius x := abs_radius _
  obtain ⟨j,_,hj⟩ := univ.exists_mem_eq_sup univ_nonempty (fun k => (y k).natAbs)
  change maxRadius y = (y j).natAbs at hj
  have ht : 0 ≤ y j := abs_nonneg _
  have hz : y j = (maxRadius x:ℤ) := by omega
  have hu : y i ≤ y j := by
    have hv : (y i).natAbs ≤ maxRadius y :=
      le_sup (f := fun k => (y k).natAbs) (mem_univ i)
    omega
  have hs : y+step i = fun j => |(x+step i) j| := by
    funext k
    by_cases hk : k = i
    · simp [y,step,hk,abs_of_nonneg hx,abs_of_nonneg (by omega : 0 ≤ x i+1)]
    · simp [y,step,hk]
  have hc := compare_step hβ y i j hu
  rw [hs,G_absSite hβ] at hc
  have ha := axial_drop hβ y j hm hz
  rw [show G β y = G β x from G_absSite hβ x] at ha
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hc _) (Nat.cast_nonneg _)).trans ha

def unitCost : ℝ := 480*pointCost constant

theorem unitCost_pos : 0 < unitCost := by
  have h := constant_pos
  unfold unitCost pointCost
  positivity

theorem step_bound (hβ : 0 ≤ β) (hc : β ≤ betaC) (x : Site) (i : Fin 4) (hx : 0 ≤ x i) :
    |G β (x+step i)-G β x| * (1+(maxRadius x:ℝ))^3 ≤ unitCost := by
  have h₀ : G β (x+step i) ≤ G β x := by
    exact G_single_coordinate hβ _ _ i hx (by simp)
      (fun j hj => by simp [step,hj])
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h₀)]
  have hi := infrared_at hβ hc
  unfold unitCost
  rcases eq_zero_or_pos (maxRadius x) with hm|hm
  · rw [hm,Nat.cast_zero,add_zero,one_pow,mul_one]
    linarith only [G_nonneg hβ (x+step i),G_le_one hβ x,hi.one_le hβ]
  let m := maxRadius x
  let y := axis (m/2)
  have hy : m/2 ≤ maxRadius y := by
    have hv := (mem_box.mp (maxRadius_le.mp (le_refl (maxRadius y)))) 0
    change _ ∧ y 0 ≤ _ at hv
    change _ ∧ (↑(m/2):ℤ) ≤ _ at hv
    omega
  have ht : (m:ℝ) ≤ 2*(1+(maxRadius y:ℝ)) := by
    exact_mod_cast show m ≤ 2*(1+maxRadius y) by omega
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg m) ht 2
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hu := pow_le_pow_left₀ (by positivity : 0 ≤ 1+(m:ℝ))
    (show 1+(m:ℝ) ≤ 2*m by linarith) 3
  have hs : (m:ℝ)^2*G β y ≤ 4*pointCost constant := by
    linarith only [hi y,mul_le_mul_of_nonneg_right hp (G_nonneg hβ y)]
  have hg : (m:ℝ)*(G β x-G β (x+step i)) ≤ 15*G β y := outward_step hβ x i hx hm
  change (G β x-G β (x+step i))*(1+(m:ℝ))^3 ≤ _
  linarith only [hs,mul_le_mul_of_nonneg_left hg (sq_nonneg (m:ℝ)),
    mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h₀)]

end
end IsingLattice.Sliding
