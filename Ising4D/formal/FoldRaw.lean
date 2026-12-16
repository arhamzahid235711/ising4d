import Ising4D.formal.FoldWeight

/-!
# Summing the folded source masks

After fixing the second source string B, the first is fixed by the
original source and the reflected B. The count exchange is a
permutation of a pair of count spaces. Summing the unused coordinate
contributes exactly one. No factorials or source normalisers move
outside a dependent sum.
-/

namespace IsingCurrent.Folding

open CurrentSwitch Finset
open scoped Classical
noncomputable section

variable {E V : Type*} {G : Bonds E V} {R : Mirror V} (D : Folding G R)

def test (P : Counts E → Prop) : Counts E → Counts E → ℝ :=
  onTotal (fun N => D.clear N ∧ P (D.doubled N)) (fun _ _ => 1)

variable [Fintype E] [DecidableEq V] [Fintype V]

theorem sum_masks (J : E → ℝ) (A : Bits V) (P : Counts E → Prop)
    (n m : Counts E) :
    (∑ B : Bits V, pairTerm G (D.first J) (D.second J) (A + D.flipMask B) B (D.test P) (n,m)) =
    (if G.boundary n + D.flipMask (G.boundary m) = A then
      weight (D.first J) n * weight (D.second J) m else 0) * D.test P n m := by
  rw [sum_eq_single_of_mem (G.boundary m) (mem_univ _) (fun B _ h => by
    simp [pairTerm,mass,Ne.symm h])]
  have he : G.boundary n = A + D.flipMask (G.boundary m) ↔
      G.boundary n + D.flipMask (G.boundary m) = A := by
    constructor
    · intro h; rw [h,CurrentSwitch.add_cancel]
    · intro h; rw [← h,CurrentSwitch.add_cancel]
  simp only [pairTerm,mass,if_true,he,ite_mul,zero_mul]

omit [Fintype V] in
theorem original_support (J : E → ℝ) (A : Bits V) (P : Counts E → Prop) :
    Function.support (fun p : Counts E × Counts E =>
      mass G J A p.1 * weight 0 p.2 * (if P (D.doubled p.1) then (1:ℝ) else 0)) ⊆
        Set.range (fun n : Counts E => (n,(0 : Counts E))) := by
  intro p hp
  have hz : weight 0 p.2 ≠ 0 := fun h => hp (by simp [h])
  have he : p.2 = 0 := by
    funext e
    by_contra h
    exact hz (prod_eq_zero (mem_univ e) (by simp [show p.2 e ≠ 0 from h]))
  exact ⟨p.1,Prod.ext rfl he.symm⟩

theorem sum_swap (J : E → ℝ) (hb : D.balanced J) (A : Bits V) (P : Counts E → Prop)
    (p : Counts E × Counts E) :
    (∑ B : Bits V, pairTerm G (D.first J) (D.second J) (A + D.flipMask B) B
      (D.test P) (D.perm p)) =
    mass G J A p.1 * weight 0 p.2 * (if P (D.doubled p.1) then (1:ℝ) else 0) := by
  change (∑ B : Bits V, pairTerm _ _ _ _ _ _ ((D.swap p).1,(D.swap p).2)) = _
  rw [sum_masks,weight_swap D J hb]
  rcases p with ⟨n,m⟩
  by_cases h : m = 0
  · subst m
    change (if G.boundary (D.foldPair n).1 + D.flipMask (G.boundary (D.foldPair n).2) = A
        then weight J n * weight 0 0 else 0) * D.test P (D.foldPair n).1 (D.foldPair n).2 = _
    rw [fold_boundary]
    simp only [mass,weight_zero,mul_one,test,onTotal,fold_clear,fold_total,true_and]
  · have hz : weight 0 m = 0 := by
      obtain ⟨e,he⟩ := Function.ne_iff.mp h
      exact prod_eq_zero (mem_univ e) (by simp [show m e ≠ 0 from he])
    simp [hz]

/-- Exact two-colour expansion of an arbitrary event of the folded
total. Both sides still carry the original unnormalised mass. -/
theorem raw (J : E → ℝ) (hb : D.balanced J) (A : Bits V) (P : Counts E → Prop) :
    (∑' n, mass G J A n * (if P (D.doubled n) then (1:ℝ) else 0)) =
      ∑ B : Bits V, pairRaw G (D.first J) (D.second J) (A + D.flipMask B) B (D.test P) := by
  have hs (B : Bits V) (_ : B ∈ univ) :=
    summable_pairTerm G (D.first J) (A + D.flipMask B) (D.second J) B (D.test P)
      (onTotal_one_bound _)
  have hi : Function.Injective (fun n : Counts E => (n,(0 : Counts E))) :=
    fun _ _ he => congrArg Prod.fst he
  unfold pairRaw
  rw [← Summable.tsum_finsetSum hs,← D.perm.tsum_eq]
  simp_rw [D.sum_swap J hb A P]
  rw [← hi.tsum_eq (D.original_support J A P)]
  simp

end
end IsingCurrent.Folding
