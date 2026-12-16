import Ising4D.formal.Plane
import Ising4D.formal.CoordinateFlip
import Ising4D.formal.DPInput

/-!
# Order in the absolute values of coordinates

An axial reflection gives monotonicity in a single nonnegative coordinate,
with no restriction on the other coordinates. Sign changes and repeated
reflections then give the upper MMS comparison.
-/

namespace IsingLattice
noncomputable section

open Finset

variable {β : ℝ}

theorem G_single_coordinate (hβ : 0 ≤ β) (x y : Site) (i : Fin 4)
    (hx : 0 ≤ x i) (hy : x i ≤ y i) (he : ∀ j, j ≠ i → x j = y j) :
    G β y ≤ G β x := by
  let R := Plane.axisPlane i (x i + y i)
  have hs : R.reflect x = y := by
    funext j
    change Plane.along i _ x j = y j
    by_cases h : j = i
    · subst j
      simp [Plane.along]
    · simp [Plane.along,h,he j h]
  rw [← hs]
  exact R.origin hβ (by change 0 ≤ x i + y i - 2*0; omega)
    (by change 0 ≤ x i + y i - 2*x i; omega)

theorem G_coordinate (hβ : 0 ≤ β) (x y : Site) (i : Fin 4)
    (hxy : (x i).natAbs ≤ (y i).natAbs) (he : ∀ j, j ≠ i → x j = y j) :
    G β y ≤ G β x := by
  have hoff (j : Fin 4) (h : j ≠ i) (z : Site) : flipAxis i z j = z j := by
    simp [flipAxis,h]
  have hon (z : Site) : flipAxis i z i = -z i := by simp [flipAxis]
  rcases le_total 0 (x i) with hx | hx <;> rcases le_total 0 (y i) with hy | hy
  · exact G_single_coordinate hβ x y i hx (by omega) he
  · rw [← G_flip hβ i y]
    exact G_single_coordinate hβ x _ i hx (by rw [hon]; omega)
      (fun j h => by rw [hoff j h,he j h])
  · rw [← G_flip hβ i x]
    exact G_single_coordinate hβ _ y i (by rw [hon]; omega) (by rw [hon]; omega)
      (fun j h => by rw [hoff j h,he j h])
  · rw [← G_flip hβ i x,← G_flip hβ i y]
    exact G_single_coordinate hβ _ _ i (by rw [hon]; omega) (by rw [hon,hon]; omega)
      (fun j h => by rw [hoff j h,hoff j h,he j h])

theorem G_coordinate_set (hβ : 0 ≤ β) (S : Finset (Fin 4)) (x y : Site)
    (hxy : ∀ i, (x i).natAbs ≤ (y i).natAbs) (he : ∀ i ∉ S, x i = y i) :
    G β y ≤ G β x := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    have hx : x = y := funext fun i => he i (by simp)
    rw [hx]
  | @insert i S hi ih =>
    let z : Site := fun k => if k = i then y i else x k
    refine (ih z ?_ ?_).trans (G_coordinate hβ x z i ?_ ?_)
    · intro j
      by_cases h : j = i
      · subst j; simp [z]
      · simp only [z,if_neg h]; exact hxy j
    · intro j hj
      by_cases h : j = i
      · subst j; simp [z]
      · simp only [z,if_neg h]
        exact he j (by simp [h,hj])
    · simpa [z] using hxy i
    · intro j hj
      simp [z,hj]

theorem G_order (hβ : 0 ≤ β) {x y : Site} (hxy : ∀ i, (x i).natAbs ≤ (y i).natAbs) :
    G β y ≤ G β x :=
  G_coordinate_set hβ univ x y hxy (by simp)

theorem G_absSite (hβ : 0 ≤ β) (x : Site) : G β (fun i => |x i|) = G β x := by
  have he (i : Fin 4) : (|x i|).natAbs = (x i).natAbs := by
    rcases le_total 0 (x i) with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Int.natAbs_neg]
  apply le_antisymm <;> apply G_order hβ <;> intro i <;> rw [he]

theorem G_axis_antitone (hβ : 0 ≤ β) : Antitone (fun r => G β (axis r)) := by
  intro r s hrs
  apply G_order hβ
  intro j
  by_cases h : j = 0 <;> simp [axis,h,hrs]

theorem mms_upper (hβ : 0 ≤ β) : AxialUpper (G β) := by
  intro x
  obtain ⟨i,_,hi⟩ := univ.exists_mem_eq_sup univ_nonempty (fun j => (x j).natAbs)
  rw [← G_relabel hβ (Equiv.swap 0 i) (axis (maxRadius x))]
  apply G_order hβ
  intro j
  have hp : (Equiv.swap 0 i).symm j = 0 ↔ j = i := by
    rw [Equiv.symm_apply_eq,Equiv.swap_apply_left]
  simp only [relabel, Equiv.coe_fn_mk, axis, hp]
  by_cases hj : j = i
  · subst j
    simpa [maxRadius] using hi.le
  · simp [hj]

end
end IsingLattice
