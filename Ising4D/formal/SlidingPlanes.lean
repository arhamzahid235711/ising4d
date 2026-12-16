import Ising4D.formal.SlidingPairs

/-!
# Reflections and displacements in integer planes

An axial plane at height n has parameter 2n in Plane.axisPlane.
A diagonal plane at height n has parameter n in Plane.diagonalPlane.
Consequently a displacement r along the normal changes the projected
coordinate by r in the first case and 2r in the second.
-/

namespace IsingLattice.Sliding

open Finset Filter
open scoped Classical Topology
noncomputable section

variable {β : ℝ} {r p k m : ℕ}

open Plane

def ray (i : Fin 4) (t : ℤ) : Site := fun j => if j = i then t else 0

def skew (i j : Fin 4) (t : ℤ) : Site := ray i t - ray j t

theorem ray_add (i : Fin 4) (s t : ℤ) : ray i s + ray i t = ray i (s+t) := by
  funext j
  by_cases h : j = i <;> simp [ray,h]

theorem ray_sub (i : Fin 4) (s t : ℤ) : ray i s - ray i t = ray i (s-t) := by
  funext j
  by_cases h : j = i <;> simp [ray,h]

theorem ray_double (i : Fin 4) (t : ℤ) : ray i t + ray i t = ray i (2*t) := by
  rw [ray_add,two_mul]

theorem ray_zero (i : Fin 4) : ray i 0 = 0 := by ext; simp [ray]

theorem ray_axis (m : ℕ) : ray 0 (m:ℤ) = axis m := rfl

theorem skew_add (i j : Fin 4) (s t : ℤ) : skew i j s + skew i j t = skew i j (s+t) := by
  rw [skew,skew,skew,← ray_add,← ray_add]
  abel

theorem skew_sub (i j : Fin 4) (s t : ℤ) : skew i j s - skew i j t = skew i j (s-t) := by
  rw [skew,skew,skew,← ray_sub,← ray_sub]
  abel

theorem skew_double (i j : Fin 4) (t : ℤ) : skew i j t + skew i j t = skew i j (2*t) := by
  rw [skew_add,two_mul]

theorem axis_symm (hβ : 0 ≤ β) (i : Fin 4) (n : ℤ) :
    KernelSymm (axisPlane i (2*n)) β := by
  intro x y
  change G β (along i _ y-x) = G β (along i _ x-y)
  rw [← G_neg hβ (along i _ x-y),← G_flip hβ i (-(along i _ x-y))]
  congr 1
  funext j
  by_cases hj : j = i <;> simp [along,flipAxis,hj]
  omega

theorem diag_symm (hβ : 0 ≤ β) (i j : Fin 4) (h : i ≠ j) (n : ℤ) :
    KernelSymm (diagonalPlane i j h n) β := by
  intro x y
  change G β (Plane.diag i j n y-x) = G β (Plane.diag i j n x-y)
  rw [← G_neg hβ (Plane.diag i j n x-y),← G_relabel hβ (Equiv.swap i j) (-(Plane.diag i j n x-y))]
  congr 1
  funext k
  by_cases hi : k = i
  · subst k
    simp [Plane.diag,relabel,h.symm]
    omega
  by_cases hj : k = j
  · subst k
    simp [Plane.diag,relabel,h.symm]
    omega
  simp [Plane.diag,relabel,hi,hj,Equiv.swap_apply_of_ne_of_ne hi hj]


theorem axis_reverses (i : Fin 4) (n t : ℤ) : Reverses (axisPlane i (2*n)) (ray i t) := by
  intro x
  constructor <;> funext j <;> by_cases h : j = i <;>
    simp [axisPlane,Plane.axial,along,ray,h] <;> omega

theorem diag_reverses (i j : Fin 4) (h : i ≠ j) (n t : ℤ) :
    Reverses (diagonalPlane i j h n) (skew i j t) := by
  intro x
  constructor <;> funext k <;> by_cases hi : k = i <;> by_cases hj : k = j <;>
    simp [diagonalPlane,Plane.diagonal,Plane.diag,skew,ray,hi,hj,h,h.symm] <;> omega

theorem axis_side (i : Fin 4) (n t : ℤ) (x : Site) (ht : 0 ≤ t) (hx : x i + t ≤ n) :
    PairSide (axisPlane i (2*n)) (ray i t) x := by
  simp [PairSide,axisPlane,Plane.axial,ray]
  omega

theorem diag_side (i j : Fin 4) (h : i ≠ j) (n t : ℤ) (x : Site)
    (ht : 0 ≤ t) (hx : x i - x j + 2*t ≤ n) :
    PairSide (diagonalPlane i j h n) (skew i j t) x := by
  simp [PairSide,diagonalPlane,Plane.diagonal,skew,ray,h,h.symm]
  omega

theorem axis_foot (i : Fin 4) (n : ℤ) (x : Site) :
    x - (axisPlane i (2*n)).reflect x = ray i (2*(x i-n)) := by
  funext j
  by_cases h : j = i <;> simp [axisPlane,Plane.axial,along,ray,h]
  omega

theorem diag_foot (i j : Fin 4) (h : i ≠ j) (n : ℤ) (x : Site) :
    x - (diagonalPlane i j h n).reflect x = skew i j (x i-x j-n) := by
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;>
    simp [diagonalPlane,Plane.diagonal,Plane.diag,skew,ray,hi,hj,h,h.symm] <;> omega

theorem axis_origin (i : Fin 4) (n : ℤ) :
    (axisPlane i (2*n)).reflect 0 = ray i (2*n) := by
  funext j
  by_cases h : j = i <;> simp [axisPlane,Plane.axial,along,ray,h]

theorem diag_origin (i j : Fin 4) (h : i ≠ j) (n : ℤ) :
    (diagonalPlane i j h n).reflect 0 = skew i j n := by
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;>
    simp [diagonalPlane,Plane.diagonal,Plane.diag,skew,ray,hi,hj,h,h.symm]

end
end IsingLattice.Sliding
