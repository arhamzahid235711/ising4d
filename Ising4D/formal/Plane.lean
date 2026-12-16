import Ising4D.formal.LatticeMirror

/-!
# Axial and diagonal mirrors for nearest-neighbour bonds

The axial plane is allowed to pass halfway between lattice sites. The
diagonal plane has integer offset and changes its height by at most one
on a bond, so an edge cannot join the two open sides.
-/

namespace IsingLattice
noncomputable section
open IsingCurrent

namespace Plane

def along (i : Fin 4) (c : ℤ) (x : Site) : Site :=
  fun k => if k = i then c - x i else x k

def axial (i : Fin 4) (c : ℤ) : Mirror Site where
  reflect := along i c
  height x := c - 2 * x i
  twice x := by
    funext k
    by_cases h : k = i <;> simp [along,h]
  neg x := by simp [along]; omega
  plane x hx := by
    funext k
    by_cases h : k = i
    · subst k
      simp [along]
      omega
    · simp [along,h]

theorem along_step (i : Fin 4) (c : ℤ) (x : Site) (j : Fin 4) :
    along i c (x + step j) = along i c x + if i = j then -step j else step j := by
  funext k
  by_cases h : i = j
  · subst j
    by_cases g : k = i <;> simp [along,g,step]; omega
  · by_cases g : k = i <;> simp [along,h,g,step]

def axisPlane (i : Fin 4) (c : ℤ) : LatticeMirror where
  toMirror := axial i c
  bond x j := by
    change Forward (along i c x) (along i c (x+step j)) ∨
      Forward (along i c (x+step j)) (along i c x)
    rw [along_step]
    by_cases h : i = j
    · rw [if_pos h]
      exact Or.inr ⟨j,by simp⟩
    · rw [if_neg h]
      exact Or.inl ⟨j,rfl⟩
  side x j := by
    simp only [Mirror.Allowed, axial, Pi.add_apply]
    by_cases h : i = j
    · subst j
      rw [step_self]
      by_cases k : c = 2 * x i + 1
      · right; right
        funext l
        by_cases hl : l = i <;> simp [along,step,hl]; omega
      · omega
    · simp only [step,if_neg h]; omega

def diag (i j : Fin 4) (c : ℤ) (x : Site) : Site :=
  fun k => if k = i then x j + c else if k = j then x i - c else x k

def diagonal (i j : Fin 4) (h : i ≠ j) (c : ℤ) : Mirror Site where
  reflect := diag i j c
  height x := c - x i + x j
  twice x := by
    funext k
    by_cases hi : k = i
    · subst k; simp [diag,h.symm]
    by_cases hj : k = j
    · subst k; simp [diag,h.symm]
    simp [diag,hi,hj]
  neg x := by simp [diag,h.symm]
  plane x hx := by
    funext k
    by_cases hi : k = i
    · subst k; simp [diag]; omega
    by_cases hj : k = j
    · subst k; simp [diag,h.symm]; omega
    simp [diag,hi,hj]

theorem diag_step (i j : Fin 4) (h : i ≠ j) (c : ℤ) (x : Site) (k : Fin 4) :
    Forward (diag i j c x) (diag i j c (x + step k)) := by
  by_cases hk : k = i
  · subst k
    refine ⟨j,?_⟩
    funext l
    by_cases hi : l = i <;> by_cases hj : l = j <;>
      simp [diag,step,hi,hj,h,h.symm]; omega
  by_cases hl : k = j
  · subst k
    refine ⟨i,?_⟩
    funext l
    by_cases hi : l = i <;> by_cases hj : l = j <;>
      simp [diag,step,hi,hj,h,h.symm] <;> omega
  refine ⟨k,?_⟩
  funext l
  by_cases hi : l = i <;> by_cases hj : l = j <;>
    simp [diag,step,hi,hj,Ne.symm hk,Ne.symm hl]

def diagonalPlane (i j : Fin 4) (h : i ≠ j) (c : ℤ) : LatticeMirror where
  toMirror := diagonal i j h c
  bond x k := Or.inl (diag_step i j h c x k)
  side x k := by
    simp only [Mirror.Allowed, diagonal, Pi.add_apply, step]
    split_ifs <;> omega

end Plane
end
end IsingLattice
