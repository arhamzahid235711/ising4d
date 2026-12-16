import Ising4D.formal.SlidingSum

/-!
# Axial and diagonal second differences

The two positive self-forms are evaluated on the normal line. We
bound only their double telescoping sum, which avoids pointwise
claims about fourth differences at transverse offsets.
-/

namespace IsingLattice.Sliding

open Finset Filter
open scoped Classical Topology
noncomputable section

variable {β : ℝ} {r p k m : ℕ}

open Plane
variable {n t : ℤ} {i j : Fin 4} {x : Site}

theorem by_axis (hβ : 0 ≤ β) (x : Site) (i : Fin 4) (m : ℕ)
    (hx : (m:ℤ) ≤ x i) : G β x ≤ G β (axis m) := by
  have hr : (x i).natAbs ≤ maxRadius x := le_sup (f := fun k => (x k).natAbs) (mem_univ i)
  exact (mms_upper hβ x).trans (G_axis_antitone hβ (by omega))

theorem axis_normal (i : Fin 4) (t n : ℤ) :
    delta β (ray i (2*t)) (ray i (2*n)) =
      second (fun k => G β (ray i (2*k))) t n := by
  simp only [delta,second,ray_add,ray_sub,mul_add,mul_sub]

theorem diag_normal (i j : Fin 4) (t n : ℤ) :
    delta β (skew i j (2*t)) (skew i j n) =
      second (fun k => G β (skew i j k)) (2*t) n := by
  simp only [delta,second,skew_add,skew_sub]

theorem axis_local (hβ : 0 ≤ β) (ht : 0 ≤ t) (hn : t ≤ n)
    (hx : t ≤ x i - n) :
    2*|delta β (ray i (2*t)) x| ≤
      second (fun k => G β (ray i (2*k))) t n +
      second (fun k => G β (ray i (2*k))) t (x i-n) := by
  have hs := axis_side i n t 0 ht (by simpa)
  have hy := axis_side i n t ((axisPlane i (2*n)).reflect x) ht
    (by change along i _ x i + _ ≤ _; simp [along]; omega)
  have hb := mixed_origin (axis_positive i n hβ) (axis_reverses i n t)
    (axis_symm hβ i n) hs hy
  rwa [ray_double,axis_origin,axis_foot,axis_normal,axis_normal] at hb

theorem diag_local (hβ : 0 ≤ β) (h : i ≠ j) (ht : 0 ≤ t) (hn : 2*t ≤ n)
    (hx : 2*t ≤ x i - x j - n) :
    2*|delta β (skew i j (2*t)) x| ≤
      second (fun k => G β (skew i j k)) (2*t) n +
      second (fun k => G β (skew i j k)) (2*t) (x i-x j-n) := by
  have hs := diag_side i j h n t 0 ht (by simpa)
  have hy := diag_side i j h n t ((diagonalPlane i j h n).reflect x) ht
    (by change Plane.diag i j _ x i - Plane.diag i j _ x j + _ ≤ _
        simp [Plane.diag,h.symm]; omega)
  have hb := mixed_origin (diagonal_positive i j h n hβ) (diag_reverses i j h n t)
    (diag_symm hβ i j h n) hs hy
  rwa [skew_double,diag_origin,diag_foot,diag_normal,diag_normal] at hb

theorem axis_second (hβ : 0 ≤ β) (hp : 0 < p) (hr : 0 < r)
    (hx : 4*(p:ℤ)*r ≤ x i) :
    (p:ℝ)^2*|delta β (ray i (2*r)) x| ≤ 2*G β (axis (2*p*r)) := by
  refine plane_average (fun k => G β (ray i (2*k))) hp (by positivity) hx
    (fun _ => G_nonneg hβ _) ?_ (fun n hn hx => axis_local hβ (by positivity) hn hx)
  intro k hk
  apply by_axis hβ _ i
  simp only [ray,ite_true]
  push_cast
  linarith only [hk]

theorem diag_second (hβ : 0 ≤ β) (h : i ≠ j) (hp : 0 < p) (hr : 0 < r)
    (hx : 4*(p:ℤ)*(2*r) ≤ x i - x j) :
    (p:ℝ)^2*|delta β (skew i j (2*r)) x| ≤ 2*G β (axis (2*p*r)) := by
  refine plane_average (fun k => G β (skew i j k)) hp (by positivity) hx
    (fun _ => G_nonneg hβ _) ?_ (fun n hn hx => diag_local hβ h (by positivity) hn hx)
  intro k hk
  apply by_axis hβ _ i
  simp only [skew,Pi.sub_apply,ray,if_neg h,ite_true,sub_zero]
  push_cast
  linarith only [hk]

end
end IsingLattice.Sliding
