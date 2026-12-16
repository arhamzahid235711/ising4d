import Ising4D.formal.FoldIntersection
import Ising4D.formal.SlidingFirst

/-!
# The eight oriented faces of an integer box

Use signed coordinates for the depth below a face. The sign affects
the allowed half but does not change spin correlations.
-/

namespace IsingLattice.FoldCut
open IsingCurrent Finset
noncomputable section

abbrev Face := Fin 4 × Bool

def reverseSide (R : LatticeMirror) : LatticeMirror where
  reflect := R.reflect
  height x := -R.height x
  twice := R.twice
  neg x := by rw [R.neg]
  plane x h := R.plane x (neg_eq_zero.mp h)
  bond := R.bond
  side x j := by
    have h := R.side x j
    simp only [Mirror.Allowed] at *
    rcases h with h|h|h
    · right; left; omega
    · left; omega
    · exact Or.inr (Or.inr h)

def face (k : ℕ) (d : Face) : LatticeMirror :=
  if d.2 then Plane.axisPlane d.1 (2*(k:ℤ))
  else reverseSide (Plane.axisPlane d.1 (-2*(k:ℤ)))

def view (d : Face) (x : Site) := if d.2 then x else flipAxis d.1 x

def coord (d : Face) (x : Site) : ℤ := view d x d.1

variable {k n : ℕ} {x y : Site} {β : ℝ}

theorem face_height (k : ℕ) (d : Face) (x : Site) :
    (face k d).height x = 2 * ((k:ℤ) - coord d x) := by
  rcases d with ⟨i,b⟩
  cases b <;> simp [face,reverseSide,Plane.axisPlane,Plane.axial,coord,view,flipAxis] <;> omega

theorem face_separates (k : ℕ) (d : Face) : (face k d).Separates := by
  intro x i
  simp only [Mirror.Separated,face_height,coord,view]
  split <;> simp only [flipAxis,Equiv.coe_fn_mk,ite_true,Pi.add_apply,step] <;> split_ifs <;> omega

theorem face_inside (k : ℕ) (d : Face) (x : Site) (hx : x ∈ box k) :
    0 ≤ (face k d).height x := by
  rw [face_height]
  have h := mem_box.mp hx d.1
  simp only [coord,view]
  split <;> simp [flipAxis] <;> omega

theorem face_zero (hk : 1 ≤ k) (d : Face) : 0 < (face k d).height 0 := by
  rw [face_height]
  simpa [coord,view] using hk

theorem face_cover (k : ℕ) (x : Site) (hx : x ∈ box k)
    (h : ∀ d, (face k d).height x ≠ 0) : x ∈ box (k-1) := by
  refine mem_box.mpr fun i => ?_
  have hl := h (i,false)
  have hr := h (i,true)
  have hh := mem_box.mp hx i
  simp [face_height,coord,view,flipAxis] at hl hr
  omega

theorem G_view (hβ : 0 ≤ β) (d : Face) (x : Site) : G β (view d x) = G β x := by
  unfold view
  split
  · rfl
  · exact G_flip hβ _ _

theorem coord_near (d : Face) (h : l1 (y-x) = 1) :
    coord d y ≤ coord d x + 1 := by
  have hh := mem_box.mp (self_mem_box (y-x)) d.1
  rw [h,Pi.sub_apply] at hh
  simp only [coord,view]
  split <;> simp [flipAxis] <;> omega

theorem reflect_coord (d : Face) (k : ℕ) (x : Site) :
    coord d ((face k d).reflect x) = 2*(k:ℤ) - coord d x := by
  rcases d with ⟨i,b⟩
  cases b <;> simp [coord,view,face,Plane.axisPlane,Plane.axial,
    reverseSide,flipAxis,Plane.along]
  omega

theorem reflect_off (d : Face) (k : ℕ) (x : Site) {j : Fin 4} (hj : j ≠ d.1) :
    view d ((face k d).reflect x) j = view d x j := by
  unfold view face
  split <;> simp [Plane.axisPlane,Plane.axial,reverseSide,flipAxis,Plane.along,hj]

theorem reflect_radius (d : Face) (k : ℕ) (y : Site) :
    2*((k:ℤ)-coord d y) ≤ (maxRadius ((face k d).reflect y-y) : ℤ) := by
  have hh := mem_box.mp (maxRadius_le.mp (le_refl (maxRadius ((face k d).reflect y-y)))) d.1
  have hc := reflect_coord d k y
  rw [Pi.sub_apply] at hh
  by_cases h : d.2 = true <;> simp [coord,view,h,flipAxis] at hc ⊢ <;> omega

theorem reflect_upper (hβ : 0 ≤ β) (d : Face)
    (h : (n:ℤ) ≤ 2*((k:ℤ)-coord d y)) :
    G β ((face k d).reflect y-y) ≤ G β (axis n) := by
  exact (mms_upper hβ _).trans (G_axis_antitone hβ
    (by exact_mod_cast h.trans (reflect_radius d k y)))

end
end IsingLattice.FoldCut
