import Ising4D.formal.DPFace

/-!
# A tangentially uniform bound on the reflected difference

Keep the axial spin factor at radius n. For a site at signed height
at least 2n the entire segment to its image stays above that cutoff.
The loss grows only linearly in the distance to the face.
-/

namespace IsingLattice.FoldCut
open IsingCurrent Finset Sliding
noncomputable section

variable {n k : ℕ} {x y : Site} {β : ℝ}

theorem step_drop (hβ : 0 ≤ β) (hn : 1 ≤ n) (i : Fin 4) (hx : 2*(n:ℤ) ≤ x i) :
    2*(n:ℝ) * (G β x-G β (x+step i)) ≤ 15*G β (axis n) := by
  let m := (x i).toNat
  have he : x i = (m:ℤ) := by unfold m; omega
  have hm : 2*n ≤ m := by omega
  have hg : G β (x+step i) ≤ G β x := by
    apply G_single_coordinate hβ _ _ i (by omega) (by simp)
    intro j hj
    simp [step,hj]
  have hle : 2*(n:ℝ) ≤ m := by exact_mod_cast hm
  exact (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hg)).trans
    ((axial_drop hβ x i (by omega) he).trans
      (mul_le_mul_of_nonneg_left (G_axis_antitone hβ (show n ≤ m/2 by omega)) (by norm_num)))

theorem ray_drop (hβ : 0 ≤ β) (hn : 1 ≤ n) (i : Fin 4) (hx : 2*(n:ℤ) ≤ x i) (l : ℕ) :
    2*(n:ℝ) * (G β x-G β (x+ray i l)) ≤ l*(15*G β (axis n)) := by
  induction l with
  | zero => simp [ray_zero]
  | succ l ih =>
    have hh := step_drop (x := x+ray i l) hβ hn i (by simp [ray]; omega)
    rw [Nat.cast_succ,←ray_add,←add_assoc,show ray i 1 = step i from rfl,Nat.cast_succ]
    linarith only [ih,hh]

theorem reflected_drop (hβ : 0 ≤ β) (hn : 1 ≤ n) (d : Face)
    (hx : 2*(n:ℤ) ≤ coord d x) (hk : (4*(n:ℤ)) - coord d x = (k:ℤ)) :
    (n:ℝ) * (G β x-G β ((face (4*n) d).reflect x)) ≤ 15*k*G β (axis n) := by
  have h := ray_drop (x := view d x) hβ hn d.1 hx (2*k)
  have he : view d x + ray d.1 ((2*k:ℕ):ℤ) = view d ((face (4*n) d).reflect x) := by
    ext j
    rw [Pi.add_apply]
    by_cases hj : j = d.1
    · rw [hj]
      change coord d x + _ = coord d _
      rw [reflect_coord]
      simp only [ray,ite_true]
      omega
    · rw [reflect_off d _ _ hj]
      simp [ray,hj]
  rw [he,G_view hβ,G_view hβ] at h
  push_cast at h
  linarith only [h]

def sliceBudget (d : Face) (β : ℝ) (n : ℕ) (x : Site) :=
  ∑ k ∈ range (4*n+1), if 4*(n:ℤ)-coord d x = (k:ℤ)+1 then
    ((k:ℝ)+2)*G β (axis k) else 0

theorem slice_nonneg (hβ : 0 ≤ β) (d : Face) (n : ℕ) (x : Site) :
    0 ≤ sliceBudget d β n x := by
  refine sum_nonneg fun k _ => ?_
  split
  · exact mul_nonneg (by positivity) (G_nonneg hβ _)
  · exact le_rfl

theorem face_term (hβ : 0 ≤ β) (hn : 1 ≤ n) (d : Face) (hx : x ∈ box (4*n))
    (he : l1 (y-x) = 1) :
    (n:ℝ) * reflected (face (4*n) d) β x y ≤
      G β (axis n) * ((n:ℝ)*G β x + 15 * sliceBudget d β n x) := by
  have hg := G_nonneg hβ (axis n)
  have hs := face_inside _ d x hx
  have hy := coord_near d he
  rw [face_height] at hs
  rw [reflected,← mul_assoc,mul_add]
  rcases le_or_gt (coord d x) (2*(n:ℤ)) with hf|hf
  · have hb := reflect_upper (y := y) (k := 4*n) (n := n) hβ d (by omega)
    apply le_add_of_le_of_nonneg _ (mul_nonneg hg
      (mul_nonneg (by norm_num) (slice_nonneg hβ _ _ _)))
    rw [mul_comm (G β (axis n))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_self _ (G_nonneg hβ _))
      (by positivity)) hb (G_nonneg hβ _) (mul_nonneg (by positivity) (G_nonneg hβ _))
  · apply le_add_of_nonneg_of_le (mul_nonneg hg (mul_nonneg (by positivity) (G_nonneg hβ _)))
    by_cases hz : 4*(n:ℤ)-coord d x = 0
    · rw [(face (4*n) d).plane x (by rw [face_height]; omega),sub_self,mul_zero,zero_mul]
      exact mul_nonneg hg (mul_nonneg (by norm_num) (slice_nonneg hβ _ _ _))
    let t := (4*(n:ℤ) - coord d x - 1).toNat
    have ht : 4*(n:ℤ)-coord d x = (t:ℤ)+1 := by unfold t; omega
    have hm : t ∈ range (4*n+1) := mem_range.mpr (by omega)
    have hw : ((t:ℝ)+2)*G β (axis t) ≤ sliceBudget d β n x := by
      unfold sliceBudget
      apply le_trans _ (single_le_sum (f := fun k : ℕ =>
        if 4*(n:ℤ)-coord d x = (k:ℤ)+1 then ((k:ℝ)+2)*G β (axis k) else 0) ?_ hm)
      · simp only [if_pos ht,le_refl]
      intro k _
      dsimp only
      split
      · exact mul_nonneg (by positivity) (G_nonneg hβ _)
      · exact le_rfl
    have h₁ := reflected_drop (k := t+1) hβ hn d hf.le (by omega)
    have h₂ := reflect_upper (y := y) (k := 4*n) (n := t) hβ d (by omega)
    apply (mul_le_mul h₁ h₂ (G_nonneg hβ _) (mul_nonneg (by positivity) hg)).trans
    rw [Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_left hw hg,
      mul_nonneg hg (G_nonneg hβ (axis t))]

end
end IsingLattice.FoldCut
