import Ising4D.formal.SlidingDiff

/-!
# A transverse displacement estimate

By sign symmetry it suffices to use one axial and one diagonal
difference in the polarization identity. Both have large longitudinal
projection even though the displacement being estimated is transverse.
-/

namespace IsingLattice.Sliding

open Finset Filter
open scoped Classical Topology
noncomputable section

variable {β : ℝ} {r p k m : ℕ}

variable {x : Site} {i j : Fin 4}

theorem ray_even (hβ : 0 ≤ β) (hx : x i = 0) (t : ℤ) :
    G β (x+ray i t) = G β (x-ray i t) := by
  rw [← G_flip hβ i (x+ray i t)]
  congr 1
  funext j
  by_cases h : j = i <;> simp [flipAxis,ray,h,hx]

theorem transverse_identity (hβ : 0 ≤ β) (h : i ≠ j) (hx : x j = 0) (t : ℤ) :
    2*(G β x - G β (x+ray j t)) =
      delta β (ray i t) (x+ray j t) - delta β (skew i j t) x := by
  have hs := ray_even (i := j) hβ (x := x+ray i t) (by simp [ray,h.symm,hx]) t
  rw [delta,delta,skew,show x+ray j t+ray i t = x+ray i t+ray j t by abel,
    show x+ray j t-ray i t = x-(ray i t-ray j t) by abel,hs,
    show x+ray i t-ray j t = x+(ray i t-ray j t) by abel]
  ring

theorem transverse_at (hβ : 0 ≤ β) (hp : 0 < p) (hr : 0 < r) (hx : x j = 0)
    (h : i ≠ j) (ht : 16*(p:ℤ)*r ≤ x i) :
    (p:ℝ)^2*(G β x - G β (x+ray j (4*r))) ≤ 2*G β (axis (4*p*r)) := by
  have hr' : 0 < 2*r := by omega
  have hh : 4*(p:ℤ)*(↑(2*r)) ≤ (x+ray j (4*r)) i := by
    simp only [Pi.add_apply,ray,if_neg h,add_zero]
    push_cast
    linarith only [ht,mul_nonneg (Int.natCast_nonneg p) (Int.natCast_nonneg r)]
  have hk : 4*(p:ℤ)*(2*↑(2*r)) ≤ x i-x j := by
    push_cast
    linarith only [ht,hx]
  have h₁ := axis_second hβ hp hr' hh
  have h₂ := diag_second hβ h hp hr' hk
  rw [show (2:ℤ)*↑(2*r) = 4*r by push_cast; ring,
    show 2*p*(2*r) = 4*p*r by ring] at h₁ h₂
  have h₃ := transverse_identity hβ h hx (4*r)
  have h₄ := (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans h₁
  have h₅ := (mul_le_mul_of_nonneg_left (neg_le_abs _) (sq_nonneg _)).trans h₂
  linarith only [h₄,h₅,congrArg (fun y : ℝ => (p:ℝ)^2*y) h₃]

theorem axis_absolute (hβ : 0 ≤ β) (hx : x 0 = 0) (n : ℕ) :
    G β ((fun i => |x i|)+axis n) = G β (x+axis n) := by
  rw [← G_absSite hβ (x+axis n)]
  congr 1
  funext i
  by_cases hi : i = 0 <;> simp [axis,hi,hx]

theorem transverse (hβ : 0 ≤ β) (hp : 0 < p) (hr : 0 < r) (hx : x 0 = 0)
    (ht : 16*p*r ≤ maxRadius x) :
    (p:ℝ)^2*(G β x-G β (x+axis (4*r))) ≤ 2*G β (axis (4*p*r)) := by
  obtain ⟨i,_,hi⟩ := univ.exists_mem_eq_sup univ_nonempty (fun i => (x i).natAbs)
  change maxRadius x = (x i).natAbs at hi
  have hj : i ≠ 0 := by
    intro hu
    rw [hu,hx,Int.natAbs_zero] at hi
    have : 0 < 16*p*r := by positivity
    omega
  have hk : 16*(p:ℤ)*r ≤ |x i| := by
    rw [hi] at ht
    simpa using (show (↑(16*p*r):ℤ) ≤ ↑((x i).natAbs) by exact_mod_cast ht)
  have hs := transverse_at (x := fun j => |x j|) hβ hp hr (by simp [hx]) hj hk
  rw [show (4:ℤ)*r = ↑(4*r) by push_cast; rfl,ray_axis,axis_absolute hβ hx,G_absSite hβ] at hs
  exact hs

def drop (β : ℝ) (r : ℕ) (x : Site) : ℝ :=
  G β (x+axis (2*r)) - G β (x+axis (4*r))

theorem drop_nonneg (hβ : 0 ≤ β) (hx : x 0 = 0) (r : ℕ) : 0 ≤ drop β r x := by
  apply sub_nonneg.mpr
  apply G_order hβ
  intro i
  by_cases hi : i = 0 <;> simp [axis,hi,hx]
  omega

theorem drop_le (hβ : 0 ≤ β) (hp : 0 < p) (hr : 0 < r) (hx : x 0 = 0)
    (ht : 16*p*r ≤ maxRadius x) :
    (p:ℝ)^2*drop β r x ≤ 2*G β (axis (4*p*r)) := by
  have hs : G β (x+axis (2*r)) ≤ G β x := by
    apply G_order hβ
    intro i
    by_cases hi : i = 0 <;> simp [axis,hi,hx]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hs _) (sq_nonneg _)).trans
    (transverse hβ hp hr hx ht)

end
end IsingLattice.Sliding
