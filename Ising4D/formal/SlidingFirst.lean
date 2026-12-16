import Ising4D.formal.SlidingDiff

/-!
# Axial first difference from the estimate on signed pairs

Use even displacements from the initial vertex, starting the
second-difference estimates two units to its right. This leaves
the whole sharp axial comparison valid even at odd coordinates.
-/

namespace IsingLattice.Sliding

open Finset Filter
open scoped Classical Topology
noncomputable section

variable {β : ℝ} {r p k m : ℕ}

private theorem first_from_second {f : ℕ → ℝ} {B : ℝ} (hp : 0 < p) (hB : 0 ≤ B)
    (h₀ : f 0 ≤ B) (h₁ : 0 ≤ f p)
    (hd : ∀ j : ℕ, (p:ℝ)^2*(f (j+2)+f j-2*f (j+1)) ≤ 2*B) :
    (p:ℝ)*(f 0-f 1) ≤ 3*B := by
  have hx (j : ℕ) : (p:ℝ)^2*(f 0-f 1) ≤
      (p:ℝ)^2*(f j-f (j+1)) + (j:ℝ)*(2*B) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ]
      linarith only [ih,hd j]
  have hu : (∑ _ ∈ range p, (p:ℝ)^2*(f 0-f 1)) ≤
      ∑ j ∈ range p, ((p:ℝ)^2*(f j-f (j+1)) + (p:ℝ)*(2*B)) := by
    refine sum_le_sum fun j hj => (hx j).trans (add_le_add_left ?_ _)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hj).le) (by positivity)
  have ht : (∑ j ∈ range p, (f j-f (j+1))) = f 0-f p := by
    rw [← neg_sub (f p) (f 0),← sum_range_sub f,← sum_neg_distrib]
    simp only [neg_sub]
  rw [sum_add_distrib,sum_const,sum_const,← mul_sum,ht,card_range,nsmul_eq_mul,nsmul_eq_mul] at hu
  apply (mul_le_mul_left (show 0 < (p:ℝ)^2 by positivity)).mp
  linarith only [hu,mul_le_mul_of_nonneg_left h₀ (sq_nonneg (p:ℝ)),
    mul_nonneg (sq_nonneg (p:ℝ)) h₁]

def along (β : ℝ) (x : Site) (i : Fin 4) (j : ℕ) := G β (x+ray i (2*j))

theorem along_second (hβ : 0 ≤ β) (x : Site) (i : Fin 4) (hp : 0 < p)
    (hx : 4*(p:ℤ) ≤ x i+2) (j : ℕ) :
    (p:ℝ)^2*(along β x i (j+2) + along β x i j - 2*along β x i (j+1)) ≤
      2*G β (axis (2*p)) := by
  let y := x+ray i (2*↑(j+1))
  have hy : 4*(p:ℤ)*↑(1:ℕ) ≤ y i := by
    simp [y,ray]
    omega
  have h := axis_second hβ hp (show 0 < 1 by omega) hy
  rw [mul_one] at h
  have ht := (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans h
  unfold delta y at ht
  rw [add_assoc x,add_sub_assoc x,ray_add,ray_sub,
    show 2*↑(j+1)+2*(↑(1:ℕ):ℤ) = 2*↑(j+2) by push_cast; ring,
    show 2*↑(j+1)-2*(↑(1:ℕ):ℤ) = 2*j by push_cast; ring] at ht
  exact ht

theorem axial_drop (hβ : 0 ≤ β) (x : Site) (i : Fin 4) {m : ℕ} (hm : 0 < m)
    (hx : x i = (m:ℤ)) :
    (m:ℝ)*(G β x-G β (x+step i)) ≤ 15*G β (axis (m/2)) := by
  have hn : 0 ≤ x i := by omega
  have h₁ : G β (x+step i) ≤ G β x := by
    apply G_single_coordinate hβ _ _ i hn (by simp)
    intro j hj
    simp [step,hj]
  have h₂ : along β x i 1 ≤ G β (x+step i) := by
    apply G_single_coordinate hβ _ _ i (by simp; omega) (by simp [ray])
    intro j hj
    simp [step,ray,hj]
  by_cases hm' : m = 1
  · have h₀ := by_axis hβ x i (m/2) (by omega)
    rw [hm'] at h₀ ⊢
    rw [Nat.cast_one,one_mul]
    linarith only [h₀,G_nonneg hβ x,G_nonneg hβ (x+step i)]
  let p := (m+2)/4
  have hp : 0 < p := by unfold p; omega
  have hx' : 4*(p:ℤ) ≤ x i+2 := by unfold p; omega
  have h₀ : along β x i 0 ≤ G β (axis (2*p)) := by
    simp only [along,Nat.cast_zero,mul_zero,ray_zero,add_zero]
    exact by_axis hβ _ i _ (by unfold p; omega)
  have ht := first_from_second hp (G_nonneg hβ _) h₀ (G_nonneg hβ _)
    (along_second hβ x i hp hx')
  simp only [show along β x i 0 = G β x by simp [along,ray_zero]] at ht
  have hmp : (m:ℝ) ≤ 5*p := by
    exact_mod_cast show m ≤ 5*p by unfold p; omega
  have hc := G_axis_antitone hβ (show m/2 ≤ 2*p by unfold p; omega)
  linarith only [ht,hc,mul_le_mul_of_nonneg_right hmp (sub_nonneg.mpr h₁),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg p : (0:ℝ) ≤ p)]

end
end IsingLattice.Sliding
