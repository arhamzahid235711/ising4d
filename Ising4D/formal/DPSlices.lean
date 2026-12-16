import Ising4D.formal.DPDrop
import Ising4D.formal.PlaneMass

/-!
# Counting directions and slices

A row has at most eight directed bonds. At a fixed signed height the
transverse volume is at most (8n+1)^3, even when only part of the
slice contributes to the exit.
-/

namespace IsingLattice.FoldCut
open Finset Spectral
open scoped Classical
noncomputable section

variable {β : ℝ} {n : ℕ}

theorem out_degree (B : Finset Site) (x : Site) :
    ((arcs B).filter (fun e => e.1 = x)).card ≤ 8 := by
  let E := fun d : Face => (x,if d.2 then x+step d.1 else x-step d.1)
  have h : (arcs B).filter (fun e => e.1 = x) ⊆ univ.image E := by
    rintro ⟨a,b⟩ he
    obtain ⟨ha,hx⟩ := mem_filter.mp he
    change a = x at hx
    subst a
    rcases (nearest x b).mp (mem_arcs.mp ha).2 with ⟨i,rfl⟩|⟨i,hi⟩
    · exact mem_image.mpr ⟨(i,true),mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨(i,false),mem_univ _,Prod.ext rfl (sub_eq_iff_eq_add.mpr hi)⟩
  exact (card_le_card h).trans (card_image_le.trans (by simp [Face]))

theorem arc_bound (B : Finset Site) (f : Site → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ e ∈ arcs B, f e.1) ≤ 8 * ∑ x ∈ B, f x := by
  have hm (e) (he : e ∈ arcs B) : e.1 ∈ B := (mem_arcs.mp he).1.1
  rw [← sum_fiberwise_of_maps_to' hm f,mul_sum]
  apply sum_le_sum
  intro x _
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast out_degree B x) (hf x)

theorem signed_card (d : Face) (n t : ℕ) :
    ((box (4*n)).filter (fun x => 4*(n:ℤ)-coord d x = (t:ℤ)+1)).card ≤
      (2*(4*n)+1)^3 := by
  rw [← slice_card d.1]
  let z := fun x : Site => fun j : Fin 4 => if j = d.1 then (0:ℤ) else x j
  refine card_le_card_of_injOn z ?_ ?_
  · intro x hx
    refine mem_filter.mpr ⟨mem_box.mpr fun j => ?_,by simp [z]⟩
    have hh := mem_box.mp (mem_filter.mp hx).1 j
    unfold z
    split <;> omega
  · intro x hx y hy he
    have h := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    ext j
    by_cases hj : j = d.1
    · subst j
      by_cases b : d.2 = true <;> simpa [coord,view,b,flipAxis] using h
    · simpa only [z,if_neg hj] using congrFun he j

theorem signed_budget (hβ : 0 ≤ β) (hn : 1 ≤ n) (d : Face) :
    (∑ x ∈ box (4*n), sliceBudget d β n x) ≤
      729 * (n:ℝ)^3 * ∑ t ∈ range (4*n+1), ((t:ℝ)+2) * G β (axis t) := by
  unfold sliceBudget
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro t _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) (G_nonneg hβ _))
  have hm : (2*(4*n)+1)^3 ≤ 729*n^3 := by
    calc
      _ ≤ (9*n)^3 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by ring
  exact_mod_cast (signed_card d n t).trans hm

theorem price_bound (hβ : 0 ≤ β) (hn : 1 ≤ n) (d : Face) :
    price (face (4*n) d) β (box (4*n)) ≤ 87480 * G β (axis n) * dpDen β n := by
  have hnp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hg := G_nonneg hβ (axis n)
  have hs : 0 ≤ spinSum β (4*n) := sum_nonneg fun _ _ => G_nonneg hβ _
  let f := fun x : Site => (n:ℝ)*G β x + 15 * sliceBudget d β n x
  have hf (x) : 0 ≤ f x := add_nonneg (mul_nonneg hnp.le (G_nonneg hβ _))
    (mul_nonneg (by norm_num) (slice_nonneg hβ _ _ _))
  apply le_of_mul_le_mul_left _ hnp
  calc
    _ ≤ ∑ e ∈ arcs (box (4*n)), G β (axis n) * f e.1 := by
      rw [price,mul_sum]
      exact sum_le_sum fun e he => face_term hβ hn d (mem_arcs.mp he).1.1 (mem_arcs.mp he).2
    _ ≤ G β (axis n) * (8 * ∑ x ∈ box (4*n), f x) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (arc_bound _ f hf) hg
    _ ≤ _ := by
      dsimp only [f]
      rw [sum_add_distrib,← mul_sum,← mul_sum,dpDen]
      unfold spinSum at *
      linarith only [mul_le_mul_of_nonneg_left (signed_budget hβ hn d) hg,
        mul_nonneg hg (mul_nonneg hnp.le hs)]

end
end IsingLattice.FoldCut
