import Ising4D.formal.SpinOrder
import Ising4D.formal.SpinBounds

/-!
# The Messager–Miracle-Solé bounds for the actual free spin law

In the positive orthant, reflect across z₀−zⱼ=x₀ to move all of
the j-th coordinate onto the first axis. Each step preserves the
taxicab distance and can only decrease the correlation. The only
lattice input is the finite free graph constructed from unit steps.
-/

namespace IsingLattice
noncomputable section
open Finset

variable {β : ℝ}

theorem G_diagonal (hβ : 0 ≤ β) (x : Site) (i j : Fin 4) (hij : i ≠ j)
    (c : ℤ) (hc : 0 ≤ c) (hx : x i - x j ≤ c) :
    G β (Plane.diag i j c x) ≤ G β x :=
  (Plane.diagonalPlane i j hij c).origin hβ
    (by change 0 ≤ c - 0 + 0; omega)
    (y := x) (by change 0 ≤ c - x i + x j; omega)

theorem fold_axis_step (hβ : 0 ≤ β) (x : Site) (hx : ∀ i, 0 ≤ x i)
    (j : Fin 4) (hj : j ≠ 0) :
    ∃ y : Site, (∀ i, 0 ≤ y i) ∧ l1 y = l1 x ∧ G β y ≤ G β x ∧ y j = 0 ∧
      ∀ k, k ≠ 0 → k ≠ j → y k = x k := by
  let y := Plane.diag 0 j (x 0) x
  have h₀ : y 0 = x j + x 0 := by simp [y,Plane.diag]
  have h₁ : y j = 0 := by simp [y,Plane.diag,hj]
  have h₂ (k : Fin 4) (hk : k ≠ 0) (hj' : k ≠ j) : y k = x k := by
    simp [y,Plane.diag,hk,hj']
  refine ⟨y,?_,?_,G_diagonal hβ x 0 j hj.symm _ (hx 0) (sub_le_self _ (hx j)),h₁,h₂⟩
  · intro i
    by_cases hi : i = 0
    · rw [hi,h₀]; exact add_nonneg (hx j) (hx 0)
    by_cases hi' : i = j
    · rw [hi',h₁]
    rw [h₂ i hi hi']
    exact hx i
  · have ht : ∑ i, ((y i).natAbs + if i = j then (x j).natAbs else 0) =
        ∑ i, ((x i).natAbs + if i = 0 then (x j).natAbs else 0) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i = 0
      · subst i
        rw [h₀,if_neg hj.symm,if_pos rfl]
        have := hx j
        have := hx 0
        omega
      by_cases hi' : i = j
      · subst i; simp [h₁,hj]
      simp [h₂ i hi hi',hi,hi']
    simpa [sum_add_distrib, l1] using ht

theorem fold_axis (hβ : 0 ≤ β) (x : Site) (hx : ∀ i, 0 ≤ x i) (S : Finset (Fin 4)) :
    ∃ y : Site, (∀ i, 0 ≤ y i) ∧ l1 y = l1 x ∧ G β y ≤ G β x ∧
      ∀ j ∈ S, j ≠ 0 → y j = 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨x,hx,rfl,le_rfl,by simp⟩
  | @insert j S hj ih =>
    obtain ⟨z,hz,hl,hg,he⟩ := ih
    by_cases h : j = 0
    · refine ⟨z,hz,hl,hg,fun k hk hk₀ => he k ?_ hk₀⟩
      exact (mem_insert.mp hk).resolve_left (by simpa [h])
    obtain ⟨y,hy,hl',hg',hj',h'⟩ := fold_axis_step hβ z hz j h
    refine ⟨y,hy,hl'.trans hl,hg'.trans hg,?_⟩
    intro k hk hk₀
    rcases mem_insert.mp hk with rfl|hk
    · exact hj'
    · exact (h' k hk₀ (fun e => hj (e ▸ hk))).trans (he k hk hk₀)

theorem mms_lower (hβ : 0 ≤ β) : AxialLower (G β) := by
  intro x r hr
  refine ⟨G_nonneg hβ _, (G_axis_antitone hβ hr).trans ?_⟩
  obtain ⟨y,hy,hl,hg,he⟩ :=
    fold_axis hβ (fun i => |x i|) (fun i => abs_nonneg _) univ
  have hs : l1 (fun i => |x i|) = l1 x := by
    refine sum_congr rfl fun i _ => ?_
    change (|x i|).natAbs = (x i).natAbs
    rcases le_total 0 (x i) with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,Int.natAbs_neg]
  have hl' : l1 y = (y 0).natAbs := by
    apply sum_eq_single_of_mem 0 (mem_univ _)
    intro i hi h
    simp [he i hi h]
  have h₀ : y 0 = l1 x := by
    have := hy 0
    omega
  have hy' : axis (l1 x) = y := by
    funext i
    by_cases h : i = 0
    · subst i; simp [axis,h₀]
    simp [axis,h,he i (mem_univ _) h]
  change G β (axis (l1 x)) ≤ G β x
  rw [hy',← G_absSite hβ x]
  exact hg

theorem mms (hβ : 0 ≤ β) (x : Site) :
    G β (axis (l1 x)) ≤ G β x ∧ G β x ≤ G β (axis (maxRadius x)) :=
  ⟨(mms_lower hβ x _ le_rfl).2,mms_upper hβ x⟩

theorem near_upper : NearUpper := fun _ h =>
  mms_upper ((half_pos critical_point_bounds.1).le.trans h.1)

theorem near_axial : NearAxial := fun _ h =>
  mms_lower ((half_pos critical_point_bounds.1).le.trans h.1)

theorem DP13.envelope_of_ir {A b : ℝ} {n₀ : ℕ} (hd : DP13 n₀ b) (h₀ : 1 ≤ n₀)
    (hb : 0 < b) (hIR : InfraredMajorant betaC A) :
    ∃ C : ℝ, SharpEnvelope betaC C 2 (Real.log 2) :=
  hd.envelope h₀ hb near_upper near_axial hIR

end
end IsingLattice
