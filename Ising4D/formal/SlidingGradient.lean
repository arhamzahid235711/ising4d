import Ising4D.formal.SlidingUnit

/-!
# Spatial gradient for all small lattice displacements

Follow a shortest path in the displacement box. Both endpoints of
every edge stay at a comparable distance from the origin. The radius
in the final statement is the original observation radius.
-/

namespace IsingLattice.Sliding

open Finset Filter
open scoped Classical Topology
noncomputable section

variable {β : ℝ} {r p k m : ℕ}

variable {x y z : Site}

theorem inward_flip (hβ : 0 ≤ β) (hc : β ≤ betaC) (x : Site) (i : Fin 4)
    (hx : x i < 0) :
    |G β (x+step i)-G β x| * (1+(maxRadius (x+step i):ℝ))^3 ≤ unitCost := by
  have hz : 0 ≤ (-(x+step i)) i := by simp; omega
  have he : maxRadius (-(x+step i)) = maxRadius (x+step i) := by simp only [maxRadius,Pi.neg_apply,Int.natAbs_neg]
  have ht := step_bound hβ hc _ i hz
  rw [show -(x+step i)+step i = -x by abel,G_neg hβ,G_neg hβ,he,abs_sub_comm] at ht
  exact ht

theorem edge (hβ : 0 ≤ β) (hc : β ≤ betaC) (h : Forward x y)
    (hx : maxRadius z ≤ 2*maxRadius x) (hy : maxRadius z ≤ 2*maxRadius y) :
    |G β y-G β x| * (1+(maxRadius z:ℝ))^3 ≤ 8*unitCost := by
  obtain ⟨i,rfl⟩ := h
  have consume (m : ℕ) (hm : maxRadius z ≤ 2*m)
      (ht : |G β (x+step i)-G β x| * (1+(m:ℝ))^3 ≤ unitCost) :
      |G β (x+step i)-G β x| * (1+(maxRadius z:ℝ))^3 ≤ 8*unitCost := by
    have h₁ : (maxRadius z:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast hm
    have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ 1+(maxRadius z:ℝ))
      (show 1+(maxRadius z:ℝ) ≤ 2*(1+(m:ℝ)) by linarith) 3
    linarith only [ht,mul_le_mul_of_nonneg_left h₂ (abs_nonneg (G β (x+step i)-G β x))]
  rcases le_or_gt 0 (x i) with h|h
  · exact consume _ hx (step_bound hβ hc x i h)
  · exact consume _ hy (inward_flip hβ hc x i h)

theorem retreat (x : Site) (hx : x ≠ 0) :
    ∃ y : Site, maxRadius y ≤ maxRadius x ∧ l1 y + 1 = l1 x ∧
      (Forward x y ∨ Forward y x) := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  let y := if 0 < x i then x-step i else x+step i
  have he (j : Fin 4) : (y j).natAbs + (if j = i then 1 else 0) = (x j).natAbs := by
    by_cases h : j = i
    · subst j
      unfold y
      split <;> simp <;> omega
    · unfold y
      split <;> simp [step,h]
  refine ⟨y,?_,?_,?_⟩
  · apply Finset.sup_le_iff.mpr
    intro j _
    have hm : (x j).natAbs ≤ maxRadius x :=
      le_sup (f := fun k => (x k).natAbs) (mem_univ j)
    exact (Nat.le_add_right _ _).trans ((he j).le.trans hm)
  · have hs := sum_congr (s₁ := (univ : Finset (Fin 4))) rfl (fun j _ => he j)
    simpa [l1,sum_add_distrib] using hs
  · unfold y
    split
    · exact Or.inr ⟨i,(sub_add_cancel x (step i)).symm⟩
    · exact Or.inl ⟨i,rfl⟩

theorem radial_room (hx : 4*maxRadius x ≤ maxRadius z) :
    maxRadius z ≤ 2*maxRadius (z-x) := by
  have hu := maxRadius_add_le (z-x) x
  rw [sub_add_cancel] at hu
  omega

theorem path_bound (hβ : 0 ≤ β) (hc : β ≤ betaC) (hx : 4*maxRadius x ≤ maxRadius z) :
    |G β (z-x)-G β z| * (1+(maxRadius z:ℝ))^3 ≤ (l1 x:ℝ)*(8*unitCost) := by
  induction x using WellFounded.induction (measure l1).wf with
  | h x ih =>
    by_cases h : x = 0
    · simp [h,l1]
    obtain ⟨y,hy,he,ht⟩ := retreat x h
    have hy' : 4*maxRadius y ≤ maxRadius z := by omega
    have hs := ih y (show l1 y < l1 x by omega) hy'
    have hu : |G β (z-x)-G β (z-y)| * (1+(maxRadius z:ℝ))^3 ≤ 8*unitCost := by
      rcases ht with ⟨i,hi⟩|⟨i,hi⟩
      · exact edge hβ hc (show Forward (z-y) (z-x) from ⟨i,by rw [hi]; abel⟩)
          (radial_room hy') (radial_room hx)
      · rw [abs_sub_comm]
        exact edge hβ hc (show Forward (z-x) (z-y) from ⟨i,by rw [hi]; abel⟩)
          (radial_room hx) (radial_room hy')
    refine (mul_le_mul_of_nonneg_right (abs_sub_le _ (G β (z-y)) _) (by positivity)).trans ?_
    rw [← he,Nat.cast_add,Nat.cast_one]
    linarith only [hu,hs]

/-- Uniform, with constants quantified before temperature, position and shift. -/
theorem gradient :
    ∃ C : ℝ, 0 < C ∧ ∀ γ ∈ Set.Icc 0 betaC, ∀ z x : Site,
      4*maxRadius x ≤ maxRadius z →
      |G γ (z-x)-G γ z| * (1+(maxRadius z:ℝ))^3 ≤ C * maxRadius x := by
  have hp := unitCost_pos
  refine ⟨32*unitCost,by positivity,?_⟩
  intro γ hγ z x hx
  have hu := l1_le_of_mem_box (maxRadius_le.mp (le_refl (maxRadius x)))
  have ht : (l1 x:ℝ) ≤ 4*(maxRadius x:ℝ) := by exact_mod_cast hu
  linarith only [path_bound hγ.1 hγ.2 hx,mul_le_mul_of_nonneg_right ht hp.le]

end
end IsingLattice.Sliding
