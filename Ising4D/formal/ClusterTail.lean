import Ising4D.formal.Pairing
import Ising4D.formal.ExponentialDecay

/-!
# Exponential tails for the component of a fixed vertex

Throughout this file the free susceptibility is finite at a fixed
temperature. The volume and the second set of sources are arbitrary.
No uniformity in the approach to the critical point is inferred.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent CurrentSwitch Finset
open scoped Classical

variable {β p : ℝ} {P : Finset Site} {A : Bits Site}

theorem expWeight_shift (hp : 0 ≤ p) (z u : Site) :
    expWeight p z ≤ expWeight p u * expWeight p (z-u) := by
  unfold expWeight
  rw [← Real.exp_add, ← mul_add]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hp
  have h := l1_add_le u (z-u)
  rw [add_sub_cancel] at h
  exact_mod_cast h

def weightedRows (β p : ℝ) (P : Finset Site) (a z : Site) : ℝ :=
  expWeight p z * sourceRows β P a z

theorem weightedRows_nonneg (hβ : 0 ≤ β) (p : ℝ) (P : Finset Site) (a z : Site) :
    0 ≤ weightedRows β p P a z :=
  mul_nonneg (Real.exp_pos _).le (sourceRows_nonneg hβ _ _ _)

theorem weightedRows_summable (hβ : 0 ≤ β) (hp : 0 ≤ p)
    (hs : Summable (fun z => expWeight p z * G β z)) (P : Finset Site) (a : Site) :
    Summable (weightedRows β p P a) := by
  unfold weightedRows sourceRows
  simp_rw [mul_sum]
  refine summable_sum fun u _ => ?_
  have ht : Summable (fun z => expWeight p (z-u) * G β (z-u)) :=
    hs.comp_injective sub_left_injective
  refine Summable.of_nonneg_of_le (fun z => mul_nonneg (Real.exp_pos _).le (G_nonneg hβ _))
    ?_ (ht.mul_left (expWeight p u))
  intro z
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (expWeight_shift hp z u) (G_nonneg hβ _)

theorem sourceRows_outside (hβ : 0 ≤ β) (hp : 0 ≤ p) (P : Finset Site) (a : Site)
    {r : ℕ} {z : Site} (hz : z ∉ box r) :
    sourceRows β P a z ≤ Real.exp (-p * r) * weightedRows β p P a z := by
  have hr : r < l1 z := by_contra fun hn => hz (box_mono (le_of_not_gt hn) (self_mem_box _))
  rw [weightedRows,← mul_assoc]
  refine le_mul_of_one_le_left (sourceRows_nonneg hβ P a z) ?_
  rw [expWeight,← Real.exp_add,neg_mul,neg_add_eq_sub]
  exact Real.one_le_exp_iff.mpr
    (sub_nonneg.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hr.le) hp))

/-- Explicit exponential bound shared by all finite ambient volumes.
A vertex outside the volume is an isolated singleton. -/
theorem finite_escape (hβ : 0 ≤ β) (hA : Supported A P) (hp : 0 ≤ p)
    (S : Finset Site) (B : Bits Site) (a : Site)
    (hs : Summable (weightedRows β p P a)) (r : ℕ) :
    eventMass (graph S) (fun _ => β) A B
        (fun N => ∃ z ∉ box r, Joined (graph S) N a z) ≤
      Real.exp (-p * r) * ∑' z, weightedRows β p P a z := by
  refine (eventMass_cover _ _ _ _ (fun _ => hβ) _ (fun z N => Joined (graph S) N a z)
    (insert a S \ box r) ?_).trans ?_
  · rintro n m _ _ ⟨z,hz,hj⟩
    have hc : ClosedFor (graph S) (n+m) (fun _ => False) (· ∈ insert a S) := by
      intro e _ _
      obtain ⟨⟨hl,hr⟩,_⟩ := mem_bonds.mp e.property
      exact iff_of_true (mem_insert_of_mem hl) (mem_insert_of_mem hr)
    have hm := (hj _ hc).mp (mem_insert_self _ _)
    exact ⟨z,mem_sdiff.mpr ⟨hm,hz⟩,hj⟩
  · refine (sum_le_sum fun z hz => (finite_join_sourceRows hβ hA S B a z).trans
      (sourceRows_outside hβ hp P a (mem_sdiff.mp hz).2)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun z _ =>
      weightedRows_nonneg hβ p P a z)) (Real.exp_pos _).le

theorem finite_escape_exponential (hβ : 0 ≤ β) (hs : Summable (G β)) (hA : Supported A P)
    (a : Site) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧ ∀ (S : Finset Site) (B : Bits Site) (r : ℕ),
    eventMass (graph S) (fun _ => β) A B
        (fun N => ∃ z ∉ box r, Joined (graph S) N a z) ≤ Real.exp (-p * r) * C := by
  obtain ⟨p,hp,ht⟩ := G_exponential hβ hs
  have hw := weightedRows_summable hβ hp.le ht P a
  refine ⟨p,1 + ∑' z, weightedRows β p P a z, hp,add_pos_of_pos_of_nonneg one_pos
    (tsum_nonneg (weightedRows_nonneg hβ p P a)),fun S B r => ?_⟩
  exact (finite_escape hβ hA hp.le S B a hw r).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (Real.exp_pos _).le)

end
end IsingLattice
