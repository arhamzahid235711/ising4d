import Ising4D.formal.NeutralCost

/-!
# A vertex form of the weak-collar bound

The second current is sourceless and may have arbitrary couplings
outside the local path test. A marked vertex in a separating section
can be switched with the root using common bonds only. For a softened
window we choose the second graph softened everywhere and dominate the
continuation by the original correlation.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset
open scoped Classical

variable {E V : Type*} [Fintype E] [DecidableEq V]

/-- Reach z from a without using I. The separate current K agrees with J
outside I. The realised path may be used to show the existence of a
toggle in the restricted total. -/
theorem local_path_leg (G : Bonds E V) (J K : E → ℝ) (I : E → Prop) (a y z : V)
    (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e) (hJK : ∀ e, ¬I e → J e = K e) :
    observe G J (pair a y) (fun n => if Joins G n I a z then 1 else 0) ≤
      correlation G K (pair a z) * correlation G J (pair z y) := by
  let F := fun n => if Joins G n I a z then (1 : ℝ) else 0
  have hF (n : Counts E) : |F n| ≤ 1 := by unfold F; split <;> simp
  have he := pairW_first_test G J K (pair a y) 0 F hF
  rw [correlation_zero G K hK, mul_one] at he
  have hp := path_switch G J K I (pair a y) 0 a z (fun _ _ => 1) hJK
    (fun _ _ _ _ => rfl) (fun _ _ => le_of_eq abs_one)
  have hsrc : pair a y + pair a z = pair z y := by
    rw [add_comm, pair_comm a z, pair_chain]
  rw [hsrc, zero_add] at hp
  rw [mul_comm, ← pairW_one]
  refine le_trans (le_of_eq he.symm) (le_trans ?_ (le_trans (le_of_eq hp) ?_))
  · apply pairW_mono G J K _ _ hJ hK (fun n _ => hF n) (onTotal_one_bound _)
    intro n m _ _
    unfold F onTotal
    split
    next h => rw [if_pos (h.mono (show n ≤ n+m from le_self_add))]
    · split <;> simp
  · apply pairW_mono G J K _ _ hJ hK (onTotal_one_bound _) (fun _ _ => le_of_eq abs_one)
    intro n m _ _
    exact (le_abs_self _).trans (onTotal_one_bound _ n m)

omit [Fintype E] in
theorem soften_le {J f : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (hf : ∀ e, 0 ≤ f e) :
    soften J f ≤ J := by
  intro e
  have h : Real.exp (-f e) ≤ 1 := by simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr (hf e))
  exact mul_le_of_le_one_left (hJ _) h

variable [Fintype V]

/-- A vertex separator estimate with any two systems agreeing on the
initial path. It is sufficient that all full paths meet the separator
before using forbidden bonds. -/
theorem vertex_separator (G : Bonds E V) (J K : E → ℝ) (I : E → Prop)
    (P : Finset V) (a y : V)
    (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e) (hJK : ∀ e, ¬I e → J e = K e)
    (hc : ∀ N, Joined G N a y → ∃ z ∈ P, Joins G N I a z) :
    correlation G J (pair a y) ≤
      ∑ z ∈ P, correlation G K (pair a z) * correlation G J (pair z y) := by
  have hb := observe_cover G J (pair a y) P (fun _ => True) (fun z n => Joins G n I a z)
    hJ (fun n hn _ => hc n (source_joined G n a y hn))
  simp only [if_true, observe_one] at hb
  exact hb.trans (sum_le_sum fun z _ => local_path_leg G J K I a y z hJ hK hJK)

/-- The first leg in the shell sum is at the uniformly reduced couplings.
Only the window was reduced on the left. -/
theorem weak_collar (G : Bonds E V) (J : E → ℝ) (U : Finset V) (s : ℝ)
    (d : V → ℕ) (R : ℕ) (a y : V) (hJ : ∀ e, 0 ≤ J e) (hs : 0 ≤ s)
    (hd : Detector.Height G d) (ha : d a ≤ R) (hy : R ≤ d y)
    (hU : ∀ z, d z ≤ R → z ∈ U) :
    correlation G (soften J (windowCost G U s)) (pair a y) ≤
      ∑ z ∈ heightLevel d R,
        correlation G (soften J (fun _ => s)) (pair a z) * correlation G J (pair z y) := by
  let L := soften J (windowCost G U s)
  let K := soften J (fun _ => s)
  let I := Detector.above G d R
  have hL : ∀ e, 0 ≤ L e := soften_nonneg _ hJ
  have hK : ∀ e, 0 ≤ K e := soften_nonneg _ hJ
  have hLK (e : E) (he : ¬ I e) : L e = K e := by
    obtain ⟨hl,hr⟩ := not_or.mp he
    simp only [L, K, soften, windowCost,
      if_pos (And.intro (hU _ (le_of_not_gt hl)) (hU _ (le_of_not_gt hr)))]
  have hc (N : Counts E) (h : Joined G N a y) :
      ∃ z ∈ heightLevel d R, Joins G N I a z := by
    obtain ⟨z,hz,hp⟩ := Detector.hit_upper G d hd N _ a y R ha hy h
    exact ⟨z,by simp [heightLevel,hz], hp.relax fun _ he => Or.inr he⟩
  apply (vertex_separator G L K I (heightLevel d R) a y hL hK hLK hc).trans
  apply sum_le_sum
  intro z _
  exact mul_le_mul_of_nonneg_left
    (correlation_mono_strengths G J L _ hL (soften_le hJ (windowCost_nonneg G U hs)))
    (correlation_nonneg G K _ hK)

end
end IsingCurrent
