import Ising4D.formal.AizenmanGraham

/-!
# Summing the deleted-set bound on a finite graph

No transitivity is imposed. The contact term retains the susceptibility
rooted at x. Bounding every row by C gives the rooted bubble times C.
The two orientations are summed separately.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset

variable {E V : Type*} [Fintype E] [DecidableEq V] [Fintype V]

def finiteChi (G : Bonds E V) (J : E → ℝ) (o : V) : ℝ :=
  ∑ x, correlation G J (pair o x)

def finiteBubble (G : Bonds E V) (J : E → ℝ) (o : V) : ℝ :=
  ∑ x, correlation G J (pair o x) ^ 2

def finiteJTotal (G : Bonds E V) (J : E → ℝ) (u v : V) : ℝ :=
  ∑ x, ∑ y, disconnection G J u x v y

def agOriented (G : Bonds E V) (J : E → ℝ) (o u v : V) : ℝ :=
  correlation G J (pair o v) ^ 2 * finiteJTotal G J u v

theorem disconnection_reverse_both (G : Bonds E V) (J : E → ℝ) (x u y v : V) :
    disconnection G J x u y v = disconnection G J u x v y := by
  rw [disconnection, disconnection, pair_comm x u, pair_comm y v]
  refine eventMass_congr _ _ _ _ fun n m hn hm => ?_
  have h1 := (source_joined G n u x hn).mono (show n ≤ n+m from le_self_add)
  have h2 := (source_joined G m v y hm).mono (show m ≤ n+m from le_add_self)
  exact not_congr ⟨fun h => h1.trans (h.trans h2.symm),
    fun h => h1.symm.trans (h.trans h2)⟩

theorem interaction_common (G : Bonds E V) (J : E → ℝ) (x y o : V) :
    interaction G J x o y o =
      correlation G J (pair o x) * correlation G J (pair o y) := by
  rw [interaction_reverse, interaction_swap, interaction_reverse, interaction_swap, interaction,
    ← eventMass_true]
  exact eventMass_congr _ _ _ _ fun _ _ _ _ => iff_true_intro (Joins.refl _ _ _ _)

theorem sum_interaction_common (G : Bonds E V) (J : E → ℝ) (o : V) :
    ∑ x, ∑ y, interaction G J x o y o = finiteChi G J o ^ 2 := by
  simp only [interaction_common, finiteChi, ← mul_sum, ← sum_mul, sq]

theorem sum_ag_contact (G : Bonds E V) (J : E → ℝ) (o : V) :
    (∑ x, ∑ y, correlation G J (pair x o) * correlation G J (pair y x) *
      correlation G J (pair x o)) =
    ∑ x, correlation G J (pair o x) ^ 2 * finiteChi G J x := by
  refine sum_congr rfl fun x _ => ?_
  rw [finiteChi, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [pair_comm x o, pair_comm y x, sq]
  ac_rfl

theorem sum_ag_orientation (G : Bonds E V) (J : E → ℝ) (o u v : V) :
    (∑ x, ∑ y, correlation G J (pair v o) * correlation G J (pair v o) *
      disconnection G J x u y v) = agOriented G J o u v := by
  simp only [← mul_sum, agOriented, finiteJTotal, sq]
  rw [pair_comm v o]
  congr 1
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => disconnection_reverse_both _ _ _ _ _ _

theorem ag_sum_exchange (G : Bonds E V) (J : E → ℝ) (o : V) :
    (∑ x, ∑ y, ∑ e, Real.tanh (J e) *
      (correlation G J (pair (G.right e) o) * correlation G J (pair (G.right e) o) *
         disconnection G J x (G.left e) y (G.right e) +
       correlation G J (pair (G.left e) o) * correlation G J (pair (G.left e) o) *
         disconnection G J x (G.right e) y (G.left e))) =
      ∑ e, Real.tanh (J e) * (agOriented G J o (G.left e) (G.right e) +
         agOriented G J o (G.right e) (G.left e)) := by
  let T := fun e x y => Real.tanh (J e) *
      (correlation G J (pair (G.right e) o) * correlation G J (pair (G.right e) o) *
         disconnection G J x (G.left e) y (G.right e) +
       correlation G J (pair (G.left e) o) * correlation G J (pair (G.left e) o) *
         disconnection G J x (G.right e) y (G.left e))
  calc
    _ = ∑ x, ∑ e, ∑ y, T e x y := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ e, ∑ x, ∑ y, T e x y := sum_comm
    _ = _ := by
      refine sum_congr rfl fun e _ => ?_
      rw [← sum_ag_orientation, ← sum_ag_orientation]
      simp only [T, mul_sum, sum_add_distrib, mul_add]

/-- The arbitrary-graph inequality, before using a uniform row bound. -/
theorem ag_summed (G : Bonds E V) (J : E → ℝ) (o : V) (hJ : ∀ e, 0 ≤ J e) :
    finiteChi G J o ^ 2 ≤
      (∑ x, correlation G J (pair o x) ^ 2 * finiteChi G J x) +
      ∑ e, Real.tanh (J e) * (agOriented G J o (G.left e) (G.right e) +
         agOriented G J o (G.right e) (G.left e)) := by
  rw [← sum_interaction_common, ← sum_ag_contact, ← ag_sum_exchange, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun y _ => aizenman_graham_weak G J x o y o hJ

theorem ag_summed_le (G : Bonds E V) (J : E → ℝ) (o : V) (C : ℝ) (hJ : ∀ e, 0 ≤ J e)
    (hC : ∀ x, finiteChi G J x ≤ C) :
    finiteChi G J o ^ 2 ≤
      finiteBubble G J o * C +
      ∑ e, Real.tanh (J e) * (agOriented G J o (G.left e) (G.right e) +
         agOriented G J o (G.right e) (G.left e)) := by
  refine (ag_summed G J o hJ).trans (add_le_add ?_ le_rfl)
  rw [finiteBubble, sum_mul]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hC x) (sq_nonneg _)

end
end IsingCurrent
