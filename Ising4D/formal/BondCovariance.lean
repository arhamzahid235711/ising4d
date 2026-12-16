import Ising4D.formal.Cumulant
import Ising4D.formal.Deletion

/-!
# A summable derivative bound for every fixed spin product

On the event that separates the two bond endpoints, the component of
the first endpoint has to contain a site of the spin product. Switching
to one such mark and bounding the other correlation by one yields a
one-edge estimate uniform in the finite volume.
-/

namespace IsingCurrent
noncomputable section
open CurrentSwitch Finset

variable {E V : Type*} [Fintype E] [DecidableEq V] (G : Bonds E V) (J : E → ℝ)

theorem eventMass_mono (A B : Bits V) {P Q : Counts E → Prop}
    (hJ : ∀ e, 0 ≤ J e)
    (h : ∀ n m, G.boundary n = A → G.boundary m = B → P (n+m) → Q (n+m)) :
    eventMass G J A B P ≤ eventMass G J A B Q := by
  refine pairW_mono _ _ _ _ _ hJ hJ (onTotal_one_bound P) (onTotal_one_bound Q) ?_
  intro n m hn hm
  by_cases hp : P (n+m)
  · simp only [onTotal, if_pos hp, if_pos (h n m hn hm hp), le_refl]
  · unfold onTotal
    rw [if_neg hp]
    split <;> simp

theorem eventMass_cover (A B : Bits V) (hJ : ∀ e, 0 ≤ J e)
    (P : Counts E → Prop) (Q : V → Counts E → Prop) (U : Finset V)
    (h : ∀ n m, G.boundary n = A → G.boundary m = B → P (n+m) → ∃ x ∈ U, Q x (n+m)) :
    eventMass G J A B P ≤ ∑ x ∈ U, eventMass G J A B (Q x) := by
  induction U using Finset.induction_on generalizing P with
  | empty =>
    rw [sum_empty]
    have h0 : eventMass G J A B P = eventMass G J A B (fun _ => False) := by
      refine eventMass_congr _ _ _ _ ?_
      intro n m hn hm
      exact iff_false_intro fun hp => by simpa using h n m hn hm hp
    rw [h0]
    simp [eventMass, pairW_eq_tsum, onTotal]
  | @insert v U hv ih =>
    rw [sum_insert hv, eventMass_split G J A B P (Q v)]
    apply add_le_add (eventMass_mono _ _ _ _ hJ (fun _ _ _ _ hp => hp.2)) (ih _ ?_)
    intro n m hn hm hp
    obtain ⟨x,hx,hq⟩ := h n m hn hm hp.1
    rcases mem_insert.mp hx with rfl|hu
    · exact (hp.2 hq).elim
    · exact ⟨x,hu,hq⟩

theorem correlation_le_one (A : Bits V) (hJ : ∀ e, 0 ≤ J e) : correlation G J A ≤ 1 := by
  have h := griffiths G J A A hJ
  have hh : A + A = 0 := by simpa using CurrentSwitch.add_cancel 0 A
  rw [hh, correlation_zero _ _ hJ] at h
  nlinarith [sq_nonneg (correlation G J A - 1)]

variable [Fintype V]

theorem covariance_event (A : Bits V) (a b : V) (hJ : ∀ e, 0 ≤ J e) :
    correlation G J (A + pair a b) - correlation G J A * correlation G J (pair a b) =
      eventMass G J (A + pair a b) 0 (fun N => ¬ Joined G N a b) := by
  have hz := eventMass_compl G J (A + pair a b) 0 (fun N => Joined G N a b)
  have hp : correlation G J A * correlation G J (pair a b) =
      eventMass G J (A + pair a b) 0 (fun N => Joined G N a b) := by
    rw [← eventMass_true, eventMass_pair]
    simp only [true_and]
  rw [correlation_zero _ _ hJ, mul_one, ← hp] at hz
  exact sub_eq_of_eq_add' hz.symm

omit J in
theorem separated_bond_source (A : Bits V) (a b : V) (U : Finset V)
    (hU : ∀ x ∉ U, A x = 0) {N : Counts E}
    (hN : G.boundary N = A + pair a b) (hab : ¬ Joined G N a b) :
    ∃ x ∈ U, Joined G N a x := by
  classical
  by_contra! hbad
  have he := even_on_closed G N _ (component_closed G N a)
  have hzero : ∑ x ∈ univ.filter (Joined G N a), A x = 0 := by
    exact sum_eq_zero fun x hx => hU x fun hu => hbad x hu (mem_filter.mp hx).2
  have haa : Joined G N a a := Joins.refl _ _ _ _
  rw [hN] at he
  simp only [pair, Pi.add_apply, site, sum_add_distrib, sum_ite_eq', mem_filter, mem_univ,
    true_and, haa, hab, if_true, if_false, hzero] at he
  simp at he

theorem eventMass_join_le (A : Bits V) (a x : V) (hJ : ∀ e, 0 ≤ J e) :
    eventMass G J A 0 (fun N => Joined G N a x) ≤ correlation G J (pair a x) := by
  have h := eventMass_pair G J (A + pair a x) a x (fun _ => True)
  rw [eventMass_true, CurrentSwitch.add_cancel] at h
  simp only [true_and] at h
  rw [← h]
  exact mul_le_of_le_one_left (correlation_nonneg G J _ hJ) (correlation_le_one G J _ hJ)

/-- The choice of the left endpoint is arbitrary. No geometric constant and
no division by a correlation are used in this bound. -/
theorem bond_covariance_le (A : Bits V) (a b : V) (U : Finset V)
    (hJ : ∀ e, 0 ≤ J e) (hU : ∀ x ∉ U, A x = 0) :
    correlation G J (A + pair a b) - correlation G J A * correlation G J (pair a b) ≤
      ∑ x ∈ U, correlation G J (pair a x) := by
  rw [covariance_event G J A a b hJ]
  apply le_trans (eventMass_cover G J _ _ hJ _ (fun x N => Joined G N a x) U ?_)
    (sum_le_sum fun x _ => eventMass_join_le G J _ a x hJ)
  intro n m hn hm
  exact separated_bond_source G A a b U hU (by rw [Bonds.boundary_add, hn, hm, add_zero])

end
end IsingCurrent
