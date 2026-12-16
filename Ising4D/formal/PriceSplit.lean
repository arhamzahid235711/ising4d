import Ising4D.formal.PriceRows

/-!
# A joint comparison from two single-current comparisons

For the arm ending at the mark the input is joint mixing of the inner
and outer test. For the arm leaving it the input has an inner vacuum.
The two outer currents are independent after both replacements. The
local sets are read from the sum and the final test may couple them.
-/

namespace IsingCurrent.Price

noncomputable section

open Finset CurrentSwitch Ordered ConnectedHit Simultaneous
open scoped Classical

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
variable (G : Bonds E V) (J J₀ U : E → ℝ) (a v : V) (h h₀ u : V → ℝ)
variable (I O : E → Prop) (p t ε δ : ℝ)

/-- On the arm av the two restrictions are approximated by the earlier
a-arm and the ambient v-arm. Only nonnegative tests are required. -/
def Front : Prop :=
  ∀ F : Counts E → Counts E → ℝ, PairObserves (fun e => ¬ I e) (fun e => ¬ O e) F →
    (∀ n m, 0 ≤ F n m ∧ F n m ≤ t) →
    observe G J (pair a v) (fun n => F n n) ≤
      p * (test G J₀ a h₀ (fun n => test G U v u (F n)) + t * ε)

/-- The mixed-end comparison on the arm vX gives a vacuum near zero.
The scale t is a full terminal row. -/
def Back : Prop :=
  ∀ F : Counts E → Counts E → ℝ, PairObserves (fun e => ¬ I e) (fun e => ¬ O e) F →
    (∀ n m, 0 ≤ F n m ∧ F n m ≤ 1) →
    test G J v h (fun n => F n n) ≤
      t * (observe G J₀ 0 (fun n => test G U v u (F n)) + δ)

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem component_agree (n m : Counts E) (h : ∀ e, ¬ I e → n e = m e) :
    localCluster G n I a = localCluster G m I a :=
  Set.ext fun y => joins_congr G n m I a y h

omit [Fintype V] in
theorem vacuum_unit (hJ : ∀ e, 0 ≤ J e) {f : Counts E → ℝ}
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) :
    0 ≤ observe G J 0 f ∧ observe G J 0 f ≤ 1 := by
  have hu := observe_abs_le G J 0 hJ (fun n => (abs_of_nonneg (hf n).1).trans_le (hf n).2)
  rw [correlation_zero _ _ hJ,mul_one] at hu
  exact ⟨observe_nonneg _ _ _ hJ (fun n => (hf n).1),(le_abs_self _).trans hu⟩

theorem remote_unit (hU : ∀ e, 0 ≤ U e) (hu : ∀ y, 0 ≤ u y)
    (hm : amount G U u v ∅ ≤ 1) : (∑ H, remote G U v u u O H) ≤ 1 := by
  rw [remote_mass]
  exact (mul_le_of_le_one_right (amount_nonneg _ _ _ _ _ hU hu) hm).trans hm

/-- Reorder the two repeated integrals so that the two inner colours
form the earlier law and the two displaced colours form the remote law. -/
theorem regroup (hU : ∀ e, 0 ≤ U e) (hu : ∀ y, 0 ≤ u y)
    (hm : amount G U u v ∅ ≤ 1) (f : Set V → Set V → ℝ)
    (hf : ∀ S H, 0 ≤ f S H ∧ f S H ≤ 1) :
    test G J₀ a h₀ (fun n => test G U v u (fun m =>
      observe G J₀ 0 (fun x => test G U v u (fun y =>
        f (localCluster G (n+x) I a) (localCluster G (m+y) O v))))) =
      regionProduct (earlier G J₀ a h₀ I) (remote G U v u u O) f := by
  have hi (S) := integral_unit (remote_nonneg G U v u u O hU hu hu)
    (remote_unit G U v u O hU hu hm) (hf S)
  rw [regionProduct,earlier_test _ _ _ _ _ _ (fun S =>
    (abs_of_nonneg (hi S).1).trans_le (hi S).2)]
  refine congrArg (test G J₀ a h₀) (funext fun n => ?_)
  let F := fun m x => test G U v u (fun y =>
    f (localCluster G (n+x) I a) (localCluster G (m+y) O v))
  have hb (m x) : |F m x| ≤ 1 := by
    have h' := test_unit G U v u hU hu hm
      (fun y => hf (localCluster G (n+x) I a) (localCluster G (m+y) O v))
    exact (abs_of_nonneg h'.1).trans_le h'.2
  refine (test_comm G U v u J₀ 0 F hU hb).trans ?_
  refine congrArg (observe G J₀ 0) (funext fun x => ?_)
  exact (remote_test G U v u u O _ hU (fun H =>
    (abs_of_nonneg (hf _ H).1).trans_le (hf _ H).2)).symm

/-- Equation (Kapprox). The error is measured relative to p t with
no lower bound on a depleted correlation or terminal row. -/
theorem first_of_split
    (hJ : ∀ e, 0 ≤ J e) (hJ₀ : ∀ e, 0 ≤ J₀ e) (hU : ∀ e, 0 ≤ U e)
    (hh : ∀ y, 0 ≤ h y) (hh₀ : ∀ y, 0 ≤ h₀ y) (hu : ∀ y, 0 ≤ u y)
    (ha : amount G J₀ h₀ a ∅ ≤ 1) (hv : amount G U u v ∅ ≤ 1)
    (ht : amount G J h v ∅ ≤ t) (hp : 0 ≤ p) (hδ : 0 ≤ δ)
    (hF : Front G J J₀ U a v h₀ u I O p t ε)
    (hB : Back G J J₀ U v h u I O t δ) :
    First (markedLaw G J a v h I O)
      (earlier G J₀ a h₀ I) (remote G U v u u O) (p*t) (ε+δ) := by
  intro f hf
  rw [marked_test _ _ _ _ _ _ _ _ hJ (fun S H => (abs_of_nonneg (hf S H).1).trans_le (hf S H).2)]
  have ht0 := (amount_nonneg G J h v ∅ hJ hh).trans ht
  let ψ := fun n m x y => f (localCluster G (n+x) I a) (localCluster G (m+y) O v)
  let F := fun n m => test G J v h (fun x => ψ n m x x)
  let R := fun n m => observe G J₀ 0 (fun x => test G U v u (ψ n m x))
  have hψ (n m x y) : 0 ≤ ψ n m x y ∧ ψ n m x y ≤ 1 := hf _ _
  have hf1 (n m) : 0 ≤ F n m ∧ F n m ≤ t := by
    have h' := test_bounds G J v h hJ hh (fun x => hψ n m x x)
    exact ⟨h'.1,(h'.2.trans_eq (mul_one _)).trans ht⟩
  have hr1 (n m) : 0 ≤ R n m ∧ R n m ≤ 1 :=
    vacuum_unit G J₀ hJ₀ fun x => test_unit G U v u hU hu hv (hψ n m x)
  have hr (n m) : F n m ≤ t * (R n m + δ) := by
    refine hB (ψ n m) ?_ (hψ n m)
    intro x y x' y' hx hy
    exact congrArg₂ f
      (component_agree G a I (n+x) (n+x') (fun e he => by simp only [Pi.add_apply,hx e he]))
      (component_agree G v O (m+y) (m+y') (fun e he => by simp only [Pi.add_apply,hy e he]))
  have ho : PairObserves (fun e => ¬ I e) (fun e => ¬ O e) F := by
    intro n m n' m' hn hm
    refine congrArg (test G J v h) (funext fun x => ?_)
    exact congrArg₂ f
      (component_agree G a I (n+x) (n'+x) (fun e he => by simp only [Pi.add_apply,hn e he]))
      (component_agree G v O (m+x) (m'+x) (fun e he => by simp only [Pi.add_apply,hm e he]))
  have hf2 (n) : |test G U v u (F n)| ≤ t := by
    have h' := test_bounds G U v u hU hu (hf1 n)
    exact (abs_of_nonneg h'.1).trans_le (h'.2.trans (mul_le_of_le_one_left ht0 hv))
  have hr2 (n) : |test G U v u (R n)| ≤ 1 := by
    have h' := test_unit G U v u hU hu hv (hr1 n)
    exact (abs_of_nonneg h'.1).trans_le h'.2
  have hboth := test_upper G J₀ a h₀ hJ₀ hh₀ ha ht0 hδ hf2 hr2
    (fun n => test_upper G U v u hU hu hv ht0 hδ
      (fun m => (abs_of_nonneg (hf1 n m).1).trans_le (hf1 n m).2)
      (fun m => (abs_of_nonneg (hr1 n m).1).trans_le (hr1 n m).2) (hr n))
  have he : test G J₀ a h₀ (fun n => test G U v u (R n)) =
      regionProduct (earlier G J₀ a h₀ I) (remote G U v u u O) f :=
    regroup G J₀ U a v h₀ u I O hU hu hv f hf
  rw [he] at hboth
  exact (hF _ ho hf1).trans ((mul_le_mul_of_nonneg_left (add_le_add hboth le_rfl) hp).trans_eq
    (by ring))

end
end IsingCurrent.Price
