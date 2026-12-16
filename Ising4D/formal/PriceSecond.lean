import Ising4D.formal.PriceSplit

/-!
# The second visit on its own depleted graph

The law of a second marked component is estimated for each supported
first observation. Its root-to-mark comparison carries M(S). A deleted
root or mark gives zero before either comparison is invoked.
-/

namespace IsingCurrent.Price

noncomputable section

open Finset CurrentSwitch Ordered ConnectedHit Simultaneous
open scoped Classical

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
variable (G : Bonds E V) (J U : E → ℝ) (b v : V) (k u : V → ℝ)
variable (I O : E → Prop) (p t M ε δ : ℝ)

/-- A single local restriction, retaining M from the earlier law. -/
def ToMark : Prop :=
  ∀ f : Counts E → ℝ, Observes (fun e => ¬ O e) f → (∀ n, 0 ≤ f n ∧ f n ≤ t) →
    observe G J (pair b v) f ≤ p * (M * test G U v u f + t * ε)

/-- A single local restriction for the arm starting at the mark. -/
def FromMark : Prop :=
  ∀ f : Counts E → ℝ, Observes (fun e => ¬ O e) f → (∀ n, 0 ≤ f n ∧ f n ≤ 1) →
    test G J v k f ≤ t * (test G U v u f + δ)

theorem two_marked (hJ : ∀ e, 0 ≤ J e) (hU : ∀ e, 0 ≤ U e)
    (hk : ∀ y, 0 ≤ k y) (hu : ∀ y, 0 ≤ u y)
    (hv : amount G U u v ∅ ≤ 1) (ht : amount G J k v ∅ ≤ t)
    (hM : 0 ≤ M ∧ M ≤ 1) (hp : 0 ≤ p) (hδ : 0 ≤ δ)
    (hF : ToMark G J U b v u O p t M ε) (hB : FromMark G J U v k u O t δ)
    (f : Set V → ℝ) (hf : ∀ H, 0 ≤ f H ∧ f H ≤ 1) :
    observe G J (pair b v) (fun n =>
      test G J v k (fun m => f (localCluster G (n+m) O v))) ≤
      p * t * (M * integral (remote G U v u u O) f + (ε+δ)) := by
  let ψ := fun n m => f (localCluster G (n+m) O v)
  let F := fun n => test G J v k (ψ n)
  let R := fun n => test G U v u (ψ n)
  have hψ (n m) : 0 ≤ ψ n m ∧ ψ n m ≤ 1 := hf _
  have ht0 := (amount_nonneg G J k v ∅ hJ hk).trans ht
  have hf1 (n) : 0 ≤ F n ∧ F n ≤ t := by
    have h' := test_bounds G J v k hJ hk (hψ n)
    exact ⟨h'.1,(h'.2.trans_eq (mul_one _)).trans ht⟩
  have hr1 (n) : 0 ≤ R n ∧ R n ≤ 1 := test_unit G U v u hU hu hv (hψ n)
  have hr (n) : F n ≤ t * (R n + δ) := by
    refine hB (ψ n) ?_ (hψ n)
    intro m m' hm
    exact congrArg f (component_agree G v O (n+m) (n+m')
      (fun e he => by simp only [Pi.add_apply,hm e he]))
  have ho : Observes (fun e => ¬ O e) F := by
    intro n n' hn
    refine congrArg (test G J v k) (funext fun m => ?_)
    exact congrArg f (component_agree G v O (n+m) (n'+m)
      (fun e he => by simp only [Pi.add_apply,hn e he]))
  have hboth := test_upper G U v u hU hu hv ht0 hδ
    (fun n => (abs_of_nonneg (hf1 n).1).trans_le (hf1 n).2)
    (fun n => (abs_of_nonneg (hr1 n).1).trans_le (hr1 n).2) hr
  rw [remote_test G U v u u O f hU (fun H => (abs_of_nonneg (hf H).1).trans_le (hf H).2)]
  apply (hF _ ho hf1).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hboth hM.1) le_rfl) hp).trans
  change p * (M * (t * (test G U v u R + δ)) + t*ε) ≤
    p*t * (M * test G U v u R + (ε+δ))
  calc
    _ = p*t * (M * test G U v u R + (ε + M*δ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (add_le_add le_rfl (mul_le_of_le_one_left hδ hM.2))) (mul_nonneg hp ht0)

theorem second_of_split (μ : View V → ℝ) (L : Set V) (A : Set V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hU : ∀ e, 0 ≤ U e)
    (hk : ∀ y, 0 ≤ k y) (hu : ∀ y, 0 ≤ u y)
    (hv : amount G U u v ∅ ≤ 1) (hA : ∀ S, 0 ≤ A S ∧ A S ≤ 1)
    (hp : 0 ≤ p) (ht : 0 ≤ t) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hmarks : ∀ z, μ z ≠ 0 → b ∉ z.1 ∩ L → v ∉ z.1 ∩ L →
      let D := eraseSites G (z.1 ∩ L) J
      let w := terminalWeight k (z.1 ∩ L) b
      amount G D w v ∅ ≤ t ∧ ToMark G D U b v u O p t (A z.2.1) ε ∧
        FromMark G D U v w u O t δ) :
    Second μ (laterLaw G J b v k I O L) A (remote G U v u u O) (p*t) (ε+δ) := by
  intro z hz f hf
  by_cases hx : b ∈ z.1 ∩ L ∨ v ∈ z.1 ∩ L
  · have hzero : (∑ w, laterLaw G J b v k I O L z w) = 0 := by
      rw [laterLaw,law_mark_mass,remaining_of_deleted _ _ _ _ _ hx,zero_mul]
    have hsum := sum_le_sum (s := univ) fun w _ =>
      mul_le_of_le_one_right (laterLaw_nonneg G J b v k I O L hJ hk z w) (hf w.2.2).2
    apply (hsum.trans_eq hzero).trans
    exact mul_nonneg (mul_nonneg hp ht) (add_nonneg
      (mul_nonneg (hA _).1 (integral_unit (remote_nonneg _ _ _ _ _ _ hU hu hu)
        (remote_unit G U v u O hU hu hv) hf).1) (add_nonneg hε hδ))
  obtain ⟨hm,hF,hB⟩ := hmarks z hz (fun h => hx (.inl h)) (fun h => hx (.inr h))
  rw [laterLaw,later_test _ _ _ _ _ _ _ _ _ hJ
    (fun H => (abs_of_nonneg (hf H).1).trans_le (hf H).2)]
  exact two_marked G _ U b v _ u O p t _ ε δ (eraseSites_nonneg _ _ _ hJ) hU
    (terminalWeight_nonneg hk _ _) hu hv hm (hA _) hp hδ hF hB f hf

end
end IsingCurrent.Price
