import Ising4D.formal.PriceFactor
import Ising4D.formal.PriceRestoreEvent
import Ising4D.formal.MarkTransfer

/-!
# A tested pair of subprobability current rows

The two rows can carry different terminal laws. Each of the inner
and exterior tests reads the *sum* of both colours on its own set
of bonds. Products are taken only after the joint comparison.
-/

namespace IsingCurrent.Price
noncomputable section
open Finset Ordered Detector ConnectedHit
open scoped Classical

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]

structure ArmRows (G : Bonds E V) (J : E → ℝ) (z : V) (h k : V → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ J e
  first : ∀ x, 0 ≤ h x
  second : ∀ x, 0 ≤ k x
  first_mass : amount G J h z ∅ ≤ 1
  second_mass : amount G J k z ∅ ≤ 1

def totalTest (G : Bonds E V) (J : E → ℝ) (z : V) (h k : V → ℝ) (f : Counts E → ℝ) :=
  average h k (fun x y => pairW G J J (pair z x) (pair z y) (fun n m => f (n+m)))

variable {G : Bonds E V} {J : E → ℝ} {z : V} {h k w : V → ℝ}
    {f g : Counts E → ℝ} {I O : E → Prop} {δ : ℝ}

theorem total_integral (F : Set V → ℝ) (I : E → Prop) :
    integral (remote G J z h k I) F = totalTest G J z h k (fun n => F (localCluster G n I z)) :=
  remote_integral _ _ _ _ _ _ _

theorem total_iterated (hJ : ∀ e, 0 ≤ J e) (hf : UnitTest f) :
    totalTest G J z h k f = test G J z h (fun n => test G J z k (fun m => f (n+m))) := by
  rw [totalTest,average,test]
  refine sum_congr rfl fun x _ => ?_
  rw [test_order G J z k J (pair z x) (fun n m => f (n+m)) hJ
    (fun n m => hf.abs (n+m)),mul_sum]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _)

theorem ArmRows.unit (u : ArmRows G J z h k) : UnitRow (totalTest G J z h k) := by
  intro F hF
  rw [total_iterated u.nonneg hF]
  exact test_unit_row u.nonneg u.first u.first_mass _ (fun n =>
    test_unit_row u.nonneg u.second u.second_mass _ (fun m => hF (n+m)))

theorem ArmRows.swap_test (u : ArmRows G J z h k) (hf : UnitTest f) (hg : UnitTest g)
    (P : Counts E → Prop) (he : ∀ n, ¬ P n → f n = g n)
    (hp : tested G J z z h k (fun n m => P (n+m)) ≤ δ) :
    totalTest G J z h k f ≤ totalTest G J z h k g + δ := by
  apply le_trans _ (add_le_add le_rfl hp)
  rw [totalTest,totalTest,tested,← average_add]
  refine average_le h k u.first u.second fun x y => ?_
  let T := eventTest (fun n m => P (n+m))
  have hT (n m) : |T n m| ≤ 1 := eventTest_bound _ n m
  change _ ≤ _ + pairW G J J (pair z x) (pair z y) T
  rw [← pairW_add _ _ _ _ _ _ _ (fun n m => hg.abs (n+m)) hT]
  refine pairW_mono _ _ _ _ _ u.nonneg u.nonneg (fun n m => hf.abs (n+m))
    (fun n m => (abs_add_le _ _).trans (add_le_add (hg.abs (n+m)) (hT n m))) ?_
  intro n m _ _
  by_cases hq : P (n+m)
  · have h₀ := (hg (n+m)).1
    simp only [T,eventTest,if_pos hq]
    exact (hf _).2.trans (le_add_of_nonneg_left h₀)
  · simp [T,eventTest,hq,he _ hq]

theorem ArmRows.factor (u : ArmRows G J z h k) (v : ArmRows G J z w w)
    (hδ : 0 ≤ δ)
    (hu : RowProduct I O (test G J z h) (test G J z w) (test G J z h) δ)
    (hv : RowProduct I O (test G J z k) (test G J z w) (test G J z k) δ)
    (hf : UnitTest f) (hg : UnitTest g) (hi : Observes I f) (ho : Observes O g) :
    |totalTest G J z h k (fun N => f N * g N) -
      totalTest G J z w w f * totalTest G J z h k g| ≤ 2*δ := by
  let F (n : Counts E) := test G J z w (fun m => f (n+m))
  let H (n : Counts E) := test G J z k (fun m => g (n+m))
  have hf' : UnitTest F := fun n => test_unit_row u.nonneg v.second v.second_mass _
      (fun m => hf (n+m))
  have hg' : UnitTest H := fun n => test_unit_row u.nonneg u.second u.second_mass _
      (fun m => hg (n+m))
  have hi' : Observes I F := fun n m he => congrArg (test G J z w) (funext fun l =>
    hi _ _ fun e h => by simp only [Pi.add_apply,he e h])
  have ho' : Observes O H := fun n m he => congrArg (test G J z k) (funext fun l =>
    ho _ _ fun e h => by simp only [Pi.add_apply,he e h])
  have h₁ := hu F H hi' ho' hf' hg'
  have h₂ := test_transfer u.nonneg u.first u.first_mass hδ
    (F := fun n => test G J z k (fun m => f (n+m) * g (n+m)))
    (fun n => test_unit_row u.nonneg u.second u.second_mass _ (fun m => hf.mul hg (n+m)))
    (hf'.mul hg') (fun n => hv (fun m => f (n+m)) (fun m => g (n+m))
      (fun l m he => hi _ _ fun e h => by simp only [Pi.add_apply,he e h])
      (fun l m he => ho _ _ fun e h => by simp only [Pi.add_apply,he e h])
      (fun m => hf (n+m)) (fun m => hg (n+m)))
  rw [total_iterated u.nonneg (hf.mul hg),total_iterated u.nonneg hf,total_iterated u.nonneg hg,
    two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add h₂ h₁)

theorem ArmRows.covariance (u : ArmRows G J z h k) (v : ArmRows G J z w w)
    (hδ : 0 ≤ δ)
    (hu : RowProduct I O (test G J z h) (test G J z w) (test G J z h) δ)
    (hv : RowProduct I O (test G J z k) (test G J z w) (test G J z k) δ)
    {f' g' : Counts E → ℝ} (hf : UnitTest f) (hg : UnitTest g)
    (hf' : UnitTest f') (hg' : UnitTest g') (hi : Observes I f') (ho : Observes O g')
    (P Q : Counts E → Prop)
    (he : ∀ n, ¬P n → f n = f' n) (hd : ∀ n, ¬Q n → g n = g' n)
    {X Y Z : ℝ} (hY : 0 ≤ Y)
    (hx : tested G J z z h k (fun n m => P (n+m)) ≤ X)
    (hy : tested G J z z w w (fun n m => P (n+m)) ≤ Y)
    (hz : tested G J z z h k (fun n m => Q (n+m)) ≤ Z) :
    totalTest G J z h k (fun n => f n*g n) ≤
      totalTest G J z w w f * totalTest G J z h k g + (X+Y+2*Z+2*δ) := by
  have h₁ := u.swap_test (hf.mul hg) (hf'.mul hg) P
    (fun n hn => congrArg (· * g n) (he n hn)) hx
  have h₂ := u.swap_test (hf'.mul hg) (hf'.mul hg') Q
    (fun n hn => congrArg (f' n * ·) (hd n hn)) hz
  have h₃ := (abs_le.mp (u.factor v hδ hu hv hf' hg' hi ho)).2
  have h₄ := v.swap_test hf' hf P (fun n hn => (he n hn).symm) hy
  have h₅ := u.swap_test hg' hg Q (fun n hn => (hd n hn).symm) hz
  have h₆ := mul_le_mul_of_nonneg_right h₄ (u.unit _ hg').1
  have h₇ := mul_le_mul_of_nonneg_left h₅ (v.unit _ hf).1
  have hZ := (tested_nonneg G J z z h k u.nonneg u.first u.second _).trans hz
  have h₈ := mul_le_of_le_one_right hY (u.unit _ hg').2
  have h₉ := mul_le_of_le_one_left hZ (v.unit _ hf).2
  linarith only [h₁,h₂,h₃,h₆,h₇,h₈,h₉]

end
end IsingCurrent.Price
