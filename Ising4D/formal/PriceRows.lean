import Ising4D.formal.PriceModel
import Ising4D.formal.ArmContrast

/-!
# Single-row integration for two local comparisons

The functions below keep the source and terminal weights throughout
the argument. Joint tests of the two components can be integrated one
colour at a time. Swapping the order uses absolute summability.
-/

namespace IsingCurrent.Price

noncomputable section

open Finset CurrentSwitch Ordered ConnectedHit Simultaneous
open scoped Classical

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
variable (G : Bonds E V) (J : E → ℝ) (a : V) (h : V → ℝ)

def test (F : Counts E → ℝ) : ℝ := ∑ x, h x * observe G J (pair a x) F

theorem test_terminal (S : Set V) (F : Counts E → ℝ) :
    test G J a (terminalWeight h S a) F = terminalObserve G J S a h (fun _ n => F n) := by
  rw [terminalObserve_eq_sum]
  rfl

theorem test_const (x : ℝ) : test G J a h (fun _ => x) = amount G J h a ∅ * x := by
  simp only [test,observe_const,amount,row,remaining_empty,sum_mul,mul_assoc]

theorem test_scale (x : ℝ) (F : Counts E → ℝ) :
    test G J a h (fun n => x * F n) = x * test G J a h F := by
  simp only [test,observe_const_mul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem test_add (F H : Counts E → ℝ) {p q : ℝ}
    (hf : ∀ n, |F n| ≤ p) (hg : ∀ n, |H n| ≤ q) :
    test G J a h (fun n => F n + H n) = test G J a h F + test G J a h H := by
  simp only [test,observe_add _ _ _ F H hf hg,mul_add,sum_add_distrib]

theorem test_mono (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x)
    {F H : Counts E → ℝ} {p q : ℝ} (hf : ∀ n, |F n| ≤ p) (hg : ∀ n, |H n| ≤ q)
    (he : ∀ n, F n ≤ H n) :
    test G J a h F ≤ test G J a h H :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (observe_mono _ _ _ hJ hf hg he) (hh x)

theorem test_nonneg (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x)
    {F : Counts E → ℝ} (hf : ∀ n, 0 ≤ F n) :
    0 ≤ test G J a h F :=
  sum_nonneg fun x _ => mul_nonneg (hh x) (observe_nonneg _ _ _ hJ hf)

theorem test_bounds (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x)
    {F : Counts E → ℝ} {p : ℝ} (hf : ∀ n, 0 ≤ F n ∧ F n ≤ p) :
    0 ≤ test G J a h F ∧ test G J a h F ≤ amount G J h a ∅ * p := by
  refine ⟨test_nonneg _ _ _ _ hJ hh (fun n => (hf n).1),?_⟩
  rw [← test_const]
  exact test_mono _ _ _ _ hJ hh
    (fun n => (abs_of_nonneg (hf n).1).trans_le (hf n).2) (fun _ => le_rfl)
    (fun n => (hf n).2)

theorem test_unit (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x)
    (ha : amount G J h a ∅ ≤ 1)
    {F : Counts E → ℝ} (hf : ∀ n, 0 ≤ F n ∧ F n ≤ 1) :
    0 ≤ test G J a h F ∧ test G J a h F ≤ 1 := by
  have ht := test_bounds G J a h hJ hh hf
  exact ⟨ht.1,(ht.2.trans_eq (mul_one _)).trans ha⟩

/-- Pointwise error δ under a subprobability reference row. -/
theorem test_upper (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x)
    (ha : amount G J h a ∅ ≤ 1)
    {F H : Counts E → ℝ} {p q r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (hf : ∀ n, |F n| ≤ p) (hg : ∀ n, |H n| ≤ q)
    (he : ∀ n, F n ≤ r * (H n + δ)) :
    test G J a h F ≤ r * (test G J a h H + δ) := by
  have hb (n) : |r * (H n + δ)| ≤ r * (q + |δ|) := by
    rw [abs_mul,abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (hg n) le_rfl)) hr
  apply (test_mono G J a h hJ hh hf hb he).trans
  rw [test_scale,test_add _ _ _ _ _ _ hg (fun _ => le_rfl),test_const]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_of_le_one_left hδ ha)) hr

theorem test_order (K : E → ℝ) (B : Bits V) (F : Counts E → Counts E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) {p : ℝ} (hf : ∀ n m, |F n m| ≤ p) :
    observe G K B (fun n => test G J a h (F n)) =
      ∑ x, h x * pairW G K J B (pair a x) F := by
  have hb (x : V) (_ : x ∈ univ) : ∃ M, ∀ n, |observe G J (pair a x) (F n)| ≤ M :=
    ⟨_,fun n => observe_abs_le G J _ hJ (hf n)⟩
  unfold test
  rw [observe_weighted_sum G K B univ h (fun x n => observe G J (pair a x) (F n)) hb]
  exact sum_congr rfl fun x _ => congrArg (h x * ·) (pairW_observe G K J B _ _ hf).symm

theorem test_comm (K : E → ℝ) (B : Bits V) (F : Counts E → Counts E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) {p : ℝ} (hf : ∀ n m, |F n m| ≤ p) :
    test G J a h (fun n => observe G K B (F n)) =
      observe G K B (fun m => test G J a h (fun n => F n m)) := by
  rw [test_order G J a h K B (fun m n => F n m) hJ (fun m n => hf n m)]
  refine sum_congr rfl fun x _ => congrArg (h x * ·) ?_
  rw [pairW_comm,pairW_observe _ _ _ _ _ _ hf]

theorem earlier_test (I : E → Prop) (f : Set V → ℝ) {p : ℝ} (hf : ∀ S, |f S| ≤ p) :
    integral (earlier G J a h I) f =
      test G J a h (fun n => observe G J 0 (fun m => f (localCluster G (n+m) I a))) := by
  rw [earlier,push_integral]
  refine sum_congr rfl fun x _ => congrArg (h x * ·) ?_
  exact pairW_observe _ _ _ _ _ _ (fun _ _ => hf _)

theorem remote_test (k : V → ℝ) (O : E → Prop) (f : Set V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) {p : ℝ} (hf : ∀ S, |f S| ≤ p) :
    integral (remote G J a h k O) f =
      test G J a h (fun n => test G J a k (fun m => f (localCluster G (n+m) O a))) := by
  rw [remote_integral]
  refine sum_congr rfl fun x _ => ?_
  rw [test_order G J a k J (pair a x)
    (fun n m => f (localCluster G (n+m) O a)) hJ (fun _ _ => hf _),mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem marked_test (v : V) (I O : E → Prop) (f : Set V → Set V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) {p : ℝ} (hf : ∀ S H, |f S H| ≤ p) :
    integral (markedLaw G J a v h I O) (fun t => f t.2.1 t.2.2) =
      observe G J (pair a v) (fun n => test G J v h (fun m =>
        f (localCluster G (n+m) I a) (localCluster G (n+m) O v))) := by
  rw [markedLaw,law_visit]
  simp only [read,terminalWeight,Set.mem_empty_iff_false,or_self,if_false,eraseSites_empty]
  exact (test_order G J v h J (pair a v) _
    hJ (fun _ _ => hf _ _)).symm

theorem later_test (v : V) (I O : E → Prop) (S : Set V) (f : Set V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) {p : ℝ} (hf : ∀ H, |f H| ≤ p) :
    integral (atMark (law G J a v h I O S) v) (fun t => f t.2.2) =
      observe G (eraseSites G S J) (pair a v) (fun n =>
        test G (eraseSites G S J) v (terminalWeight h S a)
          (fun m => f (localCluster G (n+m) O v))) := by
  rw [law_visit]
  exact (test_order G _ v _ _ _ _
    (eraseSites_nonneg G S J hJ) (fun _ _ => hf _)).symm

end
end IsingCurrent.Price
