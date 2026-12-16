import Ising4D.formal.PriceSecond
import Ising4D.formal.PartitionGap

/-!
# Additive restoration costs on one and two tested regions

The price is bounded using the source mass of the smaller graph.
This avoids an inverse partition multiplier and preserves small factors.
-/

namespace IsingCurrent.Price

noncomputable section

open Finset CurrentSwitch ConnectedHit Simultaneous Ordered
open scoped Classical

variable {E V : Type*} [Fintype E] [DecidableEq V]

/-- Restoring K to J on a test reading I. -/
structure Restore (G : Bonds E V) (J K : E → ℝ) (I : E → Prop) (κ : ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ K e
  le : K ≤ J
  agree : ∀ e, I e → K e = J e
  defect : 1 - partition_ratio G J K I ≤ κ

variable {G : Bonds E V} {J K : E → ℝ} {I O : E → Prop} {κ ξ : ℝ}

theorem Restore.full (r : Restore G J K I κ) : ∀ e, 0 ≤ J e :=
  fun e => (r.nonneg e).trans (r.le e)

theorem Restore.price_nonneg (r : Restore G J K I κ) : 0 ≤ κ :=
  (sub_nonneg.mpr (partition_ratio_le_one G _ _ _ r.nonneg r.le r.agree)).trans r.defect

theorem Restore.refl (G : Bonds E V) (J : E → ℝ) (I : E → Prop) (hJ : ∀ e, 0 ≤ J e) :
    Restore G J J I 0 := by
  refine ⟨hJ,le_rfl,fun _ _ => rfl,?_⟩
  have hz := mul_pos (Z_pos G J hJ) (Z_pos G _ (eraseBonds_nonneg I J hJ))
  rw [partition_ratio, div_self hz.ne',sub_self]

/-- The second comparison uses the strengths with the first tested
set erased. Agreement on O for the unerased graphs follows off I. -/
theorem Restore.union (r : Restore G J K I κ)
    (s : Restore G (eraseBonds I J) (eraseBonds I K) O ξ) :
    Restore G J K (fun e => I e ∨ O e) (κ+ξ) := by
  refine ⟨r.nonneg,r.le,?_,?_⟩
  · intro e he
    by_cases hi : I e
    · exact r.agree _ hi
    · simpa only [eraseBonds,replaceOn,if_neg hi] using s.agree e (he.resolve_left hi)
  rw [IsingLattice.partition_ratio_union _ _ _ _ _ r.full r.nonneg]
  have hf := mul_nonneg
    (sub_nonneg.mpr (partition_ratio_le_one G _ _ _ r.nonneg r.le r.agree))
    (sub_nonneg.mpr (partition_ratio_le_one G _ _ _ s.nonneg s.le s.agree))
  linarith only [r.defect,s.defect,hf]

theorem Restore.observe_le (r : Restore G J K I κ)
    (A : Bits V) {p t : ℝ} (hp : correlation G K A ≤ p) (ht : 0 ≤ t)
    (F : Counts E → ℝ) (ho : Observes I F) (hf : ∀ n, 0 ≤ F n ∧ F n ≤ t) :
    observe G K A F ≤ observe G J A F + κ*p*t := by
  have hb (n) := (abs_of_nonneg (hf n).1).trans_le (hf n).2
  have hs := sgdom G J K I A F r.nonneg r.le r.agree ho (fun n => (hf n).1) hb
  have he := ((le_abs_self _).trans (observe_abs_le G K A r.nonneg hb)).trans
    (mul_le_mul_of_nonneg_right hp ht)
  have hd := mul_le_mul r.defect he (observe_nonneg _ _ _ r.nonneg fun n => (hf n).1)
    r.price_nonneg
  linarith only [hs,hd]

variable [Fintype V]

theorem Restore.test_le (r : Restore G J K I κ) (a : V) (h h' : V → ℝ)
    (hh : ∀ x, 0 ≤ h x) (hly : h ≤ h') {p t : ℝ}
    (hp : amount G K h a ∅ ≤ p) (ht : 0 ≤ t)
    (F : Counts E → ℝ) (ho : Observes I F) (hf : ∀ n, 0 ≤ F n ∧ F n ≤ t) :
    test G K a h F ≤ test G J a h' F + κ*p*t := by
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp r.price_nonneg) ht))
  simp only [test,amount,row,remaining_empty,mul_sum,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have he := r.observe_le (pair a x) le_rfl ht F ho hf
  apply (mul_le_mul_of_nonneg_left he (hh x)).trans
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (hly x)
    (observe_nonneg _ _ _ r.full fun n => (hf n).1)) (le_of_eq (by ring))

variable {U : E → ℝ} {a v : V} {h h' h₀ u : V → ℝ} {p t M ε : ℝ}

theorem FromMark.restore (g : FromMark G J U v h' u O t ε)
    (r : Restore G J K (fun e => ¬ O e) κ)
    (hh : ∀ x, 0 ≤ h x) (hly : h ≤ h') (ht : amount G K h v ∅ ≤ t) :
    FromMark G K U v h u O t (ε+κ) := by
  intro F ho hf
  apply (r.test_le _ _ _ hh hly ht zero_le_one F ho hf).trans
  exact (add_le_add (g _ ho hf) le_rfl).trans_eq (by ring)

theorem ToMark.restore (g : ToMark G J U a v u O p t M ε)
    (r : Restore G J K (fun e => ¬ O e) κ)
    (hp : correlation G K (pair a v) ≤ p) (ht : 0 ≤ t) :
    ToMark G K U a v u O p t M (ε+κ) := by
  intro F ho hf
  apply (r.observe_le _ hp ht F ho hf).trans
  exact (add_le_add (g _ ho hf) le_rfl).trans_eq (by ring)

theorem Front.restore {J₀ : E → ℝ} (g : Front G J J₀ U a v h₀ u I O p t ε)
    (r : Restore G J K (fun e => ¬ I e ∨ ¬ O e) κ)
    (hp : correlation G K (pair a v) ≤ p) (ht : 0 ≤ t) :
    Front G K J₀ U a v h₀ u I O p t (ε+κ) := by
  intro F ho hf
  have hr : Observes (fun e => ¬ I e ∨ ¬ O e) (fun n => F n n) :=
    fun n m hnm => ho n n m m (fun e he => hnm e (.inl he)) (fun e he => hnm e (.inr he))
  apply (r.observe_le _ hp ht _ hr (fun n => hf n n)).trans
  exact (add_le_add (g _ ho hf) le_rfl).trans_eq (by ring)

end
end IsingCurrent.Price
