import Ising4D.formal.PriceSecond

/-!
# The arm starting at the mark

The exposure in remote_exchange replaces its inner counts by a
vacuum on the earlier graph, leaving the same arm and original terminal
weights outside. Only the outer counts then need a local comparison.
-/

namespace IsingCurrent.Price

noncomputable section

open Finset CurrentSwitch Ordered ConnectedHit Simultaneous
open scoped Classical

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
variable (G : Bonds E V) (J J₀ U : E → ℝ) (v : V) (h u : V → ℝ)
variable (I O : E → Prop) (L R : V → Prop)

def remotePrice : ℝ :=
  ∑ x, h x * pairW G J J₀ (pair v x) 0
    (onTotal (fun N => ¬ Separated G N L R) (fun _ _ => 1))

/-- Equation (remoteexchange), preserving all terminal weights. The
actual exterior test may inspect just a part of the exchanged set. -/
theorem exchange_test
    (hJ : ∀ e, 0 ≤ J e) (hJ₀ : ∀ e, 0 ≤ J₀ e) (hh : ∀ x, 0 ≤ h x)
    (hag : ∀ e, ¬ R (G.left e) → ¬ R (G.right e) → J e = J₀ e)
    (hi : ∀ e, ¬ I e → L (G.left e) ∨ L (G.right e))
    (ho : ∀ e, ¬ O e → R (G.left e) ∨ R (G.right e)) (hv : R v)
    (F : Counts E → Counts E → ℝ)
    (hr : PairObserves (fun e => ¬ I e) (fun e => ¬ O e) F)
    {M : ℝ} (hf : ∀ n m, |F n m| ≤ M) :
    |test G J v h (fun n => F n n) - observe G J₀ 0 (fun n => test G J v h (F n))| ≤
      2 * M * remotePrice G J J₀ v h L R := by
  let P := fun e => R (G.left e) ∨ R (G.right e)
  have hp : PairObserves (fun e => ¬ I e) P F :=
    fun n m n' m' hn hm => hr n m n' m' hn (fun e he => hm e (ho e he))
  rw [test_order G J v h J₀ 0 F hJ hf,test,remotePrice,← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (hh x),observe_eq_tsum,mul_left_comm (2*M)]
  exact mul_le_mul_of_nonneg_left
    (remote_exchange G J J₀ _ P L R v x hJ hJ₀
      (fun e he => hag e (fun h' => he (Or.inl h')) (fun h' => he (Or.inr h')))
      hi (fun _ he => he) hv F hp hf) (hh x)

/-- A local comparison for the outer arm and a crossing bound suffice
for the second single-current input of equation (Kapprox). -/
theorem back_of_exchange
    (hJ : ∀ e, 0 ≤ J e) (hJ₀ : ∀ e, 0 ≤ J₀ e) (hU : ∀ e, 0 ≤ U e)
    (hh : ∀ x, 0 ≤ h x) (hu : ∀ x, 0 ≤ u x)
    (hag : ∀ e, ¬ R (G.left e) → ¬ R (G.right e) → J e = J₀ e)
    (hi : ∀ e, ¬ I e → L (G.left e) ∨ L (G.right e))
    (ho : ∀ e, ¬ O e → R (G.left e) ∨ R (G.right e)) (hv : R v)
    {t η δ : ℝ} (he : remotePrice G J J₀ v h L R ≤ t * η)
    (hm : FromMark G J U v h u O t δ) :
    Back G J J₀ U v h u I O t (2*η+δ) := by
  intro F hr hf
  have hb (n m) : |F n m| ≤ 1 := (abs_of_nonneg (hf n m).1).trans_le (hf n m).2
  have he' := (le_abs_self _).trans (exchange_test G J J₀ v h I O L R hJ hJ₀ hh
    hag hi ho hv F hr hb)
  have hah (n) := test_bounds G J v h hJ hh (hf n)
  have hau (n) := test_bounds G U v u hU hu (hf n)
  have hu' (n) := (abs_of_nonneg (hau n).1).trans_le (hau n).2
  have hf' (n) := (abs_of_nonneg (hah n).1).trans_le (hah n).2
  have hg (n) : |t * (test G U v u (F n) + δ)| ≤ |t| * (amount G U u v ∅ * 1 + |δ|) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (hu' n) le_rfl))
      (abs_nonneg _)
  have hh' := observe_mono G J₀ 0 hJ₀ hf' hg
    (fun n => hm (F n) (fun x y hxy => hr n x n y (fun _ _ => rfl) hxy) (hf n))
  rw [observe_const_mul,observe_add _ _ _ _ _ hu' (fun _ => le_rfl),observe_const,
    correlation_zero _ _ hJ₀,one_mul] at hh'
  calc
    _ ≤ 2*1 * remotePrice G J J₀ v h L R +
        observe G J₀ 0 (fun n => test G J v h (F n)) := sub_le_iff_le_add.mp he'
    _ ≤ 2*1 * (t*η) + t * (observe G J₀ 0 (fun n => test G U v u (F n)) + δ) :=
      add_le_add (mul_le_mul_of_nonneg_left he (by norm_num)) hh'
    _ = _ := by ring

end
end IsingCurrent.Price
