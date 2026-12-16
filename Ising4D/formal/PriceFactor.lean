import Ising4D.formal.PriceCut
import Ising4D.formal.PriceRows

/-!
# Two colours with arbitrary tested inner and outer events

First apply a one-colour comparison with the other current held
fixed. Its error is multiplied by the mass of that other current.
After replacement, the two reference tests still depend on the
remaining current, each on its own side. Apply the second comparison
to these functions. No conditional law is used at either step.
-/

namespace IsingCurrent.Price

noncomputable section

open Detector Finset ConnectedHit
open scoped Classical

variable {E V : Type*}

def UnitTest (F : Counts E → ℝ) : Prop := ∀ n, 0 ≤ F n ∧ F n ≤ 1

def UnitRow (μ : (Counts E → ℝ) → ℝ) : Prop :=
  ∀ F : Counts E → ℝ, UnitTest F → 0 ≤ μ F ∧ μ F ≤ 1

def RowProduct (I O : E → Prop) (μ A B : (Counts E → ℝ) → ℝ) (δ : ℝ) : Prop :=
  ∀ F H : Counts E → ℝ, Observes I F → Observes O H → UnitTest F → UnitTest H →
    |μ (fun n => F n * H n) - A F * B H| ≤ δ

theorem UnitTest.mul {F H : Counts E → ℝ} (hF : UnitTest F) (hH : UnitTest H) :
    UnitTest (fun n => F n * H n) :=
  fun n => ⟨mul_nonneg (hF n).1 (hH n).1,mul_le_one₀ (hF n).2 (hH n).1 (hH n).2⟩

theorem UnitTest.abs {F : Counts E → ℝ} (h : UnitTest F) (n : Counts E) : |F n| ≤ 1 :=
  (abs_of_nonneg (h n).1).trans_le (h n).2

theorem event_unit (P : Event E) (n : Counts E) : UnitTest (eventTest P n) := by
  intro m
  unfold eventTest
  split <;> simp

theorem local_average {P : Event E} {I : E → Prop} (hP : Uses I P)
    (μ : (Counts E → ℝ) → ℝ) :
    Observes I (fun n => μ (eventTest P n)) := by
  intro n m h
  exact congrArg μ (funext fun l => hP.eventTest n l m l h (fun _ _ => rfl))

theorem event_slice {P : Event E} {I : E → Prop} (hP : Uses I P) (n : Counts E) :
    Observes I (eventTest P n) :=
  fun r s h => hP.eventTest n r n s (fun _ _ => rfl) h

theorem avoid_mul (P Q : Event E) (n l : Counts E) :
    eventTest (avoid P Q) n l = eventTest P n l * eventTest (opposite Q) n l := by
  by_cases hp : P n l <;> by_cases hq : Q n l <;> simp [eventTest,avoid,opposite,hp,hq]

variable [Fintype E] [Fintype V] [DecidableEq V]
variable {G : Bonds E V} {J : E → ℝ} {a b : V} {h k : V → ℝ} {δ : ℝ}

theorem test_unit_row (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x)
    (ha : amount G J h a ∅ ≤ 1) : UnitRow (test G J a h) :=
  fun _ hF => test_unit _ _ _ _ hJ hh ha hF

theorem tested_iterated (hJ : ∀ e, 0 ≤ J e) (P : Event E) :
    tested G J a b h k P =
      test G J a h (fun n => test G J b k (eventTest P n)) := by
  rw [tested,average,test]
  refine sum_congr rfl fun x _ => ?_
  rw [test_order G J b k J (pair a x) _ hJ (eventTest_bound P),mul_sum]
  exact sum_congr rfl fun y _ => (mul_assoc _ _ _)

theorem test_transfer (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x)
    (ha : amount G J h a ∅ ≤ 1) (hδ : 0 ≤ δ)
    {F H : Counts E → ℝ} (hf : UnitTest F) (hg : UnitTest H)
    (he : ∀ n, |F n - H n| ≤ δ) :
    |test G J a h F - test G J a h H| ≤ δ := by
  have h₁ := test_upper G J a h hJ hh ha zero_le_one hδ hf.abs hg.abs
    (fun n => by rw [one_mul]; linarith only [(abs_le.mp (he n)).2])
  have h₂ := test_upper G J a h hJ hh ha zero_le_one hδ hg.abs hf.abs
    (fun n => by rw [one_mul]; linarith only [(abs_le.mp (he n)).1])
  exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩

theorem tested_factor (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ x, 0 ≤ k x)
    (ha : amount G J h a ∅ ≤ 1) (hb : amount G J k b ∅ ≤ 1) (hδ : 0 ≤ δ)
    {I O : E → Prop} {A B C D : (Counts E → ℝ) → ℝ}
    (hu : RowProduct I O (test G J a h) A C δ)
    (hv : RowProduct I O (test G J b k) B D δ)
    (hB : UnitRow B) (hD : UnitRow D)
    {P Q : Event E} (hp : Uses I P) (hq : Uses O Q) :
    |tested G J a b h k (avoid P Q) -
      A (fun n => B (eventTest P n)) * C (fun n => D (eventTest (opposite Q) n))| ≤ 2*δ := by
  let F := fun n => B (eventTest P n)
  let H := fun n => D (eventTest (opposite Q) n)
  have hf : UnitTest F := fun n => hB _ (event_unit P n)
  have hg : UnitTest H := fun n => hD _ (event_unit _ n)
  have h₁ := hu F H (local_average hp B) (local_average hq.opposite D) hf hg
  have h₂ := test_transfer hJ hh ha hδ
    (F := fun n => test G J b k (eventTest (avoid P Q) n))
    (fun n => test_unit_row hJ hk hb _ (event_unit _ n)) (hf.mul hg)
    (fun n => by
      change |test G J b k (eventTest (avoid P Q) n) - F n * H n| ≤ δ
      rw [show eventTest (avoid P Q) n = (fun m => eventTest P n m * eventTest (opposite Q) n m) from
        funext (avoid_mul P Q n)]
      exact hv (eventTest P n) (eventTest (opposite Q) n) (event_slice hp n) (event_slice hq.opposite n)
        (event_unit _ n) (event_unit _ n))
  rw [tested_iterated hJ,two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add h₂ h₁)

/-- The restricted disconnection factorises before division by
any disconnection mass. The exterior roots A and B may change. -/
theorem restricted_factor {K L : E → ℝ} {A B : V} {h₀ k₀ h₁ k₁ : V → ℝ}
    {r : V → ℕ} {m N d : ℕ} {C : Cut}
    (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e) (hL : ∀ e, 0 ≤ L e)
    (hh : ∀ x, 0 ≤ h x) (hk : ∀ x, 0 ≤ k x)
    (hk₀ : ∀ x, 0 ≤ k₀ x) (hk₁ : ∀ x, 0 ≤ k₁ x)
    (ha : amount G J h a ∅ ≤ 1) (hb : amount G J k b ∅ ≤ 1)
    (hb₀ : amount G K k₀ b ∅ ≤ 1) (hb₁ : amount G L k₁ B ∅ ≤ 1) (hδ : 0 ≤ δ)
    (hu : RowProduct (inside G r m) (outside G r N)
      (test G J a h) (test G K a h₀) (test G L A h₁) δ)
    (hv : RowProduct (inside G r m) (outside G r N)
      (test G J b k) (test G K b k₀) (test G L B k₁) δ)
    (hd : d ≤ m) (hN : N < C.m) :
    |restricted G J a b h k r d C -
       localJ G K a b h₀ k₀ r d * tested G L A B h₁ k₁ (opposite (Exterior G r C))| ≤ 2*δ := by
  rw [restricted,← tested_local,tested_iterated hK,tested_iterated hL]
  exact tested_factor hJ hh hk ha hb hδ hu hv
    (test_unit_row hK hk₀ hb₀) (test_unit_row hL hk₁ hb₁)
    (uses_local G r d m a b hd) (uses_exterior G r C N hN)

end
end IsingCurrent.Price
