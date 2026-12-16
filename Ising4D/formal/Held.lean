import Ising4D.formal.PriceRows
import Ising4D.formal.PriceSandwich

/-!
# Single-arm comparisons inside a joint disconnection test

Hold one current fixed and integrate the other. First change the
deterministic terminal into the full susceptibility weight. Then
change the other arm. Only the unchanged weighted row and the new
weighted rows need to have mass at most one. The joint detector need
not be a product of one-current events.
-/

namespace IsingCurrent.Price
noncomputable section

open Finset CurrentSwitch ConnectedHit Detector
open scoped Classical

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]

/-- An upper comparison of unnormalised one-current rows. -/
def Held (G : Bonds E V) (J K : E → ℝ) (a : V) (h h' : V → ℝ) (I : E → Prop) (δ : ℝ) :
    Prop :=
  ∀ {t : ℝ}, 0 ≤ t → ∀ F : Counts E → ℝ, Observes I F →
    (∀ n, 0 ≤ F n ∧ F n ≤ t) → test G J a h F ≤ test G K a h' F + t * δ

variable {G : Bonds E V} {J K L : E → ℝ} {a b : V} {h h' h'' k k' : V → ℝ}
  {I I' : E → Prop} {δ ε : ℝ}

theorem Held.trans (h1 : Held G J K a h h' I δ) (h2 : Held G K L a h' h'' I ε) :
    Held G J L a h h'' I (δ + ε) := by
  intro t ht F ho hf
  exact (h1 ht F ho hf).trans ((add_le_add_right (h2 ht F ho hf) _).trans_eq
    (by ring)) -- the original term remains outside the second comparison

theorem Held.restrict (h1 : Held G J K a h h' I δ) (hi : ∀ e, I' e → I e) :
    Held G J K a h h' I' δ := by
  intro t ht F ho hf
  exact h1 ht F (fun n m he => ho n m (fun e h' => he e (hi e h'))) hf

theorem Held.mono (h1 : Held G J K a h h' I δ) (he : δ ≤ ε) : Held G J K a h h' I ε := by
  intro t ht F ho hf
  exact (h1 ht F ho hf).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left he ht))

theorem Held.joint (h1 : Held G J K a h h' I δ) (h2 : Held G J K b k k' I' ε)
    (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e) (hh' : ∀ x, 0 ≤ h' x)
    (hk : ∀ x, 0 ≤ k x) (hk' : ∀ x, 0 ≤ k' x)
    (ha' : amount G K h' a ∅ ≤ 1) (hb : amount G J k b ∅ ≤ 1) (hb' : amount G K k' b ∅ ≤ 1)
    (hε : 0 ≤ ε) (F : Counts E → Counts E → ℝ)
    (hleft : ∀ m, Observes I (fun n => F n m)) (hright : ∀ n, Observes I' (F n))
    (hf : ∀ n m, 0 ≤ F n m ∧ F n m ≤ 1) :
    test G J a h (fun n => test G J b k (F n)) ≤
      test G K a h' (fun n => test G K b k' (F n)) + (δ+ε) := by
  have hs : Observes I (fun n => test G J b k (F n)) :=
    fun n m he => congrArg (test G J b k) (funext fun v => hleft v n m he)
  have hb0 (n) := test_unit G J b k hJ hk hb (hf n)
  have hb1 (n) := test_unit G K b k' hK hk' hb' (hf n)
  have hm (n) : test G J b k (F n) ≤ 1 * (test G K b k' (F n) + ε) := by
    simpa only [one_mul] using h2 zero_le_one _ (hright n) (hf n)
  have hu := test_upper G K a h' hK hh' ha' zero_le_one hε
    (fun n => (abs_of_nonneg (hb0 n).1).trans_le (hb0 n).2)
    (fun n => (abs_of_nonneg (hb1 n).1).trans_le (hb1 n).2) hm
  rw [one_mul] at hu
  exact (h1 zero_le_one _ hs hb0).trans ((add_le_add_right hu _).trans_eq (by ring))

def localTest (G : Bonds E V) (a b : V) (r : V → ℕ) (d : ℕ) :
    Counts E → Counts E → ℝ :=
  onTotal (fun N => ¬ Joins G N (above G r d) a b) (fun _ _ => 1)

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem localTest_unit (G : Bonds E V) (a b : V) (r : V → ℕ) (d : ℕ)
    (n m : Counts E) :
    0 ≤ localTest G a b r d n m ∧ localTest G a b r d n m ≤ 1 := by
  unfold localTest onTotal
  split <;> simp

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem localTest_observes (G : Bonds E V) (a b : V) (r : V → ℕ) (d : ℕ)
    (hi : ∀ e, ¬ above G r d e → I e) (n : Counts E) :
    Observes I (localTest G a b r d n) := by
  intro m m' he
  have hc (e : E) (hg : ¬above G r d e) : (n+m) e = (n+m') e := by
    simp only [Pi.add_apply,he e (hi e hg)]
  have ht : Joins G (n+m) (above G r d) a b ↔ Joins G (n+m') (above G r d) a b := by
    constructor
    · exact fun hp W hw => hp W (fun e hn hi => hw e ((hc e hi) ▸ hn) hi)
    exact fun hp W hw => hp W (fun e hn hi => hw e ((hc e hi).symm ▸ hn) hi)
  simp only [localTest,onTotal,ht]

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem localTest_flip (G : Bonds E V) (a b : V) (r : V → ℕ) (d : ℕ)
    (n m : Counts E) : localTest G a b r d n m = localTest G b a r d m n := by
  have ht : Joins G (n+m) (above G r d) a b ↔ Joins G (n+m) (above G r d) b a :=
    ⟨Joins.symm,Joins.symm⟩
  simp only [localTest,onTotal,add_comm m n,ht]

theorem localJ_test (G : Bonds E V) (J : E → ℝ) (a b : V) (h k : V → ℝ)
    (r : V → ℕ) (d : ℕ) (hJ : ∀ e, 0 ≤ J e) :
    localJ G J a b h k r d = test G J a h (fun n => test G J b k (localTest G a b r d n)) := by
  refine sum_congr rfl fun x _ => ?_
  rw [test_order G J b k J (pair a x) (localTest G a b r d) hJ (onTotal_one_bound _),mul_sum]
  exact sum_congr rfl fun y _ => (mul_assoc _ _ _)

theorem localJ_flip (G : Bonds E V) (J : E → ℝ) (a b : V) (h k : V → ℝ)
    (r : V → ℕ) (d : ℕ) : localJ G J a b h k r d = localJ G J b a k h r d := by
  unfold localJ average eventMass
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  dsimp only
  rw [mul_comm (h x),pairW_comm]
  exact congrArg (fun f => k y * h x * pairW G J J (pair b y) (pair a x) f)
    (funext fun m => funext fun n => localTest_flip G a b r d n m)

theorem Held.localJ_le (h1 : Held G J K a h h' I δ) (h2 : Held G J K b k k' I' ε)
    (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e) (hh' : ∀ x, 0 ≤ h' x)
    (hk : ∀ x, 0 ≤ k x) (hk' : ∀ x, 0 ≤ k' x)
    (ha' : amount G K h' a ∅ ≤ 1) (hb : amount G J k b ∅ ≤ 1) (hb' : amount G K k' b ∅ ≤ 1)
    (hε : 0 ≤ ε) (r : V → ℕ) (d : ℕ)
    (hi : ∀ e, ¬above G r d e → I e) (hi' : ∀ e, ¬above G r d e → I' e) :
    localJ G J a b h k r d ≤ localJ G K a b h' k' r d + (δ+ε) := by
  rw [localJ_test _ _ _ _ _ _ _ _ hJ,localJ_test _ _ _ _ _ _ _ _ hK]
  refine h1.joint h2 hJ hK hh' hk hk' ha' hb hb' hε (localTest G a b r d)
    (fun m => ?_) (localTest_observes G a b r d hi') (localTest_unit G a b r d)
  rw [show (fun n => localTest G a b r d n m) = localTest G b a r d m by
    exact funext (fun n => localTest_flip _ _ _ _ _ _ _)]
  exact localTest_observes G b a r d hi m

end
end IsingCurrent.Price
