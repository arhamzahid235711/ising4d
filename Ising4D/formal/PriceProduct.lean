import Ising4D.formal.PriceRestore

/-!
# Applying a joint product bound at a retained mark

All supports in ProductGap are the allowed observation sets. The
arguments of Front and ToMark are instead the forbidden path sets.
The complementary predicates appear explicitly in each application.
-/

namespace IsingCurrent.Price

noncomputable section

open Finset CurrentSwitch ConnectedHit Simultaneous Ordered
open scoped Classical

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]

/-- One-sided consequence of joint mixing, with arbitrary nonnegative
bounded tests. Weights include both endpoint and root masks. -/
def ProductGap (G : Bonds E V) (J K L : E → ℝ) (a b : V) (h h₀ k : V → ℝ)
    (I O : E → Prop) (ε : ℝ) : Prop :=
  ∀ {t : ℝ}, 0 ≤ t → ∀ F : Counts E → Counts E → ℝ, PairObserves I O F →
    (∀ n m, 0 ≤ F n m ∧ F n m ≤ t) →
    test G J a h (fun n => F n n) ≤
      test G K a h₀ (fun n => test G L b k (F n)) + t*ε

/-- A fixed terminal in prescribed units. -/
def pin (v : V) (p : ℝ) : V → ℝ := fun x => if x = v then p⁻¹ else 0

theorem test_pin (G : Bonds E V) (J : E → ℝ) (a v : V) (p : ℝ) (F : Counts E → ℝ) :
    test G J a (pin v p) F = p⁻¹ * observe G J (pair a v) F := by
  simp [test,pin,ite_mul]

theorem test_pin_flip (G : Bonds E V) (J : E → ℝ) (a v : V) (p : ℝ) (F : Counts E → ℝ) :
    test G J a (pin v p) F = test G J v (pin a p) F := by
  rw [test_pin,test_pin,pair_comm]

theorem test_weights (G : Bonds E V) (J : E → ℝ) (a : V) (c : ℝ) (h : V → ℝ)
    (F : Counts E → ℝ) :
    test G J a (fun x => c*h x) F = c * test G J a h F := by
  simp only [test,mul_sum,mul_assoc]

variable {G : Bonds E V} {J K L U : E → ℝ} {a b v : V} {h h₀ k u : V → ℝ}
variable {I O I' O' : E → Prop} {ε δ t p : ℝ}

theorem ProductGap.restrict (g : ProductGap G J K L a b h h₀ k I O ε)
    (hi : ∀ e, I' e → I e) (ho : ∀ e, O' e → O e) :
    ProductGap G J K L a b h h₀ k I' O' ε :=
  fun ht F hr => g ht F (fun n m n' m' hn hm =>
    hr n m n' m' (fun e he => hn e (hi e he)) (fun e he => hm e (ho e he)))

theorem ProductGap.inner (g : ProductGap G J K L a b h h₀ k I O ε)
    (hK : ∀ e, 0 ≤ K e) (hh₀ : ∀ x, 0 ≤ h₀ x)
    (hm : amount G L k b ∅ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (F : Counts E → ℝ) (ho : Observes I F)
    (hf : ∀ n, 0 ≤ F n ∧ F n ≤ t) : test G J a h F ≤ test G K a h₀ F + t*ε := by
  have h' := g ht (fun n _ => F n) (fun n _ n' _ he _ => ho n n' he) (fun n _ => hf n)
  simp only [test_const,test_scale] at h'
  exact h'.trans (add_le_add (mul_le_of_le_one_left
    (test_nonneg _ _ _ _ hK hh₀ (fun n => (hf n).1)) hm) le_rfl)

/-- The reference row on the last graph need only be bounded by one.
Scaling by t converts the endpoint rule into the original units. -/
theorem ProductGap.from_mark (g : ProductGap G J K L v b h u k (fun e => ¬ O e) O' δ)
    (hK : ∀ e, 0 ≤ K e) (hu : ∀ x, 0 ≤ u x)
    (hm : amount G L k b ∅ ≤ 1)
    (ht : 0 ≤ t) :
    FromMark G J K v (fun x => t*h x) u O t δ := by
  intro F ho hf
  rw [test_weights]
  have hh := g.inner hK hu hm zero_le_one F ho hf
  rw [one_mul] at hh
  exact mul_le_mul_of_nonneg_left hh ht

/-- The two product inputs read opposite ends of the same av pair.
Only its full reference denominator p needs to be positive. -/
theorem ProductGap.front
    (g : ProductGap G J K U a a (pin v p) h₀ (pin v p)
      (fun e => ¬ I e) (fun e => ¬ O e) ε)
    (z : ProductGap G U U L v b (pin a p) u k (fun e => ¬ O e) O' δ)
    (hK : ∀ e, 0 ≤ K e) (hh₀ : ∀ x, 0 ≤ h₀ x) (ha : amount G K h₀ a ∅ ≤ 1)
    (hU : ∀ e, 0 ≤ U e) (hu : ∀ x, 0 ≤ u x)
    (hm : amount G L k b ∅ ≤ 1)
    (hp : 0 < p) (ht : 0 ≤ t) (hδ : 0 ≤ δ) :
    Front G J K U a v h₀ u I O p t (ε+δ) := by
  intro F hr hf
  have hg := g ht F hr hf
  rw [test_pin,← div_eq_inv_mul,div_le_iff₀ hp,mul_comm _ p] at hg
  have he (n) : test G U a (pin v p) (F n) ≤ 1 * (test G U v u (F n) + t*δ) := by
    rw [test_pin_flip,one_mul]
    exact z.inner hU hu hm ht (F n)
      (fun m m' he => hr n m n m' (fun _ _ => rfl) he) (hf n)
  have hpw (x) : 0 ≤ pin v p x := by unfold pin; split <;> positivity
  have hf₁ (n) := test_bounds G U a (pin v p) hU hpw (hf n)
  have hf₂ (n) := test_bounds G U v u hU hu (hf n)
  have hw := test_upper G K a h₀ hK hh₀ ha zero_le_one (mul_nonneg ht hδ)
    (fun n => (abs_of_nonneg (hf₁ n).1).trans_le (hf₁ n).2)
    (fun n => (abs_of_nonneg (hf₂ n).1).trans_le (hf₂ n).2) he
  exact hg.trans ((mul_le_mul_of_nonneg_left (add_le_add hw le_rfl) hp.le).trans_eq (by ring))

/-- Suppressing the earlier test leaves its actual row as a multiplier
on the leading contribution. -/
theorem Front.to_mark (g : Front G J K U a v h₀ u I O p t ε) :
    ToMark G J U a v u O p t (amount G K h₀ a ∅) ε := by
  intro F ho hf
  have h' := g (fun _ m => F m) (fun _ m _ m' _ he => ho m m' he) (fun _ m => hf m)
  rwa [test_const] at h'

end
end IsingCurrent.Price
