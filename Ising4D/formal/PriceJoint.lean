import Ising4D.formal.PriceMark

/-!
# Joint upper comparisons with the earlier survival factor

The outer integral has mass at most p. Any error δ in the comparison
of the second law therefore costs at most p q δ, where q is its own
visit weight. It is legitimate to let the second law depend on the
entire first component. The inner disconnection factor M(S) remains
inside the reference integral for arbitrary joint tests.
-/

namespace IsingCurrent.Price

noncomputable section

open Finset Ordered HitSquare
open scoped Classical

variable {V : Type*} [Fintype V]

def regionProduct (ρ ν : Set V → ℝ) (f : Set V → Set V → ℝ) : ℝ :=
  integral ρ (fun S => integral ν (f S))

/-- Equation (Kapprox) after the marked restriction. -/
def First (μ : View V → ℝ) (ρ ν : Set V → ℝ) (p ε : ℝ) : Prop :=
  ∀ f : Set V → Set V → ℝ, (∀ S H, 0 ≤ f S H ∧ f S H ≤ 1) →
    integral μ (fun t => f t.2.1 t.2.2) ≤ p * (regionProduct ρ ν f + ε)

/-- Equation (Lapprox) at every retained first observation. -/
def Second (μ : View V → ℝ) (W : View V → View V → ℝ)
    (M ν : Set V → ℝ) (q δ : ℝ) : Prop :=
  ∀ t, μ t ≠ 0 → ∀ f : Set V → ℝ, (∀ H, 0 ≤ f H ∧ f H ≤ 1) →
    integral (W t) (fun u => f u.2.2) ≤ q * (M t.2.1 * integral ν f + δ)

def jointI (μ : View V → ℝ) (W : View V → View V → ℝ)
    (f : Set V → Set V → Set V → ℝ) : ℝ :=
  integral μ (fun t => integral (W t) (fun u => f t.2.1 t.2.2 u.2.2))

def jointII (μ : View V → ℝ) (R : View V → ℝ)
    (f : Set V → Set V → ℝ) : ℝ :=
  integral μ (fun t => R t * f t.2.1 t.2.2)

variable {μ : View V → ℝ} {W : View V → View V → ℝ} {R : View V → ℝ}
    {ρ ν M : Set V → ℝ} {p q ε δ Q : ℝ}

theorem integral_unit {α : Type*} [Fintype α] {w : α → ℝ}
    (hw : ∀ s, 0 ≤ w s) (hs : (∑ s, w s) ≤ 1)
    {f : α → ℝ} (hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1) :
    0 ≤ integral w f ∧ integral w f ≤ 1 :=
  ⟨sum_nonneg fun s _ => mul_nonneg (hw s) (hf s).1,
    (sum_le_sum fun s _ => mul_le_of_le_one_right (hw s) (hf s).2).trans hs⟩

theorem First.with_slack (hA : First μ ρ ν p ε) (hμ : ∀ t, 0 ≤ μ t)
    (hm : (∑ t, μ t) ≤ p) (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (f : Set V → Set V → ℝ) (hf : ∀ S H, 0 ≤ f S H ∧ f S H ≤ 1)
    (L : View V → ℝ) (hL : ∀ t, μ t ≠ 0 → L t ≤ q * (f t.2.1 t.2.2 + δ)) :
    integral μ L ≤ p * q * (regionProduct ρ ν f + (ε + δ)) := by
  calc
    _ ≤ ∑ t, μ t * (q * (f t.2.1 t.2.2 + δ)) := by
      refine sum_le_sum fun t _ => ?_
      by_cases ht : μ t = 0
      · simp [ht]
      · exact mul_le_mul_of_nonneg_left (hL t ht) (hμ t)
    _ = q * (integral μ (fun t => f t.2.1 t.2.2) + (∑ t, μ t) * δ) := by
      simp only [integral,sum_mul,← sum_add_distrib,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ q * (p * (regionProduct ρ ν f + ε) + p * δ) :=
      mul_le_mul_of_nonneg_left (add_le_add (hA _ hf) (mul_le_mul_of_nonneg_right hm hδ)) hq
    _ = _ := by ring

/-- Equation (jointpriceI). F can couple all three displayed sets. -/
theorem jointpriceI (hA : First μ ρ ν p ε) (hB : Second μ W M ν q δ)
    (hμ : ∀ t, 0 ≤ μ t) (hm : (∑ t, μ t) ≤ p) (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (hM : ∀ S, 0 ≤ M S ∧ M S ≤ 1)
    (hν : ∀ H, 0 ≤ ν H) (hν1 : (∑ H, ν H) ≤ 1)
    (F : Set V → Set V → Set V → ℝ) (hF : ∀ S H L, 0 ≤ F S H L ∧ F S H L ≤ 1) :
    jointI μ W F ≤ p * q *
      (regionProduct ρ ν (fun S H => M S * integral ν (F S H)) + (ε + δ)) := by
  refine hA.with_slack hμ hm hq hδ _ ?_ _ (fun t ht => hB t ht _ (hF _ _))
  intro S H
  have hh := integral_unit hν hν1 (hF S H)
  exact ⟨mul_nonneg (hM S).1 hh.1,
    (mul_le_of_le_one_right (hM S).1 hh.2).trans (hM S).2⟩

/-- Equation (jointpriceII). The external data determining R and F can
be frozen. The bound on R concerns only the supported first triples. -/
theorem jointpriceII (hA : First μ ρ ν p ε)
    (hR : ∀ t, μ t ≠ 0 → R t ≤ M t.2.1 + δ)
    (hμ : ∀ t, 0 ≤ μ t) (hm : (∑ t, μ t) ≤ p) (hδ : 0 ≤ δ)
    (hM : ∀ S, 0 ≤ M S ∧ M S ≤ 1)
    (F : Set V → Set V → ℝ) (hF : ∀ S H, 0 ≤ F S H ∧ F S H ≤ 1) :
    jointII μ R F ≤ p * (regionProduct ρ ν (fun S H => M S * F S H) + (ε + δ)) := by
  have h := hA.with_slack hμ hm zero_le_one hδ (fun S H => M S * F S H)
    (fun S H => ⟨mul_nonneg (hM S).1 (hF S H).1,
      (mul_le_of_le_one_right (hM S).1 (hF S H).2).trans (hM S).2⟩)
    (fun t => R t * F t.2.1 t.2.2) (fun t ht => by
      rw [one_mul]
      apply (mul_le_mul_of_nonneg_right (hR t ht) (hF _ _).1).trans
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_of_le_one_right hδ (hF _ _).2))
  simpa only [mul_one] using h

theorem regionProduct_factor (ρ ν M f : Set V → ℝ) :
    regionProduct ρ ν (fun S H => M S * f H) = integral ρ M * integral ν f := by
  unfold regionProduct integral
  rw [sum_mul]
  refine sum_congr rfl fun S _ => ?_
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

def singleInverse (ν : Set V → ℝ) (L : Set V) : ℝ := integral ν (fun H => price H L)

def pairInverse (ν : Set V → ℝ) : ℝ := integral ν (fun H => integral ν (price H))

theorem singleInverse_nonneg (hν : ∀ H, 0 ≤ ν H) (L : Set V) : 0 ≤ singleInverse ν L :=
  sum_nonneg fun H _ => mul_nonneg (hν H) (price_bounds _ _).1

theorem pairInverse_nonneg (hν : ∀ H, 0 ≤ ν H) : 0 ≤ pairInverse ν :=
  sum_nonneg fun H _ => mul_nonneg (hν H)
    (sum_nonneg fun L _ => mul_nonneg (hν L) (price_bounds _ _).1)

/-- Taking out the earlier factor is legitimate once the test ignores
the earlier set. This is used only after the two comparisons. -/
theorem jointpriceI_factor (hA : First μ ρ ν p ε) (hB : Second μ W M ν q δ)
    (hμ : ∀ t, 0 ≤ μ t) (hm : (∑ t, μ t) ≤ p) (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (hM : ∀ S, 0 ≤ M S ∧ M S ≤ 1)
    (hν : ∀ H, 0 ≤ ν H) (hν1 : (∑ H, ν H) ≤ 1) (he : integral ρ M ≤ Q) :
    jointI μ W (fun _ H L => price H L) ≤
      p * q * (Q * pairInverse ν + (ε + δ)) := by
  have hp := (sum_nonneg fun t _ => hμ t).trans hm
  have h := jointpriceI hA hB hμ hm hq hδ hM hν hν1 (fun _ H L => price H L)
    (fun _ => price_bounds)
  rw [regionProduct_factor] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right he (pairInverse_nonneg hν)) le_rfl) (mul_nonneg hp hq))

theorem jointpriceII_factor (hA : First μ ρ ν p ε)
    (hR : ∀ t, μ t ≠ 0 → R t ≤ M t.2.1 + δ)
    (hμ : ∀ t, 0 ≤ μ t) (hm : (∑ t, μ t) ≤ p) (hδ : 0 ≤ δ)
    (hM : ∀ S, 0 ≤ M S ∧ M S ≤ 1)
    (hν : ∀ H, 0 ≤ ν H) (he : integral ρ M ≤ Q) (L : Set V) :
    jointII μ R (fun _ H => price H L) ≤ p * (Q * singleInverse ν L + (ε + δ)) := by
  have hp := (sum_nonneg fun t _ => hμ t).trans hm
  have h := jointpriceII hA hR hμ hm hδ hM (fun _ H => price H L)
    (fun _ H => price_bounds H L)
  rw [regionProduct_factor] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right he (singleInverse_nonneg hν L)) le_rfl) hp)

end
end IsingCurrent.Price
