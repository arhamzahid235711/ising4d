import Ising4D.formal.PriceProduct
import Ising4D.formal.PriceExchange

/-!
# Product inputs for the two legs of a marked visit

The pin denominators and terminal caps are ambient quantities. The
arrival uses joint comparison followed by reversal of a two-point arm.
The departure keeps the original terminal weight as an upper bound
on every further mask. No hypothesis concerns a marked component law.
-/

namespace IsingCurrent.Price

noncomputable section

open Finset CurrentSwitch ConnectedHit Simultaneous Ordered
open scoped Classical

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]

/-- Local comparison of a two-point current viewed from v, on the
ambient graph U. The pin at a has the original denominator p. -/
structure Reversed (G : Bonds E V) (U : E → ℝ) (a v : V) (u : V → ℝ)
    (O : E → Prop) (p ε : ℝ) : Prop where
  positive : 0 < p
  nonneg : ∀ e, 0 ≤ U e
  weight : ∀ x, 0 ≤ u x
  mass : amount G U u v ∅ ≤ 1
  full : correlation G U (pair a v) ≤ p
  compare : ∃ Y, ProductGap G U U U v v (pin a p) u (pin a p) (fun e => ¬ O e) Y ε

/-- The normalized continuation rule w is on the full graph.
The actual weight h can already have a mask. -/
structure Outgoing (G : Bonds E V) (U : E → ℝ) (v : V) (h u : V → ℝ)
    (O : E → Prop) (t ε : ℝ) : Prop where
  price : 0 ≤ t
  nonneg : ∀ x, 0 ≤ h x
  compare : ∃ w, (∀ x, 0 ≤ w x) ∧ h ≤ (fun x => t * w x) ∧ amount G U w v ∅ ≤ 1 ∧
    (w = u ∨ ∃ Y, ProductGap G U U U v v w u w (fun e => ¬ O e) Y ε)

variable {G : Bonds E V} {J J₀ U : E → ℝ} {a b v : V} {h h₀ u w : V → ℝ}
    {I O : E → Prop} {p t ε κ ξ : ℝ}

theorem Reversed.pin_mass (g : Reversed G U a v u O p ε) : amount G U (pin a p) v ∅ ≤ 1 := by
  rw [← mul_one (amount _ _ _ _ _),← test_const,test_pin,observe_const,mul_one,
    pair_comm,← div_eq_inv_mul]
  exact (div_le_one g.positive).mpr g.full

theorem Reversed.bound (g : Reversed G U a v u O p ε)
    (hJ : ∀ e, 0 ≤ J e) (hle : J ≤ U) : correlation G J (pair a v) ≤ p :=
  (correlation_mono_strengths _ _ _ _ hJ hle).trans g.full

theorem Reversed.front (g : Reversed G U a v u O p ε) (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (h₀pos : ∀ x, 0 ≤ h₀ x) (ha : amount G J₀ h₀ a ∅ ≤ 1)
    (r : Restore G J₀ J (fun e => ¬ I e ∨ ¬ O e) κ)
    (hle : J ≤ U)
    (q : ProductGap G J₀ J₀ U a a (pin v p) h₀ (pin v p)
      (fun e => ¬ I e) (fun e => ¬ O e) ε) :
    Front G J J₀ U a v h₀ u I O p t (ε+ε+κ) := by
  obtain ⟨Y,hY⟩ := g.compare
  exact (q.front hY r.full h₀pos ha g.nonneg g.weight g.pin_mass g.positive ht hε).restore r
    (g.bound r.nonneg hle) ht

theorem amount_mask (G : Bonds E V) (J : E → ℝ) (h : V → ℝ) (a : V) (S : Set V) :
    amount G (eraseSites G S J) (terminalWeight h S a) a ∅ = amount G J h a S := by
  have ht := terminalRow_remaining G J S a h
  simpa only [amount,row,remaining_empty,terminalRow_eq_sum,tsum_fintype] using ht

theorem Reversed.to_mark (g : Reversed G U a v u O p ε) (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (h₀pos : ∀ x, 0 ≤ h₀ x) (ha : amount G J₀ h₀ a ∅ ≤ 1)
    (r : Restore G J₀ J (fun e => ¬ O e) κ)
    (hle : J ≤ U)
    (q : ProductGap G J₀ J₀ U a a (pin v p) h₀ (pin v p)
      (fun e => ¬ I e) (fun e => ¬ O e) ε) :
    ToMark G J U a v u O p t (amount G J₀ h₀ a ∅) (ε+ε+κ) := by
  obtain ⟨Y,hY⟩ := g.compare
  exact (q.front hY r.full h₀pos ha g.nonneg g.weight g.pin_mass g.positive ht hε).to_mark.restore
    r (g.bound r.nonneg hle) ht

theorem Outgoing.mask (z : Outgoing G U v h u O t ε) (S : Set V) (b : V) :
    Outgoing G U v (terminalWeight h S b) u O t ε := by
  obtain ⟨w,hw,hly,hm,he⟩ := z.compare
  refine ⟨z.price,terminalWeight_nonneg z.nonneg _ _,w,hw,?_,hm,he⟩
  intro x
  apply le_trans _ (hly x)
  unfold terminalWeight
  split
  · exact z.nonneg _
  · exact le_rfl

theorem Outgoing.cap (z : Outgoing G U v h u O t ε)
    (hJ : ∀ e, 0 ≤ J e) (hle : J ≤ U) : amount G J h v ∅ ≤ t := by
  obtain ⟨w,hw,hly,hm,_⟩ := z.compare
  apply le_trans _ (mul_le_of_le_one_right z.price hm)
  simp only [amount,row,remaining_empty,mul_sum,← mul_assoc]
  exact sum_le_sum fun x _ => mul_le_mul (hly x)
    (correlation_mono_strengths _ _ _ _ hJ hle) (correlation_nonneg _ _ _ hJ)
    (mul_nonneg z.price (hw x))

theorem Outgoing.from_mark (z : Outgoing G U v h u O t ε)
    (hε : 0 ≤ ε) (hu : ∀ x, 0 ≤ u x)
    (r : Restore G U J (fun e => ¬ O e) ξ) :
    FromMark G J U v h u O t (ε+ξ) := by
  obtain ⟨w,hw,hly,hm,he⟩ := z.compare
  have hc : FromMark G U U v (fun x => t * w x) u O t ε := by
    rcases he with hwu|⟨Y,hY⟩
    · subst w
      intro F _ _
      rw [test_weights]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε) z.price
    · exact hY.from_mark r.full hu hm z.price
  exact hc.restore r z.nonneg hly (z.cap r.nonneg r.le)

end
end IsingCurrent.Price
