import Ising4D.formal.PriceLeg

/-!
# Recovering the two local tests from single-current products

The first product is used with both restrictions of one arm. On the
second pair only the restriction around the mark is read. All estimates
there are required uniformly over specified erasures in the inner box.
-/

namespace IsingCurrent.Price

noncomputable section

open Finset CurrentSwitch ConnectedHit Simultaneous Ordered Detector
open scoped Classical

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
variable {G : Bonds E V} {J J₀ U : E → ℝ} {a b v : V} {h h₀ k k₀ u : V → ℝ}
  {I O : E → Prop} {p t ε κ ξ η : ℝ}

theorem legs_cap (g : Reversed G U a v u O p ε) (z : Outgoing G U v h u O t ε)
    (hJ : ∀ e, 0 ≤ J e) (hle : J ≤ U) : legs G J a v h ≤ p*t :=
  mul_le_mul (g.bound hJ hle) (z.cap hJ hle)
    (amount_nonneg _ _ _ _ _ hJ z.nonneg) g.positive.le

/-- Equation (Kapprox) with the main and error terms in ambient
units. The product q retains both observed ends including all their
dependence. The inner vacuum comes from exchanging the second leg. -/
theorem first_of_products
    (g : Reversed G U a v u O p ε) (z : Outgoing G U v h u O t ε) (hε : 0 ≤ ε)
    (h₀pos : ∀ x, 0 ≤ h₀ x) (ha : amount G J₀ h₀ a ∅ ≤ 1)
    (r : Restore G J₀ J (fun e => ¬ I e ∨ ¬ O e) κ)
    (s : Restore G U J (fun e => ¬ O e) ξ)
    (q : ProductGap G J₀ J₀ U a a (pin v p) h₀ (pin v p)
      (fun e => ¬ I e) (fun e => ¬ O e) ε)
    (L R : V → Prop)
    (hag : ∀ e, ¬ R (G.left e) → ¬ R (G.right e) → J e = J₀ e)
    (hi : ∀ e, ¬ I e → L (G.left e) ∨ L (G.right e))
    (ho : ∀ e, ¬ O e → R (G.left e) ∨ R (G.right e)) (hv : R v)
    (hη : 0 ≤ η) (he : remotePrice G J J₀ v h L R ≤ t*η) :
    First (markedLaw G J a v h I O)
      (earlier G J₀ a h₀ I) (remote G U v u u O) (p*t)
        (ε+ε+κ + (2*η + (ε+ξ))) :=
  first_of_split G J J₀ U a v h h₀ u I O _ _ _ _ s.nonneg r.full g.nonneg
    z.nonneg h₀pos g.weight ha g.mass (z.cap s.nonneg s.le) g.positive.le
    (add_nonneg (mul_nonneg zero_le_two hη) (add_nonneg hε s.price_nonneg))
    (g.front hε z.price h₀pos ha r s.le q)
    (back_of_exchange G J J₀ U v h u I O L R s.nonneg r.full g.nonneg z.nonneg
      g.weight hag hi ho hv he (z.from_mark hε g.weight s))

/-- An earlier local component is contained in the part deleted from
the second law. This holds for each supported observation. -/
theorem marked_earlier (r : V → ℕ) (d : ℕ) (L : Set V) (ha : r a ≤ d)
    (hl : {x | r x ≤ d} ⊆ L) (w : View V)
    (hw : markedLaw G J a v h (above G r d) O w ≠ 0) :
    w.2.1 ⊆ w.1 ∩ L ∧ w.2.1 ⊆ {x | r x ≤ d} := by
  have hs := (marked_support G J a v h (above G r d) O ∅ w hw).1
  have hsub : w.2.1 ⊆ {x | r x ≤ d} := by
    unfold markedLaw at hw
    rw [atMark,if_pos (atMark_mem hw)] at hw
    obtain ⟨N,rfl⟩ := law_support G J a v h _ O ∅ w hw
    exact fun z hz => local_height G r a d ha N z hz
  exact ⟨fun x hx => ⟨hs hx,hl (hsub hx)⟩,hsub⟩

/-- Equation (Lapprox) with uniform deterministic restoration data. The
first comparison is needed on J₀−A only for A inside the earlier ball.
The later erasure D, containing A, need not be local there. -/
theorem second_of_products
    (g : Reversed G U b v u O p ε) (z : Outgoing G U v k u O t ε) (hε : 0 ≤ ε)
    (hJ : ∀ e, 0 ≤ J e) (hJ₀ : ∀ e, 0 ≤ J₀ e)
    (hk₀ : ∀ x, 0 ≤ k₀ x) (hb : amount G J₀ k₀ b ∅ ≤ 1)
    (r : V → ℕ) (d : ℕ) (L : Set V) (ha : r a ≤ d)
    (hl : {x | r x ≤ d} ⊆ L) (hκ : 0 ≤ κ) (hξ : 0 ≤ ξ)
    (hs : ∀ D : Set V, D ⊆ L →
      Restore G U (eraseSites G D J) (fun e => ¬ O e) ξ)
    (hr : ∀ D : Set V, D ⊆ L → ∀ A : Set V, A ⊆ D → A ⊆ {x | r x ≤ d} →
      Restore G (eraseSites G A J₀) (eraseSites G D J) (fun e => ¬ O e) κ)
    (hq : ∀ A : Set V, A ⊆ {x | r x ≤ d} → b ∉ A → v ∉ A →
      ProductGap G (eraseSites G A J₀) (eraseSites G A J₀) U b b
        (pin v p) (terminalWeight k₀ A b) (pin v p) (fun _ => False) (fun e => ¬ O e) ε) :
    Second (markedLaw G J a v h (above G r d) O)
      (laterLaw G J b v k (above G r d) O L) (amount G J₀ k₀ b) (remote G U v u u O)
        (p*t) (ε+ε+κ + (ε+ξ)) := by
  refine second_of_split G J U b v k u _ O p t _ _ _ L _ hJ g.nonneg
    z.nonneg g.weight g.mass (amount_unit G J₀ b k₀ hJ₀ hk₀ hb) g.positive.le z.price
    (add_nonneg (add_nonneg hε hε) hκ) (add_nonneg hε hξ) ?_
  intro w hw hbw hvw
  obtain ⟨hA,ha'⟩ := marked_earlier r d L ha hl w hw
  have hR := hr (w.1 ∩ L) Set.inter_subset_right w.2.1 hA ha'
  have hS := hs (w.1 ∩ L) Set.inter_subset_right
  have hz := z.mask (w.1 ∩ L) b
  refine ⟨hz.cap hS.nonneg hS.le,?_,hz.from_mark hε g.weight hS⟩
  rw [← amount_mask]
  apply g.to_mark (I := fun _ => True) hε z.price (terminalWeight_nonneg hk₀ _ _)
    _ hR hS.le
  · exact ProductGap.restrict (hq _ ha' (fun h => hbw (hA h)) (fun h => hvw (hA h)))
      (fun _ h => h trivial) (fun _ h => h)
  · rw [amount_mask]
    exact (amount_unit G J₀ b k₀ hJ₀ hk₀ hb w.2.1).2

end
end IsingCurrent.Price
