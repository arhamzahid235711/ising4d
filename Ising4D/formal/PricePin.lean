import Ising4D.formal.PriceShell
import Ising4D.formal.GridTerminal

/-!
# Arbitrary inner changes for one pinned terminal

The pin is measured in units of G(y−o). The first root may be
displaced from o. The exterior root is o, so its total mass is
bounded by one. All inner deletions and bounded joint tests remain
free after choosing the volume threshold.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent Price Charges Grid PalmEstimate Filter Real
open scoped Classical

variable {S : Finset Site} {γ ξ ε A α c C : ℝ} {o y : Site} {r P : ℕ}

def PinAt (S : Finset Site) (γ : ℝ) (o y : Site) (r P : ℕ) (ε : ℝ) : Prop :=
  ∀ a b v : S, b.val = o → v.val = y → radiusAt S o a ≤ r →
    ∀ (k : bonds S → ℝ) (X : Set S), (∀ e, 0 ≤ k e) → (∀ e, k e ≤ γ) →
      (∀ e, ¬insideCut S o r e → k e = γ) → X ⊆ hitRegion S o r → a ∉ X → v ∉ X →
      ProductGap (spinGraph S) k k (fun _ => γ) a b
        (pin v (G γ (v.val-o))) (terminalWeight (palmWeight S γ) X a)
        (pin v (G γ (v.val-o))) (insideCut S o r) (outsideCut S o P) ε

def PinFamily (γ : ℝ) (r P : ℕ) (ε ξ : ℝ) : Prop :=
  ∀ o y : Site, P ≤ maxRadius (y-o) → adequate γ ξ (y-o) →
    ∀ᶠ S : Finset Site in atTop, PinAt S γ o y r P ε

theorem pin_masked (γ : ℝ) (o : Site) (a v : S) (X : Set S) (ha : a ∉ X) (hv : v ∉ X) :
    terminalWeight (fun z : S => fixedWeight γ o v.val z.val) X a =
      pin v (G γ (v.val-o)) := by
  funext x
  by_cases hx : x = v
  · subst x
    simp [terminalWeight,fixedWeight,pin,ha,hv]
  · have hy : x.val ≠ v.val := fun h => hx (Subtype.ext h)
    simp [terminalWeight,fixedWeight,pin,hx,hy]

theorem pin_at_of_comparison
    (g : Comparison γ o (fixedWeight γ o y) r r P ε) :
    ∀ᶠ S : Finset Site in atTop, PinAt S γ o y r P ε := by
  filter_upwards [g] with S hS a b v hb hv ha k X hk hub hfree hX hax hvx
  subst y
  have h : TwoEnds S o r P γ k (fun _ => γ) k X ∅ :=
    ⟨⟨hk,le_rfl,hub,hub,le_rfl,fun _ _ => rfl,fun e he => hfree e (not_le.mpr he),
      hX,Set.empty_subset _⟩,hfree,fun _ _ => rfl⟩
  have hr : radiusAt S o b ≤ r := by simp [radiusAt,hb]
  intro t ht F hf hF
  have hp := hS _ _ _ _ _ h a b ha hr t (fun _ => F) (fun _ => hf) ht
    (fun _ n m => (abs_of_nonneg (hF n m).1).trans_le (hF n m).2)
  rw [Set.union_empty] at hp
  have he : palmWeight S γ = fun _ => (chi γ)⁻¹ := by funext _; simp [palmWeight,one_div]
  have hd (j : bonds S → ℝ) (u : S) (U : Set S) (hu : u ∉ U) (hy : v ∉ U)
      (f : Counts (bonds S) → ℝ) :
      test (spinGraph S) j u (pin v (G γ (v.val-o))) f =
        terminalObserve (spinGraph S) j U u (fun z => fixedWeight γ o v.val z.val) (fun _ => f) := by
    rw [← pin_masked γ o u v U hu hy,test_terminal]
  simp only [he,hd k a X hax hvx,hd (fun _ => γ) b ∅ (by simp) (by simp),test_terminal]
  rw [add_comm]
  exact sub_le_iff_le_add.mp ((le_abs_self _).trans hp)

/-- A lower threshold at the outer scale suffices for every larger
displacement because the permitted logarithmic factor increases. -/
theorem pin_family (hA : 0 < A) (hα : 0 < α) (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ J₀ : ℝ, ∀ {r P : ℕ} {t ξ : ℝ}, 0 < t → t ≤ betaC/2 → Cutoff t P →
      1 ≤ r → r < P → J₀ ≤ log P → (log P)^α ≤ A*logGap r P →
      0 ≤ ξ → c ≤ ξ*log (2+(P:ℝ))^C →
      PinFamily (betaC-t) r P (logPrice r P) ξ := by
  obtain ⟨J₀,hJ⟩ := admissible_gap hA hα hc hC
  refine ⟨J₀,?_⟩
  intro r P t ξ ht ht' hcut hr hP hJ₀ hg hx hξ o y hy ha
  apply pin_at_of_comparison
  apply hJ o _ ht ht' hcut hr hP hJ₀ hg
  refine Or.inr (Or.inl ⟨y,hy,hξ.trans ?_,rfl⟩)
  have hl : 0 ≤ log (2+(P:ℝ)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) P])
  apply mul_le_mul ha _ (Real.rpow_nonneg hl _) (hx.trans ha)
  exact Real.rpow_le_rpow hl
    (Real.log_le_log (by positivity) (add_le_add_left (Nat.cast_le.mpr hy) _)) hC

end
end IsingLattice
