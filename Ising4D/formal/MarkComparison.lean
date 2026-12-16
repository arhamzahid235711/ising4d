import Ising4D.formal.MarkAssembly

/-!
# The finite marks sufficient for the exterior comparison

An arbitrarily small additive error in each retained price is harmless.
It is multiplied by a pole and summed at fixed temperature before the
limit. The upper and lower tests have separate quantifiers.
-/

namespace IsingLattice.Charges
noncomputable section
open FreeEndpoint Finset Filter

variable {β ξ I w₀ κ α γ θ η : ℝ} {R P N n r : ℕ} {c d : Site}
  {f : Site → ℝ}

/-- Uniform over retained marks within each volume. -/
def UniformUpper (β ξ w₀ κ : ℝ) (c d : Site) (R N : ℕ) (f : Site → ℝ) : Prop :=
  ∀ u : ℝ, 0 < u → ∀ᶠ S : Finset Site in atTop, ∀ a b : S, a.val = c → b.val = d →
    ∀ z : S, admissible β ξ c d R N z.val → UpperMark β w₀ (κ+u) S a b z f

def UniformLower (β ξ w₀ α γ : ℝ) (c d : Site) (R N r : ℕ) : Prop :=
  ∀ u : ℝ, 0 < u → ∀ᶠ S : Finset Site in atTop, ∀ a b : S, a.val = c → b.val = d →
    ∀ z : S, admissible β ξ c d R N z.val → LowerMark β w₀ (α+u) γ S a b z r

theorem MarkCosts.slack (h : MarkCosts β I ξ w₀ κ α γ θ η R P N n r)
    {v : ℝ} (hv : 0 < v) :
    ∃ u : ℝ, 0 < u ∧ MarkCosts β I ξ w₀ (κ+u) (α+u) γ (θ+v) (η+v) R P N n r := by
  let E := exteriorSq β R
  have hE : 0 < 2*|E|+1 := by positivity
  obtain ⟨u,hu,he⟩ : ∃ u : ℝ, 0 < u ∧ u*(2*|E|+1) = v :=
    ⟨v/(2*|E|+1),by positivity,div_mul_cancel₀ _ hE.ne'⟩
  have h' : 2*u*exteriorSq β R ≤ v := by
    change 2*u*E ≤ v
    linarith only [hu,he,mul_le_mul_of_nonneg_left (le_abs_self E) hu.le]
  exact ⟨u,hu,by constructor <;> linarith only [h.1,h.2,h']⟩

theorem MarkRegion.marked (h : MarkRegion ξ c d R P N n)
    (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hw : 0 ≤ w₀) (hk : 0 ≤ κ) (ha : 0 ≤ α) (hg : 0 ≤ γ)
    (hc : MarkCosts β I ξ w₀ κ α γ θ η R P N n r)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    (hu : UniformUpper β ξ w₀ κ c d R N f)
    (hv : UniformUpper β ξ w₀ κ c d R N (fun x => 1-f x))
    (hl : UniformLower β ξ w₀ α γ c d R N r) :
    MarkedAt β c d f θ η := by
  intro v hpos
  obtain ⟨u,hp,hc'⟩ := hc.slack hpos
  filter_upwards [hu u hp,hv u hp,hl u hp] with S hU hV hL a b hae hbe
  subst c d
  exact h.assemble hβ hs hir hw (add_nonneg hk hp.le) (add_nonneg ha hp.le) hg hc' h0 h1
    (hU a b rfl rfl) (hV a b rfl rfl) (hL a b rfl rfl)

end
end IsingLattice.Charges
