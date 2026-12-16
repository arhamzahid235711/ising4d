import Ising4D.formal.MarkTotals

/-!
# Assembly of the complementary marked tests

Only the two one-sided endpoint tests use the individual terminals.
The lower comparison uses the total site mass and may pay an additional
two-pole loss. The charge of a discarded mark is paid only once in
the error sum.
-/

namespace IsingLattice.Charges
noncomputable section
open IsingCurrent IsingCurrent.Endpoint FreeEndpoint Finset
open scoped Classical

variable {β ξ I w₀ κ α γ θ η : ℝ} {R P N n r : ℕ} {S : Finset Site} {c d : S}
  {f : Site → ℝ}

def UpperMark (β w₀ κ : ℝ) (S : Finset Site) (c d z : S) (f : Site → ℝ) : Prop :=
  atMark β S c d z f ≤ w₀ * poleWeight β c.val d.val z.val * ref β f +
    κ * poleWeight β c.val d.val z.val

def LowerMark (β w₀ α γ : ℝ) (S : Finset Site) (c d z : S) (r : ℕ) : Prop :=
  w₀ * poleWeight β c.val d.val z.val -
    siteMass (spinGraph S) (fun _ => β) (chi β)⁻¹ c d z ≤
    α * poleWeight β c.val d.val z.val + γ * lossWeight β c.val d.val r z.val

theorem total_upper_mark (hβ : 0 ≤ β) (hs : Summable (G β))
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) (z : S)
    (hu : admissible β ξ c.val d.val R N z.val → UpperMark β w₀ κ S c d z f) :
    atMark β S c d z f ≤
      w₀ * retainedPole β ξ c.val d.val R N z.val * ref β f +
      (κ * retainedPole β ξ c.val d.val R N z.val + excludedPole β ξ c.val d.val R N z.val) := by
  by_cases h : admissible β ξ c.val d.val R N z.val
  · simpa [retainedPole,excludedPole,h] using hu h
  · simpa [retainedPole,excludedPole,h] using atMark_pole hβ hs c d z h0 h1

theorem total_lower_mark (hβ : 0 ≤ β) (z : S)
    (hl : admissible β ξ c.val d.val R N z.val → LowerMark β w₀ α γ S c d z r) :
    w₀ * retainedPole β ξ c.val d.val R N z.val -
      siteMass (spinGraph S) (fun _ => β) (chi β)⁻¹ c d z ≤
      α * retainedPole β ξ c.val d.val R N z.val +
      γ * retainedLoss β ξ c.val d.val R N r z.val := by
  by_cases h : admissible β ξ c.val d.val R N z.val
  · simpa [LowerMark,retainedPole,retainedLoss,h] using hl h
  · simpa [retainedPole,retainedLoss,h] using
      site_nonneg (spinGraph S) (fun _ => β) (chi β)⁻¹ c d z (fun _ => hβ)

/-- Numerical budgets for the separated-root cancellation. -/
def MarkCosts (β I ξ w₀ κ α γ θ η : ℝ) (R P N n r : ℕ) : Prop :=
  (w₀ + 2*κ)*exteriorSq β R + 2*badCost β I ξ R P N n ≤ θ ∧
  (κ+α)*exteriorSq β R + badCost β I ξ R P N n + γ*markLossCost β I R r ≤ η

theorem MarkRegion.assemble (h : MarkRegion ξ c.val d.val R P N n)
    (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hw : 0 ≤ w₀) (hk : 0 ≤ κ) (ha : 0 ≤ α) (hg : 0 ≤ γ)
    (hc : MarkCosts β I ξ w₀ κ α γ θ η R P N n r)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    (hu : ∀ z : S, admissible β ξ c.val d.val R N z.val → UpperMark β w₀ κ S c d z f)
    (hv : ∀ z : S, admissible β ξ c.val d.val R N z.val →
      UpperMark β w₀ κ S c d z (fun x => 1-f x))
    (hl : ∀ z : S, admissible β ξ c.val d.val R N z.val → LowerMark β w₀ α γ S c d z r) :
    MarkBounds β S c d f θ η := by
  refine ⟨fun z => w₀ * retainedPole β ξ c.val d.val R N z.val,
    fun z => κ * retainedPole β ξ c.val d.val R N z.val + excludedPole β ξ c.val d.val R N z.val,
    fun z => α * retainedPole β ξ c.val d.val R N z.val + γ * retainedLoss β ξ c.val d.val R N r z.val,
    fun z => total_upper_mark hβ hs h0 h1 z (hu z),
    fun z => total_upper_mark hβ hs (fun x => sub_nonneg.mpr (h1 x))
      (fun x => sub_le_self _ (h0 x)) z (hv z),
    fun z => total_lower_mark hβ z (hl z),
    sum_nonneg fun z _ => add_nonneg (mul_nonneg ha (retainedPole_nonneg hβ z.val))
      (mul_nonneg hg (retainedLoss_nonneg hβ r z.val)),?_⟩
  have hp := sum_retained (ξ := ξ) (c := c.val) (d := d.val) (R := R) (N := N) hβ hs S
  have he := h.sum_excluded hβ hs hir S
  have hl' := h.sum_retained_loss hβ hs hir r S
  simp only [sum_add_distrib,← mul_sum]
  constructor
  · linarith only [hc.1,he,mul_le_mul_of_nonneg_left hp (show 0 ≤ w₀+2*κ by positivity)]
  · linarith only [hc.2,he,mul_le_mul_of_nonneg_left hp (add_nonneg hk ha),
      mul_le_mul_of_nonneg_left hl' hg]

end
end IsingLattice.Charges
