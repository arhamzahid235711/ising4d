import Ising4D.formal.PoleLower
import Ising4D.formal.MarkComparison

/-!
# Lower interaction estimate from the averaged local price

No complementary endpoint test or upper estimate of the price is
needed here. The two endpoints are summed before applying the lower
estimate at a mark. The first limit is the thermodynamic limit at
fixed cutoffs. Only then is the arbitrary error u sent to zero.
-/

namespace IsingLattice.Charges
noncomputable section

open Finset Filter IsingCurrent IsingCurrent.Endpoint FreeEndpoint Depleted
open scoped Classical Topology

variable {β I ξ α γ w₀ : ℝ} {c d : Site} {r L J R P N n : ℕ} {S : Finset Site}

theorem siteMass_sum (hβ : 0 ≤ β) (a b : S) :
    (∑ z : S, siteMass (spinGraph S) (fun _ => β) (chi β)⁻¹ a b z) =
      finiteInteraction S β a.val b.val := by
  rw [← tested_one _ _ (embedSites S) _ _ _ (fun _ => hβ),full_in S hβ a b]
  simp only [tested,ConnectedHit.encounters,Triple.after_empty,Ordered.pairSum,palmWeight,
    one_div,sq,mul_one]

def lowerError (β I ξ w₀ α γ : ℝ) (r R P N n L J : ℕ) (b : ℝ) :=
  w₀ * poleError β I ξ R P N n L J b + α * exteriorSq β R + γ * markLossCost β I R r

theorem MarkRegion.finite_lower {a y : S} (h : MarkRegion ξ a.val y.val R P N n)
    (hβ : β ∈ Set.Icc 0 betaC) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (ha : a.val-y.val ∈ box L) (hJ : 0 < J) (hsep : 4*L ≤ J) (hN : J ≤ N)
    (hS : (box N).map (shift y.val) ⊆ S)
    (hw : 0 ≤ w₀) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hl : ∀ z : S, admissible β ξ a.val y.val R N z.val → LowerMark β w₀ α γ S a y z r)
    (b : ℝ) :
    w₀ * (infiniteBubble β - b) - lowerError β I ξ w₀ α γ r R P N n L J b ≤
      finiteInteraction S β a.val y.val := by
  have hm := sum_le_sum (s := univ) (fun z _ => total_lower_mark hβ.1 z (hl z))
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,siteMass_sum hβ.1] at hm
  have hh := h.retained_lower hβ hs hir ha hJ hsep hN hS b
  have hu := sum_retained (ξ := ξ) (c := a.val) (d := y.val) (R := R) (N := N) hβ.1 hs S
  have hz := h.sum_retained_loss hβ.1 hs hir r S
  unfold lowerError
  linarith only [hm,mul_le_mul_of_nonneg_left hh hw,mul_le_mul_of_nonneg_left hu hα,
    mul_le_mul_of_nonneg_left hz hγ]

theorem MarkRegion.interaction_lower (h : MarkRegion ξ c d R P N n)
    (hβ : β ∈ Set.Icc 0 betaC) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (ha : c-d ∈ box L) (hJ : 0 < J) (hsep : 4*L ≤ J) (hN : J ≤ N)
    (hw : 0 ≤ w₀) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hl : UniformLower β ξ w₀ α γ c d R N r) (b : ℝ) :
    w₀ * (infiniteBubble β - b) - lowerError β I ξ w₀ α γ r R P N n L J b ≤
      freeInteraction β c d ∅ := by
  have ht := Depleted.interaction_tendsto hβ.1 hs c d ∅
  simp only [survive_empty] at ht
  have hu (u : ℝ) (he : 0 < u) :
      w₀ * (infiniteBubble β - b) - lowerError β I ξ w₀ (α+u) γ r R P N n L J b ≤
        freeInteraction β c d ∅ := by
    refine ge_of_tendsto ht ?_
    filter_upwards [hl u he,eventually_site c,eventually_site d,
      eventually_ge_atTop ((box N).map (shift d))] with T hT hc hd he'
    let x : T := ⟨c,hc⟩
    let y : T := ⟨d,hd⟩
    exact MarkRegion.finite_lower (a := x) (y := y) h hβ hs hir ha hJ hsep hN he'
      hw (add_nonneg hα he.le) hγ (hT x y rfl rfl) b
  have hc : Continuous (fun u : ℝ =>
      w₀ * (infiniteBubble β - b) - lowerError β I ξ w₀ (α+u) γ r R P N n L J b) := by
    unfold lowerError
    fun_prop
  have h0 := le_of_tendsto (hc.continuousAt (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun u hpos => hu u (show u ∈ Set.Ioi (0:ℝ) from hpos))
  simpa only [add_zero] using h0

end
end IsingLattice.Charges
