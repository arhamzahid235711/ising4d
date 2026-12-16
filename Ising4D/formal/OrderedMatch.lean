import Ising4D.formal.OrderedGrid

/-!
# Three lower interaction estimates suffice

Both ordered upper estimates apply at the separation a-b too.
The exact matching identity there gives the missing upper bound
on I(a,b). Thus the price used for each of the three pairs only
needs a separate lower estimate. The two signed errors differ.
-/

namespace IsingLattice.Charges
noncomputable section

open Finset Depleted Loss IsingCurrent.ConnectedHit
open scoped Classical

variable {β p ε δ : ℝ} {a b : Site} {B : Set Site}

theorem interaction_shift (hβ : 0 ≤ β) (hs : Summable (G β)) (a b z : Site) :
    freeInteraction β (a+z) (b+z) ∅ = freeInteraction β a b ∅ := by
  rw [freeInteraction_response hβ hs,freeInteraction_response hβ hs,mean,mean,
    ← (shiftCluster z).tsum_eq]
  simp only [ordinaryLaw_shift hβ]
  simp only [deficit,shiftCluster_apply,coe_map,freeRow_shift hβ hs]

theorem hit_shift (hβ : 0 ≤ β) (a z : Site) (P : Finset Site) :
    hitMass (ordinaryLaw β (a+z)) (shiftCluster z P) = hitMass (ordinaryLaw β a) P := by
  rw [hitMass,hitMass,← (shiftCluster z).tsum_eq]
  simp only [ordinaryLaw_shift hβ]
  simp only [shiftCluster_apply,coe_map,flag,
    Set.disjoint_image_iff (shift z).injective]

theorem second_shift (hβ : 0 ≤ β) (a b z : Site) :
    second (ordinaryLaw β (a+z)) (ordinaryLaw β (b+z)) =
      second (ordinaryLaw β a) (ordinaryLaw β b) := by
  rw [second,second,← (shiftCluster z).tsum_eq]
  simp only [ordinaryLaw_shift hβ,hit_shift hβ]

/-- The square term controls the cost of changing the marked law
to the ordinary interaction. There is no order reversal. -/
theorem interaction_of_ordered (hβ : 0 ≤ β) (hs : Summable (G β)) (a b : Site)
    (hf : mean (palmLaw β 0) (first β 0 (a-b)) ≤ p + ε)
    (hl : mean (palmLaw β 0) (last β 0 (a-b)) ≤ p + ε) :
    freeInteraction β a b ∅ ≤ p + ε +
      (G β (a-b) + second (ordinaryLaw β a) (ordinaryLaw β b)) / 2 := by
  have hi := interaction_shift hβ hs (a-b) 0 b
  have hu := second_shift hβ (a-b) 0 b
  rw [sub_add_cancel,zero_add] at hi hu
  have hc := mean_center_le hβ hs 0 (a-b)
  rw [zero_sub,G_neg hβ] at hc
  linarith only [hi,hu,hf,hl,hc,ordered_total hβ hs 0 (a-b),squareDeficit_le hβ hs (a-b) 0]

theorem signed_half (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) (B : Set Site)
    (hf : mean (palmLaw β 0) (first β 0 a) ≤ p + ε)
    (hl : mean (palmLaw β 0) (last β 0 a) ≤ p + ε)
    (ho : mean (palmLaw β 0) (omission β 0 a B) ≤ ε)
    (hi : p - δ ≤ freeInteraction β a 0 ∅) :
    let A := mean (palmLaw β 0) (fun P => deficit β a (retain 0 B P))
    p - (2*δ + 2*ε + G β a + second (ordinaryLaw β a) (ordinaryLaw β 0)) ≤ A ∧
      A ≤ p + ε := by
  have hm := (ordered_prices hβ hs 0 a hf hl hi).1
  rw [zero_sub,G_neg hβ] at hm
  have hn : 0 ≤ mean (palmLaw β 0) (omission β 0 a B) :=
    tsum_nonneg fun P => mul_nonneg (palmLaw_nonneg hβ 0 P) (omission_bounds hβ hs 0 a B P).1
  dsimp only
  rw [omission_mean hβ hs 0 a B]
  constructor
  · linarith only [hm.1,ho]
  · linarith only [hf,hn]

/-- Ordered and matching prices have separate errors. Only
the upper error enters the lower estimate of the surviving mass. -/
theorem signed_three (hβ : 0 ≤ β) (hs : Summable (G β)) (a b : Site) (B : Set Site)
    (ho : ∀ z ∈ ({a,b,a-b} : Finset Site),
      mean (palmLaw β 0) (first β 0 z) ≤ p + ε ∧
      mean (palmLaw β 0) (last β 0 z) ≤ p + ε ∧
      mean (palmLaw β 0) (omission β 0 z B) ≤ ε)
    (hi : ∀ z ∈ ({a,b,a-b} : Finset Site), p - δ ≤ freeInteraction β z 0 ∅) :
    let e := mean (palmLaw β 0) (fun P => freeApart β a b (retain 0 B P)) - (1 - 3*p)
    let A := ordinaryLaw β a
    let X := ordinaryLaw β b
    let O := ordinaryLaw β 0
    (-(3*ε + (G β (a-b) + second A X) / 2)) ≤ e ∧
      e ≤ 4*ε + 5*δ + G β a + G β b + total A X O + 3*second A O + 3*second X O := by
  have ha := ho a (by simp)
  have hb := ho b (by simp)
  have hu := ho (a-b) (by simp)
  have hma := signed_half hβ hs a B ha.1 ha.2.1 ha.2.2 (hi a (by simp))
  have hmb := signed_half hβ hs b B hb.1 hb.2.1 hb.2.2 (hi b (by simp))
  have hi' := hi (a-b) (by simp)
  have he := interaction_shift hβ hs (a-b) 0 b
  rw [sub_add_cancel,zero_add] at he
  have hn : 0 ≤ mean (palmLaw β 0) (fun P => loss β a b (retain 0 B P)) :=
    tsum_nonneg fun P => mul_nonneg (palmLaw_nonneg hβ 0 P) (loss_nonneg hβ hs _ _ _)
  dsimp only
  rw [mean_identity hβ hs]
  constructor
  · linarith only [hma.2,hmb.2,hn,interaction_of_ordered hβ hs a b hu.1 hu.2.1]
  · linarith only [hma.1,hmb.1,he,hi',marked_six_limit hβ hs 0 a b (retain_inside 0 B)]

end
end IsingLattice.Charges
