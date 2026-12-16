import Ising4D.formal.SingleSize
import Ising4D.formal.TwoVisit

/-!
# The two-visit bound for the single weighted-endpoint component

Adding an independent sourceless current can only increase the event.
We take the finite-volume bound to the free limit with all four sites
fixed, then sum the terminal with the full susceptibility denominator.
-/

namespace IsingLattice.Cylinder

noncomputable section

open IsingCurrent CurrentSwitch MeasureTheory Filter
open scoped Topology ENNReal Classical

variable {β : ℝ}

def doubleVisits (a u v : Site) : Set (Counts Edge × Counts Edge) :=
  {p | Joined latticeGraph (p.1+p.2) a u ∧ Joined latticeGraph (p.1+p.2) a v}

theorem reads_doubleVisits (a u v : Site) : ReadsComponents {a} (doubleVisits a u v) :=
  fun p q h => and_congr (reads_joined a u p q h) (reads_joined a v p q h)

theorem padded_doubleVisits (hβ : 0 ≤ β) (S : Finset Site) (a x u v : S) :
    (padded β (pair a.val x.val) 0 S).real (doubleVisits a u v) =
      eventMass (spinGraph S) (fun _ => β) (pair a x) 0
        (fun N => Joined (spinGraph S) N a u ∧ Joined (spinGraph S) N a v) := by
  rw [padded_real hβ]
  let i := spinInclusion S
  have he : pad i.edges (fun _ => β) = fun _ => β :=
    funext fun e => pad_image i.edges (fun _ => β) e
  have hp := i.pairW_pad (fun _ => β) (fun _ => β) (pair a x) 0
  rw [he,pad_pair,pad_zero] at hp
  change pairW (graph S) _ _ (pair (i.vertices a) (i.vertices x)) 0 _ = _
  rw [hp]
  refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
  have hj (b : S) : Joined (graph S) (pad i.edges n + pad i.edges m) a.val b.val ↔
      Joined (spinGraph S) (n+m) a b := by
    change Joined (graph S) _ (i.vertices a) (i.vertices b) ↔ _
    rw [← pad_add,← mem_cluster,i.cluster_pad,← mem_cluster]
    simp only [Set.mem_image,i.vertices.injective.eq_iff,exists_eq_right]
  have hv (b : S) : Joined latticeGraph ((padPair S (pad i.edges n) (pad i.edges m)).1 +
      (padPair S (pad i.edges n) (pad i.edges m)).2) a.val b.val ↔
      Joined (spinGraph S) (n+m) a b := by
    rw [← hj b]
    simp only [padPair,← pad_add,IsingCurrent.Joined,joins_padded]
  simp only [onTotal,doubleVisits,Set.mem_setOf_eq,hv]

theorem doubleVisits_le (hβ : 0 ≤ β) (hs : Summable (G β)) (a x u v : Site) :
    ((measure β (pair a x)).prod (measure β 0)).real (doubleVisits a u v) ≤
      G β (u-a) * G β (v-u) * G β (x-v) + G β (v-a) * G β (u-v) * G β (x-u) := by
  refine le_of_tendsto (component_tendsto hβ hs (supported_pair a x) 0
    (reads_doubleVisits a u v)) ?_
  filter_upwards [eventually_site a,eventually_site x,eventually_site u,eventually_site v]
    with S ha hx hu hv
  let A : S := ⟨a,ha⟩
  let X : S := ⟨x,hx⟩
  let U : S := ⟨u,hu⟩
  let V : S := ⟨v,hv⟩
  have h := two_visit (spinGraph S) (fun _ => β) A X U V (fun _ => hβ)
  simp only [← finiteCorr_embed_pair] at h
  refine (padded_doubleVisits hβ S A X U V).trans_le (h.trans ?_)
  have bound (u v : Site) :
      finiteCorr S β (pair a u) * finiteCorr S β (pair u v) * finiteCorr S β (pair v x) ≤
      G β (u-a) * G β (v-u) * G β (x-v) :=
    mul_le_mul (mul_le_mul (finiteCorr_pair_le S hβ le_rfl _ _)
      (finiteCorr_pair_le S hβ le_rfl _ _) (finiteCorr_nonneg S hβ _) (G_nonneg hβ _))
      (finiteCorr_pair_le S hβ le_rfl _ _) (finiteCorr_nonneg S hβ _)
      (mul_nonneg (G_nonneg hβ _) (G_nonneg hβ _))
  exact add_le_add (bound u v) (bound v u)

theorem single_two_le (hβ : 0 ≤ β) (hs : Summable (G β)) (a x u v : Site) :
    measure β (pair a x) (visits a u ∩ visits a v) ≤ ENNReal.ofReal
      (G β (u-a) * G β (v-u) * G β (x-v) + G β (v-a) * G β (u-v) * G β (x-u)) := by
  let μ := (measure β (pair a x)).prod (measure β 0)
  have ht : μ ((visits a u ∩ visits a v) ×ˢ Set.univ) ≤ μ (doubleVisits a u v) :=
    measure_mono fun p hp => ⟨Joins.mono hp.1.1 le_self_add,Joins.mono hp.1.2 le_self_add⟩
  unfold μ at ht
  rw [Measure.prod_prod,measure_total hβ,freeCorr_zero hβ,ENNReal.ofReal_one,mul_one] at ht
  refine ht.trans ?_
  exact (ofReal_measureReal (measure_ne_top _ _)).symm.trans_le
    (ENNReal.ofReal_le_ofReal (doubleVisits_le hβ hs a x u v))

theorem single_one_le (hβ : 0 ≤ β) (a x u : Site) :
    measure β (pair a x) (visits a u) ≤ ENNReal.ofReal (G β (u-a) * G β (x-u)) := by
  let μ := (measure β (pair a x)).prod (measure β 0)
  have ht : μ (visits a u ×ˢ Set.univ) ≤ μ {p | Joined latticeGraph (p.1+p.2) a u} :=
    measure_mono fun p hp => Joins.mono hp.1 le_self_add
  unfold μ at ht
  rw [Measure.prod_prod,measure_total hβ,freeCorr_zero hβ,ENNReal.ofReal_one,mul_one] at ht
  have h := ht.trans (measure_join_le hβ (pair a x) 0 a u)
  rw [IsingCurrent.pair_comm a x,pair_chain,zero_add,IsingCurrent.pair_comm x u,
    freeCorr_pair hβ,freeCorr_pair hβ,mul_comm] at h
  rwa [IsingCurrent.pair_comm x a] at h

theorem terminal_scale (hβ : 0 ≤ β) (hs : Summable (G β)) (u : Site) {c : ℝ} (hc : 0 ≤ c) :
    (∑' x, ENNReal.ofReal (c * G β (x-u))) / ENNReal.ofReal (chi β) = ENNReal.ofReal c := by
  simp_rw [ENNReal.ofReal_mul hc]
  rw [ENNReal.tsum_mul_left,← ENNReal.ofReal_tsum_of_nonneg (fun _ => G_nonneg hβ _)
    (G_row_summable hs u),G_row_tsum,ENNReal.mul_div_cancel_right]
  · exact (ENNReal.ofReal_pos.mpr (chi_pos hβ hs)).ne'
  · exact ENNReal.ofReal_ne_top

theorem star_visit_le (hβ : 0 ≤ β) (hs : Summable (G β)) (a u : Site) :
    starCurrent β a (visits a u) ≤ ENNReal.ofReal (G β (u-a)) := by
  rw [star_single]
  refine le_trans (ENNReal.div_le_div_right
    (ENNReal.tsum_le_tsum fun x => single_one_le hβ a x u) _) ?_
  exact (terminal_scale hβ hs u (G_nonneg hβ _)).le

theorem star_two_le (hβ : 0 ≤ β) (hs : Summable (G β)) (x d : Site) :
    starCurrent β 0 (visits 0 x ∩ visits 0 (x+d)) ≤
      ENNReal.ofReal (G β x) * ENNReal.ofReal (G β d) +
      ENNReal.ofReal (G β (x+d)) * ENNReal.ofReal (G β d) := by
  rw [star_single]
  refine le_trans (ENNReal.div_le_div_right
    (ENNReal.tsum_le_tsum fun y => single_two_le hβ hs 0 y x (x+d)) _) ?_
  have hn (y z : Site) : 0 ≤ G β y * G β z :=
    mul_nonneg (G_nonneg hβ _) (G_nonneg hβ _)
  simp only [sub_zero,add_sub_cancel_left,show x-(x+d) = -d by abel,G_neg hβ]
  simp_rw [ENNReal.ofReal_add (mul_nonneg (hn _ _) (G_nonneg hβ _))
    (mul_nonneg (hn _ _) (G_nonneg hβ _))]
  rw [ENNReal.tsum_add,ENNReal.add_div,terminal_scale hβ hs _ (hn _ _),
    terminal_scale hβ hs _ (hn _ _),ENNReal.ofReal_mul (G_nonneg hβ _),
    ENNReal.ofReal_mul (G_nonneg hβ _)]

end
end IsingLattice.Cylinder
