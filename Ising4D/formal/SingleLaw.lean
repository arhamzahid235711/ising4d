import Ising4D.formal.SingleVisits
import Ising4D.formal.PalmTransport

/-!
# The law of the single source component as finite sets

This is the component of one weighted-terminal current with no
supplement. Its finite-vertex-set distribution is translation
covariant. To prove this, translate the ambient finite volume
together with both endpoints before taking the directed limit.
-/

namespace IsingLattice.Cylinder

noncomputable section

open IsingCurrent CurrentSwitch MeasureTheory Filter
open scoped Topology ENNReal Classical

variable {β : ℝ}

def singleEvent (a : Site) (K : Finset Site) : Set (Counts Edge) :=
  {n | cluster latticeGraph n a = ↑K}

def singleLaw (β : ℝ) (a : Site) (K : Finset Site) : ℝ≥0∞ :=
  starCurrent β a (singleEvent a K)

theorem singleEvent_measurable (a : Site) (K : Finset Site) :
    MeasurableSet (singleEvent a K) := by
  have he : singleEvent a K = ⋂ z, if z ∈ K then visits a z else (visits a z)ᶜ := by
    ext n
    rw [Set.mem_iInter]
    change cluster latticeGraph n a = ↑K ↔ _
    rw [Set.ext_iff]
    refine forall_congr' fun z => ?_
    by_cases hz : z ∈ K <;> simp [visits,hz,mem_cluster]
  rw [he]
  refine MeasurableSet.iInter fun z => ?_
  split
  · exact visits_measurable _ _
  · exact (visits_measurable _ _).compl

theorem singleEvent_disjoint (a : Site) :
    Pairwise (Function.onFun Disjoint (singleEvent a)) := by
  intro K L h
  refine Set.disjoint_left.mpr fun n hn hm => ?_
  exact h (Finset.coe_injective ((show cluster latticeGraph n a = (K : Set Site) from hn).symm.trans hm))

theorem singleEvent_reads (a : Site) (K : Finset Site) :
    ReadsComponents {a} (singleEvent a K ×ˢ Set.univ) := by
  intro p q h
  have he : cluster latticeGraph p.1 a = cluster latticeGraph q.1 a :=
    Set.ext fun z => h.first (Finset.mem_singleton_self a) _ z
  simp only [Set.mem_prod,singleEvent,Set.mem_setOf_eq,Set.mem_univ,and_true,he]

theorem padded_singleEvent (hβ : 0 ≤ β) (S : Finset Site) (a x : Site) (K : Finset Site) :
    (padded β (pair a x) 0 S).real (singleEvent a K ×ˢ Set.univ) =
      pairW (graph S) (fun _ => β) (fun _ => β) (pair a x) 0
        (fun n _ => if cluster (graph S) n a = ↑K then 1 else 0) := by
  rw [padded_real hβ]
  refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
  have he : cluster latticeGraph (pad (label S) n) a = cluster (graph S) n a :=
    Set.ext fun z => joins_padded S n (fun _ => False) a z
  simp only [padPair,Set.mem_prod,singleEvent,Set.mem_setOf_eq,Set.mem_univ,and_true,he]

theorem padded_single_shift (hβ : 0 ≤ β) (S K : Finset Site) (a x b : Site) :
    (padded β (pair (a+b) (x+b)) 0 (shiftCluster b S)).real
        (singleEvent (a+b) (shiftCluster b K) ×ˢ Set.univ) =
      (padded β (pair a x) 0 S).real (singleEvent a K ×ˢ Set.univ) := by
  rw [padded_singleEvent hβ,padded_singleEvent hβ,shiftCluster_apply,shiftCluster_apply]
  let i := shiftInclusion S b
  have he : pad i.edges (fun _ => β) = fun _ => β := by
    funext f
    obtain ⟨e,rfl⟩ := shiftEdges_surjective S b f
    exact pad_image i.edges (fun _ => β) e
  have hp := i.pairW_pad (fun _ => β) (fun _ => β) (pair a x) 0
  rw [he,pad_pair,pad_zero] at hp
  change pairW (graph (S.map (shift b))) _ _ (pair (i.vertices a) (i.vertices x)) 0
    (fun n _ => if cluster _ n (i.vertices a) = _ then 1 else 0) = _
  rw [hp]
  refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
  have h : i.vertices '' cluster (graph S) n a = i.vertices '' (K : Set Site) ↔
      cluster (graph S) n a = ↑K :=
    (Set.image_injective.mpr i.vertices.injective).eq_iff
  rw [i.cluster_pad,Finset.coe_map]
  exact if_congr h rfl rfl

theorem singleEvent_tendsto (hβ : 0 ≤ β) (hs : Summable (G β))
    (a x : Site) (K : Finset Site) :
    Tendsto (fun S => (padded β (pair a x) 0 S).real (singleEvent a K ×ˢ Set.univ)) atTop
      (𝓝 ((measure β (pair a x)).real (singleEvent a K))) := by
  have h := component_tendsto hβ hs (supported_pair a x) 0 (singleEvent_reads a K)
  rw [measureReal_prod_prod,measureReal_def (measure β 0),measure_total hβ,freeCorr_zero hβ,
    ENNReal.ofReal_one,ENNReal.toReal_one,mul_one] at h
  exact h

theorem singleEvent_shift (hβ : 0 ≤ β) (hs : Summable (G β))
    (a x b : Site) (K : Finset Site) :
    (measure β (pair (a+b) (x+b))) (singleEvent (a+b) (shiftCluster b K)) =
      (measure β (pair a x)) (singleEvent a K) := by
  have h := (singleEvent_tendsto hβ hs (a+b) (x+b) (shiftCluster b K)).comp
    (shiftCluster_tendsto b)
  simp only [Function.comp_def,padded_single_shift hβ] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (tendsto_nhds_unique h (singleEvent_tendsto hβ hs a x K))

theorem singleLaw_shift (hβ : 0 ≤ β) (hs : Summable (G β))
    (a b : Site) (K : Finset Site) :
    singleLaw β (a+b) (shiftCluster b K) = singleLaw β a K := by
  rw [singleLaw,singleLaw,star_single,star_single,← (Equiv.addRight b).tsum_eq
    (fun x => (measure β (pair (a+b) x)) (singleEvent (a+b) (shiftCluster b K)))]
  exact congrArg (· / _) (tsum_congr fun x => singleEvent_shift hβ hs a x b K)

theorem ae_single_finite (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) :
    ∀ᵐ n ∂starCurrent β a, (cluster latticeGraph n a).Finite := by
  rw [ae_iff,star_single]
  have h (x) := (ae_finite_clusters hβ hs (supported_pair a x)).mono fun _ hn => hn a
  simp only [ae_iff] at h
  simp only [h,tsum_zero,ENNReal.zero_div]

theorem single_family (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site)
    (U : Set (Counts Edge)) (P : Finset Site → Prop)
    (hp : ∀ K n, n ∈ singleEvent a K → (n ∈ U ↔ P K)) :
    starCurrent β a U = ∑' K, if P K then singleLaw β a K else 0 := by
  let V := fun K => if P K then singleEvent a K else ∅
  have hsub (K) : V K ⊆ singleEvent a K := by
    unfold V
    split
    · exact Set.Subset.rfl
    · exact Set.empty_subset _
  have hd : Pairwise (Function.onFun Disjoint V) :=
    fun K L h => (singleEvent_disjoint a h).mono (hsub K) (hsub L)
  have hm (K) : MeasurableSet (V K) := by
    unfold V
    split
    · exact singleEvent_measurable _ _
    · exact MeasurableSet.empty
  have he : U =ᵐ[starCurrent β a] ⋃ K, V K := by
    filter_upwards [ae_single_finite hβ hs a] with n hn
    apply propext
    change n ∈ U ↔ n ∈ ⋃ K, V K
    rw [Set.mem_iUnion]
    constructor
    · intro h
      have hK : n ∈ singleEvent a hn.toFinset := hn.coe_toFinset.symm
      exact ⟨_,by rw [show V hn.toFinset = _ from if_pos ((hp _ _ hK).mp h)]; exact hK⟩
    · rintro ⟨K,hK⟩
      refine (hp K n (hsub _ hK)).mpr ?_
      by_contra h
      simp [V,h] at hK
  rw [measure_congr he,measure_iUnion hd hm]
  refine tsum_congr fun K => ?_
  by_cases h : P K <;> simp [V,h,singleLaw]

theorem singleLaw_total (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) :
    ∑' K, singleLaw β a K = 1 := by
  letI := starCurrent_isProbability hβ hs a
  simpa using (single_family hβ hs a Set.univ (fun _ => True)
    (fun _ _ _ => iff_true_intro trivial)).symm

end
end IsingLattice.Cylinder
