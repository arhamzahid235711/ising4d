import Ising4D.formal.PalmDetector
import Ising4D.formal.StarLaw

/-!
# The Palm law on actual infinite lattice currents

Two independent starred currents start at o. Every exact event for
their uncoloured o-component is read on the finite collar of the
claimed set. Its probability agrees with the thermodynamic Palm law.
No further decay estimate is used to exclude infinite components.
-/

namespace IsingLattice.Cylinder

open IsingCurrent CurrentSwitch Finset Filter MeasureTheory
open scoped Classical Topology ENNReal
noncomputable section

variable {β : ℝ} {D K : Finset Site}

abbrev CurrentPair := Counts Edge × Counts Edge

def componentEvent (o : Site) (K : Finset Site) : Set CurrentPair :=
  {p | cluster latticeGraph (p.1+p.2) o = ↑K}

theorem cluster_restrict (D : Finset Site) (N : Counts Edge) (o : Site) :
    cluster (windowGraph (window D)) ((window D).restrict N) o =
      localCluster latticeGraph N (fun e => e ∉ window D) o := by
  ext z
  constructor
  · exact fun h U hu => h U fun e he _ => hu e.val he (not_not.mpr e.property)
  · exact fun h U hu => h U fun e he hi => hu ⟨e,not_not.mp hi⟩ he (by simp)

theorem componentEvent_eq (h : collar K ⊆ D) (o : Site) :
    componentEvent o K = pairCylinder (window D)
      {p | cluster (windowGraph (window D)) (p.1+p.2) o = ↑K} := by
  ext p
  change cluster latticeGraph (p.1+p.2) o = ↑K ↔
    cluster (windowGraph (window D)) ((window D).restrict (p.1+p.2)) o = ↑K
  rw [cluster_restrict]
  exact (localCluster_eq_iff _ _ _ _ _ fun e hx =>
    not_not.mpr (mem_window.mpr (edge_collar h e.property hx))).symm

theorem componentEvent_measurable (o : Site) (K : Finset Site) :
    MeasurableSet (componentEvent o K) := by
  rw [componentEvent_eq (Subset.refl (collar K))]
  exact pairCylinder_measurable _ _

theorem componentEvent_disjoint (o : Site) :
    Pairwise (Function.onFun Disjoint (componentEvent o)) := by
  intro K L h
  exact Set.disjoint_left.mpr fun _ hk hl => h (coe_inj.mp (Eq.trans (Eq.symm hk) hl))

theorem measure_componentEvent (hβ : 0 ≤ β) (h : collar K ⊆ D) (o x y : Site) :
    ((measure β (pair o x)).prod (measure β (pair o y))) (componentEvent o K) =
      ENNReal.ofReal (pairTest β (window D) (pair o x) (pair o y) (componentTest D o K)) := by
  rw [componentEvent_eq h,measure_pairCylinder hβ]
  rfl

theorem component_pairTest_nonneg (hβ : 0 ≤ β) (D K : Finset Site) (o x y : Site) :
    0 ≤ pairTest β (window D) (pair o x) (pair o y) (componentTest D o K) := by
  rw [pairTest_eq_tsum hβ _ _ _ _ (componentTest_bound D o K)]
  refine tsum_nonneg fun p => mul_nonneg (mul_nonneg
    (law_bounds hβ _ _ _).1 (law_bounds hβ _ _ _).1) ?_
  unfold componentTest
  split <;> simp

/-- Exact identification between the kernel obtained by increasing
finite volumes and the global two-current probability. -/
theorem star_component (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) (K : Finset Site) :
    ((starCurrent β o).prod (starCurrent β o)) (componentEvent o K) =
      ENNReal.ofReal (palmLaw β o K) := by
  let D := collar K
  have h : collar K ⊆ D := Subset.refl _
  let w (p : Site × Site) := pairTest β (window D) (pair o p.1) (pair o p.2) (componentTest D o K)
  have hw : palmLaw β o K = (∑ p ∈ K ×ˢ K, w p) / (chi β)^2 := by
    rw [palmLaw_cylinder hβ h, sum_product]
    simp only [w,← mul_sum]
    ring
  have hn (p : Site × Site) (_ : p ∈ K ×ˢ K) : 0 ≤ w p :=
    component_pairTest_nonneg hβ _ _ _ _ _
  rw [star_pair_apply hβ hs _ _ _ (componentEvent_measurable _ _),hw,
    ENNReal.ofReal_div_of_pos (sq_pos_of_pos (chi_pos hβ hs)), ENNReal.ofReal_sum_of_nonneg hn]
  simp_rw [measure_componentEvent hβ h]
  refine congrArg (· / _) ?_
  apply tsum_eq_sum
  intro p hp
  have hz : w p = 0 := by
    by_contra hne
    exact hp (mem_product.mpr (component_pairTest_support hβ h hne).2)
  exact (congrArg ENNReal.ofReal hz).trans ENNReal.ofReal_zero

/-- The union is countable and disjoint, so no measurable structure
on the space of finite subsets is needed in this formulation. -/
def eventFamily {ι Ω : Type*} (U : Set ι) (A : ι → Set Ω) : Set Ω :=
  {p | ∃ x ∈ U, p ∈ A x}

private theorem eventFamily_eq {ι Ω : Type*} (U : Set ι) (A : ι → Set Ω) :
    eventFamily U A = ⋃ x, if x ∈ U then A x else ∅ := by
  ext p
  constructor
  · rintro ⟨x,hx,hp⟩
    exact Set.mem_iUnion.mpr ⟨x, by rw [if_pos hx]; exact hp⟩
  · intro hp
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hp
    split at hx
    · exact ⟨x,by assumption,hx⟩
    · exact False.elim hx

theorem eventFamily_measurable {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
    (U : Set ι) (A : ι → Set Ω) (hA : ∀ x, MeasurableSet (A x)) :
    MeasurableSet (eventFamily U A) := by
  rw [eventFamily_eq]
  apply MeasurableSet.iUnion
  intro x
  split
  · exact hA _
  · exact MeasurableSet.empty

theorem eventFamily_measure {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
    (μ : Measure Ω) (P : PalmWeights ι) (U : Set ι) (A : ι → Set Ω)
    (hA : ∀ x, MeasurableSet (A x)) (hd : Pairwise (Function.onFun Disjoint A))
    (hm : ∀ x, μ (A x) = ENNReal.ofReal (P.w x)) :
    μ (eventFamily U A) = ENNReal.ofReal (P.failure (· ∈ U)) := by
  let V (x : ι) : Set Ω := if x ∈ U then A x else ∅
  have hs (x : ι) : MeasurableSet (V x) := by
    unfold V
    split
    · exact hA x
    · exact MeasurableSet.empty
  have hsub (x : ι) : V x ⊆ A x := by
    unfold V
    split
    · exact Set.Subset.rfl
    · exact Set.empty_subset _
  have hu : Pairwise (Function.onFun Disjoint V) :=
    fun x y h => (hd h).mono (hsub x) (hsub y)
  have hp : ∀ x, 0 ≤ P.w x * (if x ∈ U then (1:ℝ) else 0) :=
    fun x => mul_nonneg (P.nonneg x) (by split <;> simp)
  rw [eventFamily_eq,measure_iUnion hu hs,PalmWeights.failure,PalmWeights.avg,
    ENNReal.ofReal_tsum_of_nonneg hp (P.integrable (PalmWeights.bad_bound (· ∈ U)))]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ U <;> simp [V,hx,hm]

theorem star_family (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) (U : Set (Finset Site)) :
    ((starCurrent β o).prod (starCurrent β o)) (eventFamily U (componentEvent o)) =
      ENNReal.ofReal (∑' K, palmLaw β o K * (if K ∈ U then 1 else 0)) :=
  eventFamily_measure _ (palmWeights hβ hs o) U _ (componentEvent_measurable o)
    (componentEvent_disjoint o) (star_component hβ hs o)

theorem star_component_finite (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) :
    ∀ᵐ p ∂((starCurrent β o).prod (starCurrent β o)),
      (cluster latticeGraph (p.1+p.2) o).Finite := by
  letI := starCurrent_isProbability hβ hs o
  let S := eventFamily Set.univ (componentEvent o)
  have he : {p : CurrentPair | ¬ (cluster latticeGraph (p.1+p.2) o).Finite} = Sᶜ := by
    ext p
    apply not_congr
    constructor
    · intro h
      exact ⟨h.toFinset,Set.mem_univ _,h.coe_toFinset.symm⟩
    · rintro ⟨K,_,hK⟩
      change cluster latticeGraph (p.1+p.2) o = ↑K at hK
      rw [hK]
      exact K.finite_toSet
  have hu : ((starCurrent β o).prod (starCurrent β o)) S = 1 := by
    simpa only [S,Set.mem_univ,ite_true,mul_one,(palmLaw_mass hβ hs o).tsum_eq,
      ENNReal.ofReal_one] using star_family hβ hs o Set.univ
  have hm : MeasurableSet S := eventFamily_measurable _ _ (componentEvent_measurable o)
  rw [ae_iff,he,measure_compl hm (by rw [hu]; simp),hu,measure_univ,tsub_self]

/-- Every joint event of two independent finite components, with all
four infinite-edge currents sampled using the original susceptibility. -/
theorem star_common_family (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) (U : Set PalmPair) :
    let μ := (starCurrent β o).prod (starCurrent β o)
    (μ.prod μ) (eventFamily U (fun p => componentEvent o p.1 ×ˢ componentEvent o p.2)) =
      ENNReal.ofReal (∑' p, commonLaw β o p * (if p ∈ U then 1 else 0)) := by
  letI := starCurrent_isProbability hβ hs o
  dsimp only
  refine eventFamily_measure _ ((palmWeights hβ hs o).prod (palmWeights hβ hs o)) U _
    (fun p => (componentEvent_measurable o p.1).prod (componentEvent_measurable o p.2)) ?_ ?_
  · intro p q h
    apply Set.disjoint_left.mpr
    rintro r ⟨h₁,h₂⟩ ⟨h₃,h₄⟩
    exact h (Prod.ext (coe_inj.mp (Eq.trans (Eq.symm h₁) h₃))
      (coe_inj.mp (Eq.trans (Eq.symm h₂) h₄)))
  · intro p
    rw [Measure.prod_prod, star_component hβ hs, star_component hβ hs,
      ← ENNReal.ofReal_mul (palmLaw_nonneg hβ _ _)]
    rfl

end
end IsingLattice.Cylinder
