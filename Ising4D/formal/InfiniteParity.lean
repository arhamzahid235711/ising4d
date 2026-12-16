import Ising4D.formal.InfiniteCluster

/-!
# Parity on finite components of the actual lattice current

The infinite-volume parity of a finite cut is determined on the
finite union of the incident stars. Under summability all components
are finite almost surely, so the two prescribed sources communicate.
-/

namespace IsingLattice.Cylinder

noncomputable section

open IsingCurrent CurrentSwitch MeasureTheory
open scoped Classical

theorem boundary_window (n : Counts Edge) (H : Finset Edge) (v : Site)
    (h : incidentEdges v ⊆ H) :
    (windowGraph H).boundary (H.restrict n) v = boundary n v := by
  rw [Bonds.boundary,boundary_eq]
  refine Finset.sum_bij (fun e _ => e.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro e he
    exact (mem_incidentEdges v _).mpr ((Bonds.mem_inc (windowGraph H) v e).mp he)
  · exact fun _ _ _ _ he => Subtype.ext he
  · intro e he
    let y : H := ⟨e,h he⟩
    exact ⟨y,(Bonds.mem_inc (windowGraph H) v y).mpr ((mem_incidentEdges v e).mp he),rfl⟩

theorem even_closed (n : Counts Edge) (K : Finset Site)
    (hc : ClosedFor latticeGraph n (fun _ => False) (· ∈ K)) :
    (∑ v ∈ K, boundary n v) = 0 := by
  let H := K.biUnion incidentEdges
  have h (v) (hv : v ∈ K) : incidentEdges v ⊆ H :=
    fun _ he => Finset.mem_biUnion.mpr ⟨v,hv,he⟩
  refine Eq.trans (Finset.sum_congr rfl (fun v hv => (boundary_window n H v (h v hv)).symm)) ?_
  exact even_on_closed_finset (windowGraph H) (H.restrict n) K fun e he => hc e.val he

theorem finite_component_joined (n : Counts Edge) (a x : Site)
    (hn : boundary n = pair a x) (hf : (cluster latticeGraph n a).Finite) :
    Joined latticeGraph n a x := by
  by_contra hax
  let K := hf.toFinset
  have he (v) : v ∈ K ↔ Joined latticeGraph n a v :=
    hf.mem_toFinset.trans (mem_cluster latticeGraph n a v)
  have hc : ClosedFor latticeGraph n (fun _ => False) (· ∈ K) := by
    intro e hp hi
    simp only [he]
    exact component_closed latticeGraph n a e hp hi
  have h := even_closed n K hc
  have ha : a ∈ K := (he a).mpr (Joins.refl _ _ _ _)
  have hx : x ∉ K := fun h => hax ((he x).mp h)
  rw [hn] at h
  simp only [pair,Pi.add_apply,site,Finset.sum_add_distrib,Finset.sum_ite_eq',ha,hx,
    if_true,if_false,add_zero] at h
  exact one_ne_zero h

variable {β : ℝ}

theorem ae_source_joined (hβ : 0 ≤ β) (hs : Summable (G β)) (a x : Site) :
    ∀ᵐ n ∂measure β (pair a x), Joined latticeGraph n a x := by
  filter_upwards [ae_boundary hβ (pair a x),ae_finite_clusters hβ hs (supported_pair a x)]
    with n hb hf
  exact finite_component_joined n a x hb (hf a)

theorem ae_source_joined_probability (hβ : 0 ≤ β) (hs : Summable (G β)) (a x : Site) :
    ∀ᵐ n ∂probability β (pair a x), Joined latticeGraph n a x := by
  have h := ae_source_joined hβ hs a x
  rw [ae_iff] at h ⊢
  rw [probability,Measure.smul_apply,h,smul_zero]

theorem ae_first_pair_joined (hβ : 0 ≤ β) (hs : Summable (G β)) (a x : Site) (B : Bits Site) :
    ∀ᵐ p ∂(measure β (pair a x)).prod (measure β B), Joined latticeGraph (p.1+p.2) a x := by
  have h := ae_source_joined hβ hs a x
  rw [ae_iff] at h ⊢
  refine measure_mono_null (t := {n | ¬Joined latticeGraph n a x} ×ˢ Set.univ) ?_ ?_
  · intro p hp
    exact ⟨fun hj => hp (Joins.mono hj le_self_add), trivial⟩
  · rw [Measure.prod_prod,h,zero_mul]

theorem ae_second_pair_joined (hβ : 0 ≤ β) (hs : Summable (G β)) (A : Bits Site) (a x : Site) :
    ∀ᵐ p ∂(measure β A).prod (measure β (pair a x)), Joined latticeGraph (p.1+p.2) a x := by
  have h := ae_source_joined hβ hs a x
  rw [ae_iff] at h ⊢
  refine measure_mono_null (t := Set.univ ×ˢ {n | ¬Joined latticeGraph n a x}) ?_ ?_
  · intro p hp
    exact ⟨trivial,fun hj => hp (Joins.mono hj le_add_self)⟩
  · rw [Measure.prod_prod,h,mul_zero]

end
end IsingLattice.Cylinder
