import Ising4D.formal.PalmStep
import Ising4D.formal.LocalDisconnection

/-!
# Seeing a prescribed Palm component in a window of free lattice currents

A finite component event is a cylinder event if all bonds incident to
the prescribed set are observed. The two colours carry sources o,x and
o,y. Terminals in the eventual volume but outside the prescribed set
give zero. We keep the original lattice factor 1/χ for each terminal.
-/

namespace IsingLattice.Cylinder

open IsingCurrent IsingCurrent.Ordered CurrentSwitch Finset Filter
open scoped Classical Topology
noncomputable section

/-- A collar of one lattice step. -/
def collar (K : Finset Site) : Finset Site :=
  K ∪ K.biUnion (fun x => (univ.image fun i => x + step i) ∪
                              (univ.image fun i => x - step i))

theorem subset_collar (K : Finset Site) : K ⊆ collar K := fun _ h => mem_union_left _ h

theorem collar_mono {K L : Finset Site} (h : K ⊆ L) : collar K ⊆ collar L := by
  intro x hx
  rcases mem_union.mp hx with hx|hx
  · exact mem_union_left _ (h hx)
  obtain ⟨y,hy,he⟩ := mem_biUnion.mp hx
  exact mem_union_right _ (mem_biUnion.mpr ⟨y,h hy,he⟩)

theorem edge_collar {K D : Finset Site} (h : collar K ⊆ D) {x y : Site}
    (he : Forward x y) (hx : x ∈ K ∨ y ∈ K) : (x,y) ∈ bonds D := by
  refine mem_bonds.mpr ⟨?_,he⟩
  obtain ⟨i,rfl⟩ := he
  rcases hx with hx|hx
  · exact ⟨h (subset_collar K hx), h (mem_union_right _ (mem_biUnion.mpr
      ⟨x,hx,mem_union_left _ (mem_image.mpr ⟨i,mem_univ i,rfl⟩)⟩))⟩
  · exact ⟨h (mem_union_right _ (mem_biUnion.mpr
      ⟨x + step i,hx,mem_union_right _ (mem_image.mpr ⟨i,mem_univ i,add_sub_cancel_right _ _⟩)⟩)),
      h (subset_collar K hx)⟩

/-- The statement concerns equality to K, not the event of hitting K.
Edges disjoint from K cannot change this equality. -/
theorem localCluster_eq_iff {E V : Type*} (G : Bonds E V) (N : Counts E) (o : V)
    (I : E → Prop) (K : Set V) (h : ∀ e, G.left e ∈ K ∨ G.right e ∈ K → ¬ I e) :
    localCluster G N I o = K ↔ cluster G N o = K := by
  have hs : localCluster G N I o ⊆ cluster G N o :=
    fun _ hp U hu => hp U fun e he _ => hu e he (by simp)
  have he (hk : localCluster G N I o ⊆ K) : localCluster G N I o = cluster G N o := by
    have hc : ClosedFor G N (fun _ => False) (· ∈ localCluster G N I o) := by
      intro e hn _
      constructor
      · exact fun hg => (localCluster_closed G N I o e hn (h e (.inl (hk hg)))).mp hg
      · exact fun hg => (localCluster_closed G N I o e hn (h e (.inr (hk hg)))).mpr hg
    exact Set.Subset.antisymm hs fun _ hp => (hp _ hc).mp (Joins.refl _ _ _ _)
  exact ⟨fun hk => (he hk.subset).symm.trans hk,
         fun hk => (he (hs.trans hk.subset)).trans hk⟩

variable {β : ℝ} {S D K : Finset Site} {o x y : Site}

theorem cluster_readCounts (h : collar K ⊆ D) (S : Finset Site)
    (N : Counts (bonds S)) (o : Site) :
    cluster (windowGraph (window D)) (readCounts (window D) S N) o = ↑K ↔
    cluster (graph S) N o = ↑K := by
  have he : cluster (windowGraph (window D)) (readCounts (window D) S N) o =
      localCluster (graph S) N (fun e => e.val ∉ bonds D) o := by
    ext z
    exact joined_readCounts D S N o z
  rw [he]
  exact localCluster_eq_iff _ _ _ _ _ fun e hx =>
    not_not.mpr (edge_collar h (mem_bonds.mp e.property).2 hx)

/-- Event indicator on the uncoloured sum of two observed currents. -/
def componentTest (D : Finset Site) (o : Site) (K : Finset Site)
    (n m : Counts (window D)) : ℝ :=
  if cluster (windowGraph (window D)) (n+m) o = ↑K then 1 else 0

theorem componentTest_bound (D : Finset Site) (o : Site) (K : Finset Site) :
    ∀ n m, |componentTest D o K n m| ≤ 1 := by
  intro n m
  unfold componentTest
  split <;> simp

theorem event_volume_eq (S : Finset Site) (β : ℝ) (o x y : S) (P : Set S) :
    eventMass (graph S) (fun _ => β) (pair o.val x.val) (pair o.val y.val)
      (fun N => cluster (graph S) N o.val = ↑(liftCluster S P)) =
    eventMass (spinGraph S) (fun _ => β) (pair o x) (pair o y)
      (fun N => cluster (spinGraph S) N o = P) := by
  have he : pad (spinInclusion S).edges (fun _ => β) = fun _ => β := by
    funext e
    exact pad_image (spinInclusion S).edges (fun _ => β) e
  have ht := (spinInclusion S).pairW_pad (fun _ => β) (fun _ => β)
    (pair o x) (pair o y)
    (onTotal (fun N => cluster (graph S) N o.val = ↑(liftCluster S P)) (fun _ _ => 1))
  rw [he,pad_pair,pad_pair] at ht
  refine ht.trans ?_
  refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
  have hp := (spinInclusion S).cluster_pad (n+m) o
  change cluster (graph S) _ o.val = embedSites S '' _ at hp
  have hi := Set.image_injective.mpr (embedSites S).injective
  simp only [onTotal,← pad_add,hp,coe_liftCluster,hi.eq_iff]

theorem component_finitePair (h : collar K ⊆ D) (hK : K ⊆ S) (ho : o ∈ S)
    (hx : x ∈ S) (hy : y ∈ S) (β : ℝ) :
    finitePair β (window D) (pair o x) (pair o y) (componentTest D o K) S =
      if o ∈ K then clusterMass (graph S) (fun _ => β) x y ↑K else 0 := by
  obtain ⟨P,rfl⟩ := liftCluster_range _ _ hK
  have ht := current_marked_cluster (spinGraph S) (fun _ => β)
    ⟨x,hx⟩ ⟨y,hy⟩ ⟨o,ho⟩ P
  rw [← event_volume_eq, ← current_volume_eq, ← mem_liftCluster] at ht
  trans eventMass (graph S) (fun _ => β) (pair o x) (pair o y)
    (fun N => cluster (graph S) N o = ↑(liftCluster S P))
  · refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
    simp only [componentTest,onTotal,readCounts_add,cluster_readCounts h]
  · rw [← ht]
    split <;> rename_i hh <;> simp [hh]

theorem component_pairTest_support (hβ : 0 ≤ β) (h : collar K ⊆ D)
    (hne : pairTest β (window D) (pair o x) (pair o y) (componentTest D o K) ≠ 0) :
    o ∈ K ∧ x ∈ K ∧ y ∈ K := by
  by_contra hn
  have ht := finitePair_tendsto hβ (window D) (pair o x) (pair o y) _ (componentTest_bound D o K)
  apply hne
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop K, eventually_site o, eventually_site x,
    eventually_site y] with S hK ho hx hy
  symm
  rw [component_finitePair h hK ho hx hy]
  split
  · rename_i hoK
    obtain ⟨P,rfl⟩ := liftCluster_range _ _ hK
    rw [current_volume_eq S β ⟨x,hx⟩ ⟨y,hy⟩]
    by_contra hz
    obtain ⟨hxP,hyP⟩ := clusterMass_support _ _ _ _ _ hz
    exact hn ⟨hoK,(mem_liftCluster S P ⟨x,hx⟩).mpr hxP,
      (mem_liftCluster S P ⟨y,hy⟩).mpr hyP⟩
  · rfl

/-- Switch in a finite volume, pass to the free limit at fixed
K and D, and keep the same terminal weights throughout. -/
theorem palmLaw_cylinder (hβ : 0 ≤ β) (h : collar K ⊆ D) (o : Site) :
    palmLaw β o K = ∑ x ∈ K, ∑ y ∈ K, (1 / chi β) * (1 / chi β) *
      pairTest β (window D) (pair o x) (pair o y) (componentTest D o K) := by
  have ht : Tendsto (fun S => ∑ x ∈ K, ∑ y ∈ K, (1 / chi β) * (1 / chi β) *
      finitePair β (window D) (pair o x) (pair o y) (componentTest D o K) S)
      atTop (𝓝 (∑ x ∈ K, ∑ y ∈ K, (1 / chi β) * (1 / chi β) *
      pairTest β (window D) (pair o x) (pair o y) (componentTest D o K))) :=
    tendsto_finset_sum _ fun x _ => tendsto_finset_sum _ fun y _ =>
      (finitePair_tendsto hβ (window D) (pair o x) (pair o y) _
        (componentTest_bound D o K)).const_mul _
  refine tendsto_nhds_unique (finitePalm_tendsto hβ o K) (ht.congr' ?_)
  filter_upwards [eventually_ge_atTop K, eventually_site o] with S hK ho
  rw [finitePalm]
  by_cases hoK : o ∈ K
  · rw [if_pos ⟨hoK,hK⟩]
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    rw [component_finitePair h hK ho (hK hx) (hK hy),if_pos hoK]
  · rw [if_neg (fun hh => hoK hh.1)]
    refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
    rw [component_finitePair h hK ho (hK hx) (hK hy),if_neg hoK,mul_zero]

end
end IsingLattice.Cylinder
