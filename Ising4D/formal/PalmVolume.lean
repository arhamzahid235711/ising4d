import Ising4D.formal.PalmLattice
import Ising4D.formal.ClusterInclusion

/-!
# Transporting a finite rooted law to lattice coordinates

For a prescribed finite component K the two terminals are in K.
The exact weight can therefore be compared across different volumes.
Each summand decreases once the volume contains K, even if the volume
does not yet contain the neighbours of K.
-/

namespace IsingLattice

open IsingCurrent IsingCurrent.Ordered IsingCurrent.Palm Finset Filter
open scoped Classical Topology
noncomputable section

/-- Turn a subset of a finite volume into a finite subset of the lattice. -/
def liftCluster (S : Finset Site) (P : Set S) : Finset Site := P.toFinset.map (embedSites S)

theorem coe_liftCluster (S : Finset Site) (P : Set S) :
    (↑(liftCluster S P) : Set Site) = embedSites S '' P := by
  ext x
  simp [liftCluster]

theorem liftCluster_injective (S : Finset Site) : Function.Injective (liftCluster S) := by
  intro P Q h
  apply Set.image_injective.mpr (embedSites S).injective
  rw [← coe_liftCluster, ← coe_liftCluster,h]

theorem liftCluster_subset (S : Finset Site) (P : Set S) : liftCluster S P ⊆ S := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := mem_map.mp hx
  exact y.property

theorem mem_liftCluster (S : Finset Site) (P : Set S) (p : S) :
    p.val ∈ liftCluster S P ↔ p ∈ P := by
  change embedSites S p ∈ (↑(liftCluster S P) : Set Site) ↔ p ∈ P
  rw [coe_liftCluster]
  exact (embedSites S).injective.mem_set_image

theorem liftCluster_range (S K : Finset Site) (hK : K ⊆ S) :
    K ∈ Set.range (liftCluster S) := by
  refine ⟨{p | p.val ∈ K}, ?_⟩
  ext x
  by_cases hx : x ∈ S
  · exact mem_liftCluster S _ ⟨x,hx⟩
  · exact iff_of_false (fun h => hx (liftCluster_subset _ _ h)) (fun h => hx (hK h))

/-- Finite mass using the lattice terminal weights. The definition
assigns zero to every component that cannot occur in S. -/
def finitePalm (S : Finset Site) (β : ℝ) (o : Site) (K : Finset Site) : ℝ :=
  if o ∈ K ∧ K ⊆ S then
    ∑ x ∈ K, ∑ y ∈ K, (1 / chi β) * (1 / chi β) *
      clusterMass (graph S) (fun _ => β) x y ↑K
  else 0

theorem finitePalm_nonneg (S : Finset Site) {β : ℝ} (hβ : 0 ≤ β) (o : Site)
    (K : Finset Site) : 0 ≤ finitePalm S β o K := by
  unfold finitePalm
  split
  · exact sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg
      (mul_self_nonneg _) (clusterMass_nonneg _ _ _ _ _ (fun _ => hβ))
  · exact le_rfl

theorem finitePalm_support (S : Finset Site) (β : ℝ) (o : Site)
    (K : Finset Site) (hne : finitePalm S β o K ≠ 0) : o ∈ K ∧ K ⊆ S := by
  by_contra h
  exact hne (if_neg h)

theorem finitePalm_summable (S : Finset Site) (β : ℝ) (o : Site) :
    Summable (finitePalm S β o) :=
  summable_of_ne_finset_zero (s := S.powerset) fun _ h =>
    Classical.byContradiction fun hn => h (mem_powerset.mpr (finitePalm_support _ _ _ _ hn).2)

theorem current_volume_eq (S : Finset Site) (β : ℝ) (x y : S) (P : Set S) :
    clusterMass (graph S) (fun _ => β) x.val y.val ↑(liftCluster S P) =
    clusterMass (spinGraph S) (fun _ => β) x y P := by
  have hp := (spinInclusion S).clusterMass_pad (fun _ => β) x y P
  have he : pad (spinInclusion S).edges (fun _ => β) = fun _ => β := by
    funext e
    exact pad_image (spinInclusion S).edges (fun _ => β) e
  rw [he] at hp
  rw [coe_liftCluster]
  exact hp

theorem finitePalm_lift (S : Finset Site) (β : ℝ) (o : S) (P : Set S) :
    finitePalm S β o.val (liftCluster S P) = markedVolume S β o P := by
  by_cases ho : o ∈ P
  swap
  · simp [finitePalm, mem_liftCluster, ho, markedVolume, marked]
  rw [finitePalm, if_pos ⟨(mem_liftCluster _ _ _).mpr ho,liftCluster_subset _ _⟩]
  simp only [markedVolume, marked, if_pos ho, palmWeight]
  change (∑ x ∈ P.toFinset.map (embedSites S), ∑ y ∈ P.toFinset.map (embedSites S),
    (1 / chi β) * (1 / chi β) * clusterMass (graph S) (fun _ => β) x y ↑(liftCluster S P)) = _
  simp_rw [sum_map]
  have h (x y : S) : clusterMass (graph S) (fun _ => β)
      (embedSites S x) (embedSites S y) ↑(liftCluster S P) =
        clusterMass (spinGraph S) (fun _ => β) x y P :=
    current_volume_eq S β x y P
  simp_rw [h]
  let f (x y : S) := 1 / chi β * (1 / chi β) * clusterMass (spinGraph S) (fun _ => β) x y P
  have h0 (x y : S) (hn : f x y ≠ 0) : x ∈ P.toFinset ∧ y ∈ P.toFinset := by
    have hp := clusterMass_support _ _ _ _ _ (mul_ne_zero_iff.mp hn).2
    simpa using hp
  change (∑ x ∈ P.toFinset, ∑ y ∈ P.toFinset, f x y) = ∑ x, ∑ y, f x y
  calc
    _ = ∑ x ∈ P.toFinset, ∑ y, f x y := sum_congr rfl fun x _ =>
      sum_subset (subset_univ _) fun y _ hny => Classical.byContradiction fun hn => hny (h0 x y hn).2
    _ = _ := sum_subset (subset_univ _) fun x _ hnx => sum_eq_zero fun y _ =>
      Classical.byContradiction fun hn => hnx (h0 x y hn).1

/-- Change of state space for any test, before applying a probability
normalisation. -/
theorem finitePalm_test (S : Finset Site) (β : ℝ) (o : S) (f : Finset Site → ℝ) :
    (∑' K, finitePalm S β o.val K * f K) =
      ∑ P : Set S, markedVolume S β o P * f (liftCluster S P) := by
  rw [← (liftCluster_injective S).tsum_eq,tsum_fintype]
  · simp only [finitePalm_lift]
  · intro K h
    exact liftCluster_range S K (finitePalm_support S β _ _ (mul_ne_zero_iff.mp h).1).2

theorem finitePalm_mass (S : Finset Site) (β : ℝ) (o : Site) :
    (∑' K, finitePalm S β o K) = palmRow S β o ^ 2 := by
  by_cases ho : o ∈ S
  · have ht := finitePalm_test S β ⟨o,ho⟩ (fun _ => 1)
    simp only [mul_one, markedVolume_mass, ← palmRow_eq] at ht
    exact ht
  · have hz (K) : finitePalm S β o K = 0 := by
      by_contra hn
      obtain ⟨hx,hs⟩ := finitePalm_support S β o K hn
      exact ho (hs hx)
    simp [hz,palmRow,spinPair,ho]

theorem finitePalm_mass_le (S : Finset Site) {β : ℝ} (hβ : 0 ≤ β)
    (hs : Summable (G β)) (o : Site) : (∑' K, finitePalm S β o K) ≤ 1 := by
  by_cases ho : o ∈ S
  · have hh (x : S) : 0 ≤ palmWeight S β x :=
      div_nonneg zero_le_one (zero_le_one.trans (chi_ge_one hβ hs))
    have hn : 0 ≤ row (remaining (spinGraph S) (fun _ => β)) (palmWeight S β) ⟨o,ho⟩ ∅ :=
      sum_nonneg fun x _ => mul_nonneg (hh x) (remaining_nonneg _ _ _ _ _ (fun _ => hβ))
    rw [finitePalm_mass,palmRow_eq S β ⟨o,ho⟩]
    exact pow_le_one₀ hn (palm_row_le S hβ hs ⟨o,ho⟩)
  · simp [finitePalm_mass,palmRow,spinPair,ho]

theorem finitePalm_mass_tendsto {β : ℝ} (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) :
    Tendsto (fun S => ∑' K, finitePalm S β o K) atTop (𝓝 1) := by
  simp_rw [finitePalm_mass]
  simpa only [one_pow] using (palmRow_tendsto hβ hs o).pow 2

/-- Joint visit mass for a possibly unnormalised law on finite subsets. -/
def palmJoint (w : Finset Site → ℝ) (p q : Site) : ℝ :=
  ∑' K, w K * (if p ∈ K ∧ q ∈ K then 1 else 0)

theorem finitePalm_joint (S : Finset Site) (β : ℝ) (o p q : S) :
    palmJoint (finitePalm S β o.val) p.val q.val = joint (markedVolume S β o) p q := by
  rw [palmJoint,finitePalm_test S β o]
  simp only [joint,mem_liftCluster]

theorem finitePalm_visit_le (S : Finset Site) {β : ℝ} (hβ : 0 ≤ β)
    (hs : Summable (G β)) (o v : Site) :
    palmJoint (finitePalm S β o) v v ≤ 2 * G β (v-o) := by
  by_cases h : o ∈ S ∧ v ∈ S
  · rw [finitePalm_joint S β ⟨o,h.1⟩ ⟨v,h.2⟩ ⟨v,h.2⟩]
    exact markedVolume_visit_le S hβ hs _ _
  · have hz (K) : finitePalm S β o K * (if v ∈ K ∧ v ∈ K then 1 else 0) = 0 := by
      by_cases hk : finitePalm S β o K = 0
      · simp [hk]
      obtain ⟨ho,hK⟩ := finitePalm_support S β o K hk
      have hv : v ∉ K := fun hv => h ⟨hK ho,hK hv⟩
      simp [hv]
    simp only [palmJoint,hz,tsum_zero]
    exact mul_nonneg (by norm_num) (G_nonneg hβ _)

/-- Once a component is included, any further enlargement only
decreases its exact mass. -/
theorem volume_cluster_antitone {S T K : Finset Site} (hst : S ⊆ T) (hk : K ⊆ S)
    {β : ℝ} (hβ : 0 ≤ β) {x y : Site} (hx : x ∈ K) (hy : y ∈ K) :
    clusterMass (graph T) (fun _ => β) x y ↑K ≤
      clusterMass (graph S) (fun _ => β) x y ↑K := by
  let s := volumeInclusion hst
  let L := pad s.edges (fun _ => β)
  have he : clusterMass (graph T) L x y ↑K = clusterMass (graph S) (fun _ => β) x y ↑K := by
    have him : s.vertices '' (↑K : Set Site) = (↑K : Set Site) := Set.image_id _
    have hp := s.clusterMass_pad (fun _ => β) x y ↑K
    rw [him] at hp
    exact hp
  have hL (f) : 0 ≤ L f ∧ L f ≤ β := by
    by_cases hf : f ∈ Set.range s.edges
    · obtain ⟨e,rfl⟩ := hf
      simp [L,hβ]
    · simp [L,pad_out s.edges (fun _ => β) _ hf,hβ]
  rw [← he]
  refine clusterMass_antitone _ _ _ _ _ _ hx hy (fun e => (hL e).1) (fun e => (hL e).2) ?_
  intro f hl hr
  have hf : f.val ∈ bonds S :=
    mem_bonds.mpr ⟨⟨hk hl,hk hr⟩,(mem_bonds.mp f.property).2⟩
  have h : s.edges ⟨f.val,hf⟩ = f := Subtype.ext rfl
  calc
    _ = L (s.edges ⟨f.val,hf⟩) := congrArg L h.symm
    _ = _ := pad_image s.edges (fun _ => β) _

theorem finitePalm_antitone {S T K : Finset Site} (hst : S ⊆ T) (hk : K ⊆ S)
    {β : ℝ} (hβ : 0 ≤ β) (o : Site) :
    finitePalm T β o K ≤ finitePalm S β o K := by
  by_cases ho : o ∈ K
  · rw [finitePalm,finitePalm,if_pos ⟨ho,hk.trans hst⟩,if_pos ⟨ho,hk⟩]
    exact sum_le_sum fun _ hx => sum_le_sum fun _ hy =>
      mul_le_mul_of_nonneg_left (volume_cluster_antitone hst hk hβ hx hy) (mul_self_nonneg _)
  · simp [finitePalm,ho]

/-- Infinite-volume candidate on the countable space of finite clusters.
The next step is to prove that no mass escapes. -/
def palmLaw (β : ℝ) (o : Site) (K : Finset Site) : ℝ :=
  ⨅ S : Finset Site, finitePalm (K ∪ S) β o K

theorem palmLaw_nonneg {β : ℝ} (hβ : 0 ≤ β) (o : Site) (K : Finset Site) :
    0 ≤ palmLaw β o K :=
  le_ciInf fun _ => finitePalm_nonneg _ hβ _ _

theorem palmLaw_le {β : ℝ} (hβ : 0 ≤ β) (o : Site) {S K : Finset Site} (hk : K ⊆ S) :
    palmLaw β o K ≤ finitePalm S β o K := by
  have hb : BddBelow (Set.range fun L : Finset Site => finitePalm (K ∪ L) β o K) :=
    ⟨0,by rintro _ ⟨_,rfl⟩; exact finitePalm_nonneg _ hβ _ _⟩
  simpa only [union_eq_right.mpr hk] using (ciInf_le hb S)

theorem palmLaw_root {β : ℝ} (hβ : 0 ≤ β) (o : Site) (K : Finset Site)
    (h : palmLaw β o K ≠ 0) : o ∈ K := by
  have hn := lt_of_lt_of_le (lt_of_le_of_ne (palmLaw_nonneg hβ o K) (Ne.symm h))
    (palmLaw_le hβ o (Subset.refl K))
  exact (finitePalm_support K β o K hn.ne').1

theorem finitePalm_tendsto {β : ℝ} (hβ : 0 ≤ β) (o : Site) (K : Finset Site) :
    Tendsto (fun S => finitePalm S β o K) atTop (𝓝 (palmLaw β o K)) := by
  have hb : BddBelow (Set.range fun L : Finset Site => finitePalm (K ∪ L) β o K) :=
    ⟨0,by rintro _ ⟨_,rfl⟩; exact finitePalm_nonneg _ hβ _ _⟩
  have hm : Antitone (fun L : Finset Site => finitePalm (K ∪ L) β o K) :=
    fun _ _ h => finitePalm_antitone (union_subset_union (Subset.refl K) h)
      subset_union_left hβ o
  apply (tendsto_atTop_ciInf hm hb).congr'
  filter_upwards [eventually_ge_atTop K] with S h
  rw [union_eq_right.mpr h]

end
end IsingLattice
