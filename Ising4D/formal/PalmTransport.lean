import Ising4D.formal.PalmLimit

/-!
# Transport of marked intersections

Both components are actual infinite-volume limits of the rooted
two-current law. Translation acts on the finite sets of visited sites.
Rerooting at a common site is an identity for the unnormalised mass
of a test, including tests of the full pair of components.
-/

namespace IsingLattice

open IsingCurrent IsingCurrent.Palm Finset Filter
open scoped Classical Topology
noncomputable section

theorem shiftEdges_surjective (S : Finset Site) (z : Site) :
    Function.Surjective (shiftEdges S z) := by
  intro f
  obtain ⟨⟨hl,hr⟩,i,hi⟩ := mem_bonds.mp f.property
  obtain ⟨x,hx,hx'⟩ := mem_map.mp hl
  obtain ⟨y,hy,hy'⟩ := mem_map.mp hr
  have he : (x,y) ∈ bonds S := by
    refine mem_bonds.mpr ⟨⟨hx,hy⟩,i,?_⟩
    rw [← hx',← hy',shift_apply,shift_apply,add_right_comm] at hi
    exact add_right_cancel hi
  exact ⟨⟨(x,y),he⟩,Subtype.ext (Prod.ext hx' hy')⟩

theorem volume_cluster_shift (S K : Finset Site) (β : ℝ) (x y z : Site) :
    clusterMass (graph (S.map (shift z))) (fun _ => β)
      (shift z x) (shift z y) ↑(K.map (shift z)) =
    clusterMass (graph S) (fun _ => β) x y ↑K := by
  have h := (shiftInclusion S z).clusterMass_pad (fun _ => β) x y ↑K
  have hp : pad (shiftInclusion S z).edges (fun _ => β) = fun _ => β := by
    funext f
    obtain ⟨e,rfl⟩ := shiftEdges_surjective S z f
    exact pad_image (shiftInclusion S z).edges (fun _ => β) e
  rw [hp] at h
  rw [coe_map]
  exact h

theorem finitePalm_shift (S K : Finset Site) (β : ℝ) (o z : Site) :
    finitePalm (S.map (shift z)) β (o+z) (K.map (shift z)) = finitePalm S β o K := by
  change finitePalm _ _ (shift z o) _ = _
  simp only [finitePalm,Finset.mem_map',map_subset_map,sum_map,volume_cluster_shift]

/-- Translation of finite subsets as a bijection. -/
def shiftCluster (z : Site) : Finset Site ≃ Finset Site :=
  (Equiv.addRight z).finsetCongr

theorem shiftCluster_apply (z : Site) (K : Finset Site) :
    shiftCluster z K = K.map (shift z) := rfl

theorem shiftCluster_tendsto (z : Site) :
    Tendsto (shiftCluster z) atTop atTop := by
  apply tendsto_atTop.2
  intro K
  obtain ⟨S,rfl⟩ := (shiftCluster z).surjective K
  filter_upwards [eventually_ge_atTop S] with T hT
  exact map_subset_map.mpr hT

theorem palmLaw_shift {β : ℝ} (hβ : 0 ≤ β) (o z : Site) (K : Finset Site) :
    palmLaw β (o+z) (shiftCluster z K) = palmLaw β o K := by
  have ht := (finitePalm_tendsto hβ (o+z) (shiftCluster z K)).comp (shiftCluster_tendsto z)
  simp only [Function.comp_def,shiftCluster_apply,finitePalm_shift] at ht
  exact tendsto_nhds_unique ht (finitePalm_tendsto hβ o K)

abbrev PalmPair := Finset Site × Finset Site

/-- Two independent components, each made of two arms with the same root. -/
def commonLaw (β : ℝ) (o : Site) (P : PalmPair) : ℝ :=
  palmLaw β o P.1 * palmLaw β o P.2

theorem commonLaw_nonneg {β : ℝ} (hβ : 0 ≤ β) (o : Site) (P : PalmPair) :
    0 ≤ commonLaw β o P :=
  mul_nonneg (palmLaw_nonneg hβ o P.1) (palmLaw_nonneg hβ o P.2)

theorem commonLaw_mass {β : ℝ} (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) :
    HasSum (commonLaw β o) 1 := by
  simpa only [one_mul] using hasSum_real_mul (palmLaw_mass hβ hs o) (palmLaw_mass hβ hs o)

def commonSites (P : PalmPair) : Finset Site := P.1 ∩ P.2

theorem commonLaw_root {β : ℝ} (hβ : 0 ≤ β) (o : Site) (P : PalmPair)
    (h : commonLaw β o P ≠ 0) : o ∈ commonSites P := by
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
  exact mem_inter.mpr ⟨palmLaw_root hβ _ _ h₁,palmLaw_root hβ _ _ h₂⟩

theorem commonLaw_reroot {β : ℝ} (hβ : 0 ≤ β) (o p : Site) (P : PalmPair) :
    (if p ∈ commonSites P then commonLaw β o P else 0) =
    (if o ∈ commonSites P then commonLaw β p P else 0) := by
  by_cases hp : p ∈ commonSites P
  · by_cases ho : o ∈ commonSites P
    · rw [if_pos hp,if_pos ho,commonLaw,commonLaw,
        palmLaw_reroot β (mem_inter.mp ho).1 (mem_inter.mp hp).1,
        palmLaw_reroot β (mem_inter.mp ho).2 (mem_inter.mp hp).2]
    · rw [if_neg ho,if_pos hp]
      exact Classical.byContradiction fun h => ho (commonLaw_root hβ _ _ h)
  · have hz : commonLaw β p P = 0 := Classical.byContradiction fun h =>
      hp (commonLaw_root hβ _ _ h)
    simp [hp,hz]

def shiftPair (z : Site) : PalmPair ≃ PalmPair :=
  (shiftCluster z).prodCongr (shiftCluster z)

theorem commonLaw_shift {β : ℝ} (hβ : 0 ≤ β) (o z : Site) (P : PalmPair) :
    commonLaw β (o+z) (shiftPair z P) = commonLaw β o P :=
  congrArg₂ (· * ·) (palmLaw_shift hβ o z P.1) (palmLaw_shift hβ o z P.2)

theorem mem_shift_common (z p : Site) (P : PalmPair) :
    p+z ∈ commonSites (shiftPair z P) ↔ p ∈ commonSites P := by
  change shift z p ∈ P.1.map (shift z) ∩ P.2.map (shift z) ↔ _
  simp only [commonSites,mem_inter,Finset.mem_map']

/-- At a prescribed mark p, transport the pair back to the origin.
The old root becomes -p. Both statements include summability of the
tested mass, so this identity is meaningful even for growing tests. -/
theorem common_transport {β : ℝ} (hβ : 0 ≤ β) (p : Site) (f : PalmPair → ℝ) (a : ℝ) :
    HasSum (fun P => (if p ∈ commonSites P then commonLaw β 0 P else 0) *
      f ((shiftPair p).symm P)) a ↔
    HasSum (fun P => (if -p ∈ commonSites P then commonLaw β 0 P else 0) * f P) a := by
  rw [← (shiftPair p).hasSum_iff]
  apply iff_of_eq
  congr 1
  funext P
  have h0 := mem_shift_common p (-p) P
  rw [neg_add_cancel] at h0
  have hw := commonLaw_shift hβ 0 p P
  rw [zero_add] at hw
  simp only [Function.comp_apply,Equiv.symm_apply_apply,commonLaw_reroot hβ 0 p,h0,hw]

theorem common_test_summable {β : ℝ} (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site)
    (f : PalmPair → ℝ) {M : ℝ} (hf : ∀ P, |f P| ≤ M) :
    Summable (fun P => commonLaw β o P * f P) := by
  refine Summable.of_norm_bounded _ ((commonLaw_mass hβ hs o).summable.mul_right M) fun P => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (commonLaw_nonneg hβ o P)]
  exact mul_le_mul_of_nonneg_left (hf P) (commonLaw_nonneg hβ o P)

/-- Number of common sites in a finite set of lattice coordinates. -/
def commonCount (A : Finset Site) (P : PalmPair) : ℝ :=
  ∑ p ∈ A, if p ∈ commonSites P then 1 else 0

theorem commonCount_card (A : Finset Site) (P : PalmPair) :
    commonCount A P = ((A ∩ commonSites P).card : ℝ) := by
  rw [commonCount,sum_boole,filter_mem_eq_inter]

/-- Transport summed over a reflection-symmetric annulus.
The mark remains inside the sum before the expectation is taken. -/
theorem common_annulus_transport {β : ℝ} (hβ : 0 ≤ β) (hs : Summable (G β))
    (A : Finset Site) (hA : ∀ p ∈ A, -p ∈ A)
    (f : PalmPair → ℝ) {M : ℝ} (hf : ∀ P, |f P| ≤ M) :
    (∑' P, commonLaw β 0 P * ∑ p ∈ A,
      if p ∈ commonSites P then f ((shiftPair p).symm P) else 0) =
    ∑' P, commonLaw β 0 P * (commonCount A P * f P) := by
  let t := fun (p : Site) (P : PalmPair) =>
    (if p ∈ commonSites P then commonLaw β 0 P else 0) * f P
  have htt (p : Site) : Summable (t p) := by
    have hm : 0 ≤ M := (abs_nonneg _).trans (hf (∅,∅))
    have ht := common_test_summable hβ hs 0
      (fun P => if p ∈ commonSites P then f P else 0) (M := M) (fun P => by
        by_cases h : p ∈ commonSites P <;> simp [h,hf P,hm])
    simpa only [t,mul_ite,mul_zero,ite_mul,zero_mul] using ht
  have he := hasSum_sum (s := A) (f := fun p P =>
      (if p ∈ commonSites P then commonLaw β 0 P else 0) * f ((shiftPair p).symm P))
    (a := fun p => ∑' P, t (-p) P)
    (fun p _ => (common_transport hβ p f _).mpr (htt (-p)).hasSum)
  have hr := hasSum_sum (s := A) (f := t) (a := fun p => ∑' P, t p P)
    (fun p _ => (htt p).hasSum)
  have hneg : (∑ p ∈ A, ∑' P, t (-p) P) = ∑ p ∈ A, ∑' P, t p P :=
    sum_nbij' (fun p => -p) (fun p => -p) hA hA (fun p _ => neg_neg p)
      (fun p _ => neg_neg p) (fun _ _ => rfl)
  calc
    _ = ∑ p ∈ A, ∑' P, t (-p) P := by
      rw [← he.tsum_eq]
      simp only [mul_sum,mul_ite,mul_zero,ite_mul,zero_mul]
    _ = _ := by
      rw [hneg,← hr.tsum_eq]
      simp only [commonCount,t,sum_mul,mul_sum,mul_ite,mul_zero,ite_mul,zero_mul,one_mul]

/-- Ordered pairs satisfying a prescribed geometric constraint. -/
def commonPairs (A : Finset (Site × Site)) (P : PalmPair) : ℝ :=
  ∑ z ∈ A, if z.1 ∈ commonSites P ∧ z.2 ∈ commonSites P then 1 else 0

theorem commonCount_sq (A : Finset Site) (P : PalmPair) :
    commonCount A P ^ 2 = commonPairs (A ×ˢ A) P := by
  rw [commonCount,pow_two,sum_mul_sum,commonPairs,sum_product]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases hp : p ∈ commonSites P <;> by_cases hq : q ∈ commonSites P <;> simp [hp,hq]

theorem common_joint {β : ℝ} (hβ : 0 ≤ β) (hs : Summable (G β)) (o p q : Site) :
    HasSum (fun P => commonLaw β o P *
      (if p ∈ commonSites P ∧ q ∈ commonSites P then 1 else 0))
      (palmJoint (palmLaw β o) p q ^ 2) := by
  let f (K : Finset Site) := palmLaw β o K * (if p ∈ K ∧ q ∈ K then 1 else 0)
  have h (K : Finset Site) : 0 ≤ f K ∧ f K ≤ palmLaw β o K := by
    by_cases hK : p ∈ K ∧ q ∈ K <;> simp [f,hK,palmLaw_nonneg hβ o K]
  have he : HasSum f (palmJoint (palmLaw β o) p q) :=
    (Summable.of_nonneg_of_le (fun K => (h K).1) (fun K => (h K).2)
      (palmLaw_summable hβ hs o)).hasSum
  rw [pow_two]
  refine (hasSum_real_mul he he).congr_fun fun ⟨K,L⟩ => ?_
  by_cases hp : p ∈ K <;> by_cases hq : q ∈ K <;>
    by_cases hp' : p ∈ L <;> by_cases hq' : q ∈ L <;>
      simp [hp,hq,hp',hq',f,commonLaw,commonSites]

theorem common_mean {β : ℝ} (hβ : 0 ≤ β) (hs : Summable (G β)) (A : Finset Site) :
    HasSum (fun P => commonLaw β 0 P * commonCount A P)
      (∑ p ∈ A, visit β p ^ 2) := by
  have h := hasSum_sum (s := A) (f := fun p P => commonLaw β 0 P *
      (if p ∈ commonSites P ∧ p ∈ commonSites P then 1 else 0))
    (a := fun p => visit β p ^ 2) (fun p _ => common_joint hβ hs 0 p p)
  simpa only [commonCount,mul_sum,and_self] using h

/-- The Laplace time is the actual visit bubble, including the origin. -/
theorem common_box_mean {β : ℝ} (hβ : 0 ≤ β) (hs : Summable (G β)) (R : ℕ) :
    HasSum (fun P => commonLaw β 0 P * commonCount (box R) P)
      (4 * visitBubble β R) := by
  rw [visitBubble,mul_div_cancel₀ _ (show (4 : ℝ) ≠ 0 by norm_num)]
  exact common_mean hβ hs _

theorem common_pairs_sum {β : ℝ} (hβ : 0 ≤ β) (hs : Summable (G β))
    (A : Finset (Site × Site)) :
    HasSum (fun P => commonLaw β 0 P * commonPairs A P)
      (∑ z ∈ A, palmJoint (palmLaw β 0) z.1 z.2 ^ 2) := by
  have h := hasSum_sum (s := A) (f := fun (z : Site × Site) (P : PalmPair) => commonLaw β 0 P *
      (if z.1 ∈ commonSites P ∧ z.2 ∈ commonSites P then 1 else 0))
    (a := fun (z : Site × Site) => palmJoint (palmLaw β 0) z.1 z.2 ^ 2)
    (fun (z : Site × Site) _ => common_joint hβ hs 0 z.1 z.2)
  simpa only [commonPairs,mul_sum] using h

theorem common_pairs_bound {β : ℝ} (hβ : 0 ≤ β) (hs : Summable (G β))
    (A : Finset (Site × Site)) (S : Finset Site)
    (hS : ∀ z ∈ A, z.1 ∈ S ∧ z.2 ∈ S ∧ z.1-z.2 ∈ S) :
    (∑' P, commonLaw β 0 P * commonPairs A P) ≤ 36 * (∑ p ∈ S, G β p ^ 2) ^ 2 := by
  rw [(common_pairs_sum hβ hs A).tsum_eq]
  refine le_trans (sum_le_sum (s := A) ?_) (sum_diagram (G β) A S hS)
  intro z _
  simpa only [sub_zero] using palmLaw_pair hβ hs 0 z.1 z.2

/-- The full-box bound, retaining pairs with a repeated site. -/
theorem common_second_moment {β : ℝ} (hβ : 0 ≤ β) (hs : Summable (G β)) (R : ℕ) :
    (∑' P, commonLaw β 0 P * commonCount (box R) P ^ 2) ≤
      36 * bubble (G β) (2*R) ^ 2 := by
  simp_rw [commonCount_sq]
  exact common_pairs_bound hβ hs _ _ (box_increments R)

/-- Eq:farcommon for the lattice law at every summable temperature. -/
theorem common_far_moment {β : ℝ} (hβ : 0 ≤ β) (hs : Summable (G β))
    (R L : ℕ) (hL : L ≤ R) :
    (∑' P, commonLaw β 0 P * commonPairs (farPairs R L) P) ≤
      36 * (bubble (G β) (2*R) - bubble (G β) L) ^ 2 := by
  have hsub : box L ⊆ box (2*R) := box_mono (by omega)
  have he : bubble (G β) (2*R) - bubble (G β) L = ∑ p ∈ box (2*R) \ box L, G β p ^ 2 :=
    (eq_sub_iff_add_eq.mpr (sum_sdiff hsub)).symm
  rw [he]
  exact common_pairs_bound hβ hs _ _ (far_increments R L)

end
end IsingLattice
