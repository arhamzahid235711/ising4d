import Ising4D.formal.SingleLaw
import Ising4D.formal.Overlap

/-!
# Model-specific overlap inequalities

In the abstract second-moment theorem take Ω to be the finite subsets
of the lattice, p the actual single source law and S its indicator
profile. For the translated hit bound we translate the second *law*
and use only the implication from intersection of two components
to connection of the roots in the sum of their currents.
-/

namespace IsingLattice.Cylinder

noncomputable section

open IsingCurrent MeasureTheory IsingOverlap
open scoped Topology ENNReal Classical

variable {β : ℝ}

def profile (K : Finset Site) (x : Site) : ℝ≥0∞ := if x ∈ K then 1 else 0

theorem profile_visit (hβ : 0 ≤ β) (hs : Summable (G β)) (a x : Site) :
    ∑' K, singleLaw β a K * profile K x = starCurrent β a (visits a x) := by
  have he (K n) (hn : n ∈ singleEvent a K) : n ∈ visits a x ↔ x ∈ K := by
    change x ∈ cluster latticeGraph n a ↔ _
    rw [show cluster latticeGraph n a = ↑K from hn]
    rfl
  rw [single_family hβ hs a _ (fun K => x ∈ K) he]
  refine tsum_congr fun K => ?_
  by_cases h : x ∈ K <;> simp [profile,h]

theorem profile_two (hβ : 0 ≤ β) (hs : Summable (G β)) (a x y : Site) :
    ∑' K, singleLaw β a K * (profile K x * profile K y) =
      starCurrent β a (visits a x ∩ visits a y) := by
  have he (K n) (hn : n ∈ singleEvent a K) :
      n ∈ visits a x ∩ visits a y ↔ x ∈ K ∧ y ∈ K := by
    change x ∈ cluster latticeGraph n a ∧ y ∈ cluster latticeGraph n a ↔ _
    rw [show cluster latticeGraph n a = ↑K from hn]
    rfl
  rw [single_family hβ hs a _ (fun K => x ∈ K ∧ y ∈ K) he]
  refine tsum_congr fun K => ?_
  by_cases hx : x ∈ K <;> by_cases hy : y ∈ K <;> simp [profile,hx,hy]

theorem profile_size (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) :
    ∑' K, singleLaw β a K * ∑' x, profile K x = ∑' x, starCurrent β a (visits a x) := by
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun x => profile_visit hβ hs a x

theorem profile_visit_bound (hβ : 0 ≤ β) (hs : Summable (G β)) (x d : Site) :
    ∑' K, singleLaw β 0 K * (profile K x * profile K (x+d)) ≤
      ENNReal.ofReal (G β x) * ENNReal.ofReal (G β d) +
      ENNReal.ofReal (G β (x+d)) * ENNReal.ofReal (G β d) :=
  (profile_two hβ hs 0 x (x+d)).trans_le (star_two_le hβ hs x d)

theorem overlap_point {K L : Finset Site} {b : Site} (h : overlap (profile K) (profile L) b ≠ 0) :
    ∃ x ∈ K, x-b ∈ L := by
  by_contra! hn
  have hz (x) : profile K x * profile L (x-b) = 0 := by
    by_cases hx : x ∈ K
    · simp [profile,hn x hx]
    · simp [profile,hx]
  exact h (by simp only [overlap,hz,tsum_zero])

abbrev Shapes := Finset Site × Finset Site

def shapeEvent (b : Site) (k : Shapes) : Set (Counts Edge × Counts Edge) :=
  singleEvent 0 k.1 ×ˢ singleEvent b (shiftCluster b k.2)

theorem shapeEvent_measurable (b : Site) (k : Shapes) : MeasurableSet (shapeEvent b k) :=
  (singleEvent_measurable _ _).prod (singleEvent_measurable _ _)

theorem shapeEvent_disjoint (b : Site) : Pairwise (Function.onFun Disjoint (shapeEvent b)) := by
  intro k l h
  refine Set.disjoint_left.mpr fun p hk hl => ?_
  have h1 : k.1 = l.1 := by_contra fun hn =>
    Set.disjoint_left.mp (singleEvent_disjoint 0 hn) hk.1 hl.1
  have h2 : shiftCluster b k.2 = shiftCluster b l.2 := by_contra fun hn =>
    Set.disjoint_left.mp (singleEvent_disjoint b hn) hk.2 hl.2
  exact h (Prod.ext h1 ((shiftCluster b).injective h2))

theorem shapeEvent_mass (hβ : 0 ≤ β) (hs : Summable (G β)) (b : Site) (k : Shapes) :
    ((starCurrent β 0).prod (starCurrent β b)) (shapeEvent b k) =
      singleLaw β 0 k.1 * singleLaw β 0 k.2 := by
  letI := starCurrent_isProbability hβ hs b
  have h := singleLaw_shift hβ hs 0 b k.2
  rw [zero_add] at h
  rw [shapeEvent,Measure.prod_prod,← h]
  rfl

theorem shapeEvent_hit (b : Site) (k : Shapes)
    (h : overlap (profile k.1) (profile k.2) b ≠ 0) :
    shapeEvent b k ⊆ (avoid 0 b)ᶜ := by
  obtain ⟨x,hx,hy⟩ := overlap_point h
  have hm : x ∈ shiftCluster b k.2 := Finset.mem_map.mpr ⟨x-b,hy,sub_add_cancel _ _⟩
  intro p hp
  have h₁ : x ∈ cluster latticeGraph p.1 0 := by
    rw [show cluster latticeGraph p.1 0 = ↑k.1 from hp.1]
    exact hx
  have h₂ : x ∈ cluster latticeGraph p.2 b := by
    rw [show cluster latticeGraph p.2 b = ↑(shiftCluster b k.2) from hp.2]
    exact hm
  have hj : Joined latticeGraph (p.1+p.2) 0 b :=
    (Joins.mono h₁ le_self_add).trans (Joins.mono h₂ le_add_self).symm
  exact fun hh => hh hj

theorem shape_hit_bound (hβ : 0 ≤ β) (hs : Summable (G β)) (b : Site) :
    ∑' k : Shapes, singleLaw β 0 k.1 * singleLaw β 0 k.2 *
        IsingOverlap.hit (overlap (profile k.1) (profile k.2) b) ≤
      ((starCurrent β 0).prod (starCurrent β b)) (avoid 0 b)ᶜ := by
  let T := fun k : Shapes => if overlap (profile k.1) (profile k.2) b = 0 then ∅ else shapeEvent b k
  have ht (k) : T k ⊆ shapeEvent b k := by
    unfold T
    split
    · exact Set.empty_subset _
    · exact Set.Subset.rfl
  have hm (k) : MeasurableSet (T k) := by
    unfold T
    split
    · exact MeasurableSet.empty
    · exact shapeEvent_measurable _ _
  have hd : Pairwise (Function.onFun Disjoint T) :=
    fun k l h => (shapeEvent_disjoint b h).mono (ht k) (ht l)
  have hi : (⋃ k, T k) ⊆ (avoid 0 b)ᶜ := by
    refine Set.iUnion_subset fun k => ?_
    unfold T
    split
    · exact Set.empty_subset _
    · exact shapeEvent_hit _ _ (by assumption)
  refine le_trans ?_ (measure_mono hi)
  rw [measure_iUnion hd hm]
  refine le_of_eq (tsum_congr fun k => ?_)
  by_cases h : overlap (profile k.1) (profile k.2) b = 0 <;>
    simp [IsingOverlap.hit,T,h,shapeEvent_mass hβ hs]

def shiftFirst : (Finset Site × Finset Site × Site) ≃ (Site × Shapes) where
  toFun p := (p.2.2,p.1,p.2.1)
  invFun p := (p.2.1,p.2.2,p.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem profile_hits (hβ : 0 ≤ β) (hs : Summable (G β)) :
    ∑' z, IsingOverlap.pairW (singleLaw β 0) z * IsingOverlap.hit (mark profile z) ≤
      ∑' b, ((starCurrent β 0).prod (starCurrent β b)) (avoid 0 b)ᶜ := by
  rw [← shiftFirst.symm.tsum_eq
    (fun z => IsingOverlap.pairW (singleLaw β 0) z * IsingOverlap.hit (mark profile z)),
    ENNReal.tsum_prod']
  exact ENNReal.tsum_le_tsum fun b => shape_hit_bound hβ hs b

end
end IsingLattice.Cylinder
