import Ising4D.formal.ArmTransport
import Ising4D.formal.CouplingG
import Ising4D.formal.Omission

/-!
# The susceptibility-normalised charge representation of g

Translate the entire exhausted volume, holes and labels together.
Summability of the lattice two-point function suffices for all
exchanges of sums. The diagonal response to an isolated site is
included by the surviving-label convention.
-/

namespace IsingLattice.Charges

open Finset Filter CurrentSwitch IsingCurrent IsingCurrent.Ordered Depleted Loss
open scoped Classical Topology
noncomputable section

variable {β : ℝ}

theorem spinPair_shift (S : Finset Site) (β : ℝ) (a x z : Site) :
    spinPair (shiftCluster z S) β (a+z) (x+z) = spinPair S β a x := by
  have h := (shiftInclusion S z).correlation_pad (fun _ => β) (pair a x)
  have hp : pad (shiftInclusion S z).edges (fun _ => β) = fun _ => β := by
    funext f
    obtain ⟨e,rfl⟩ := shiftEdges_surjective S z f
    exact pad_image (shiftInclusion S z).edges (fun _ => β) e
  rw [hp,pad_pair] at h
  have he (u : Site) : u+z ∈ shiftCluster z S ↔ u ∈ S := Finset.mem_map' (shift z)
  by_cases hl : a ∈ S ∧ x ∈ S
  · rw [spinPair_eq β ((he a).mpr hl.1) ((he x).mpr hl.2),spinPair_eq β hl.1 hl.2]
    exact h
  · have hu : ¬ (a+z ∈ shiftCluster z S ∧ x+z ∈ shiftCluster z S) := by
      simpa only [he] using hl
    rw [spinPair,spinPair,dif_neg hl,dif_neg hu]

theorem palmRow_shift (S : Finset Site) (β : ℝ) (a z : Site) :
    palmRow (shiftCluster z S) β (a+z) = palmRow S β a := by
  rw [palmRow,palmRow,← (Equiv.addRight z).tsum_eq (spinPair _ β (a+z))]
  exact congrArg (· / chi β) (tsum_congr fun x => spinPair_shift S β a x z)

theorem survive_shift (S : Finset Site) (F : Set Site) (z : Site) :
    survive (shiftCluster z S) (shift z '' F) = shiftCluster z (survive S F) := by
  ext y
  obtain ⟨x,rfl⟩ := (show Function.Surjective (shift z) from (Equiv.addRight z).surjective) y
  simp only [survive,shiftCluster_apply,mem_filter,Finset.mem_map',
    (shift z).injective.mem_set_image]

theorem freeRow_shift (hβ : 0 ≤ β) (hs : Summable (G β)) (a z : Site) (F : Set Site) :
    freeRow β (a+z) (shift z '' F) = freeRow β a F := by
  have ht := (row_tendsto hβ hs (a+z) (shift z '' F)).comp (shiftCluster_tendsto z)
  simp only [Function.comp_def,survive_shift,palmRow_shift] at ht
  exact tendsto_nhds_unique ht (row_tendsto hβ hs a F)

theorem earlier_shift (P : Finset Site) (v z : Site) :
    earlier (v+z) (shiftCluster z P) = shift z '' earlier v P := by
  ext y
  obtain ⟨x,rfl⟩ := (show Function.Surjective (shift z) from (Equiv.addRight z).surjective) y
  rw [(shift z).injective.mem_set_image,mem_earlier,mem_earlier,shiftCluster_apply,
    Finset.mem_map']
  simp only [shift_apply,Pi.add_apply,add_left_inj,add_lt_add_iff_right]

/-- Ordered contribution at z, the other row terminal already weighted. -/
def siteCharge (β : ℝ) (a : Site) (P : Finset Site) (z : Site) : ℝ :=
  addCost β a (earlier z P) z

theorem siteCharge_shift (hβ : 0 ≤ β) (hs : Summable (G β))
    (a z : Site) (P : Finset Site) :
    siteCharge β (a+z) (shiftCluster z P) z = siteCharge β a P 0 := by
  have he : earlier z (shiftCluster z P) = shift z '' earlier 0 P := by
    simpa only [zero_add] using earlier_shift P 0 z
  have hi : insert z (shift z '' earlier 0 P) = shift z '' insert 0 (earlier 0 P) := by
    rw [Set.image_insert_eq,shift_apply,zero_add]
  rw [siteCharge,siteCharge,addCost,addCost,he,hi,freeRow_shift hβ hs,freeRow_shift hβ hs]

attribute [local instance 2000] siteOrder

theorem siteCharge_sum (hβ : 0 ≤ β) (hs : Summable (G β)) (a : Site) (P : Finset Site) :
    ∑ z ∈ P, siteCharge β a P z = deficit β a ↑P := by
  rw [deficit,← freeRow_empty hβ hs a,← telescope]
  refine sum_congr rfl fun z _ => ?_
  rw [charge,coe_insert]
  rfl

theorem siteCharge_bounds (hβ : 0 ≤ β) (hs : Summable (G β))
    (a : Site) (P : Finset Site) (z : Site) :
    0 ≤ siteCharge β a P z ∧ siteCharge β a P z ≤ G β (a-z) := by
  rw [← G_neg hβ (a-z),neg_sub]
  exact addCost_bounds hβ hs a z _

theorem siteCharge_summable (hβ : 0 ≤ β) (hs : Summable (G β))
    (P : Finset Site) (z : Site) :
    Summable (fun a => siteCharge β a P z) :=
  Summable.of_nonneg_of_le (fun a => (siteCharge_bounds hβ hs a P z).1)
    (fun a => (siteCharge_bounds hβ hs a P z).2) (G_row_summable hs z)

/-- Both full-lattice weights are present, including at coincident labels. -/
def starCharge (β : ℝ) (P : Finset Site) (z : Site) : ℝ :=
  (∑' a, siteCharge β a P z) / chi β

theorem starCharge_shift (hβ : 0 ≤ β) (hs : Summable (G β)) (P : Finset Site) (z : Site) :
    starCharge β (shiftCluster z P) z = starCharge β P 0 := by
  rw [starCharge,starCharge,← (Equiv.addRight z).tsum_eq
    (fun a => siteCharge β a (shiftCluster z P) z)]
  exact congrArg (· / chi β) (tsum_congr fun a => siteCharge_shift hβ hs a z P)

theorem starCharge_bounds (hβ : 0 ≤ β) (hs : Summable (G β)) (P : Finset Site) (z : Site) :
    0 ≤ starCharge β P z ∧ starCharge β P z ≤ 1 := by
  have hχ := chi_pos hβ hs
  refine ⟨div_nonneg (tsum_nonneg fun a => (siteCharge_bounds hβ hs a P z).1) hχ.le,?_⟩
  rw [starCharge,div_le_iff₀ hχ,one_mul,← G_row_tsum β z]
  exact (siteCharge_summable hβ hs P z).tsum_le_tsum
    (fun a => (siteCharge_bounds hβ hs a P z).2) (G_row_summable hs z)

theorem starCharge_sum (hβ : 0 ≤ β) (hs : Summable (G β)) (P : Finset Site) :
    (∑' a, deficit β a ↑P) = chi β * ∑ z ∈ P, starCharge β P z := by
  have ht (z) (_ : z ∈ P) := siteCharge_summable hβ hs P z
  simp_rw [← siteCharge_sum hβ hs]
  rw [Summable.tsum_finsetSum ht,mul_sum]
  exact sum_congr rfl fun z _ => (mul_div_cancel₀ _ (chi_pos hβ hs).ne').symm

/-- All terms are absolutely summable before translating a site to zero. -/
theorem response_summable (hβ : 0 ≤ β) (hs : Summable (G β)) :
    Summable (Function.uncurry (fun a P => ordinaryLaw β 0 P * deficit β a ↑P)) := by
  have hn : 0 ≤ Function.uncurry (fun a P => ordinaryLaw β 0 P * deficit β a ↑P) :=
    fun _ => mul_nonneg (ordinaryLaw_nonneg hβ hs _ _) (deficit_bounds hβ hs _ _).1
  refine (summable_prod_of_nonneg hn).mpr ⟨?_,?_⟩
  · exact fun a => (ordinaryWeights hβ hs 0).integrable fun _ => deficit_abs hβ hs _ _
  · have h := freeInteraction_summable hβ hs 0
    simp_rw [freeInteraction_response hβ hs] at h
    exact h

theorem summed_response (hβ : 0 ≤ β) (hs : Summable (G β)) :
    (∑' a, freeInteraction β 0 a ∅) =
      chi β * ∑' P, ordinaryLaw β 0 P * ∑ z ∈ P, starCharge β P z := by
  have he (a : Site) : freeInteraction β 0 a ∅ =
      ∑' P, ordinaryLaw β 0 P * deficit β a ↑P := freeInteraction_response hβ hs 0 a
  rw [tsum_congr he,← (response_summable hβ hs).tsum_comm,← tsum_mul_left]
  refine tsum_congr fun P => ?_
  rw [tsum_mul_left,starCharge_sum hβ hs,mul_left_comm]

/-- Equation (gw). No spatial limit or estimated charge appears here. -/
theorem g_charge (hβ : 0 ≤ β) (hs : Summable (G β)) :
    g β = mean (palmLaw β 0) (fun P => starCharge β P 0) := by
  have he := ordinary_transport hβ hs (f := starCharge β)
    (fun P z _ => starCharge_bounds hβ hs P z) (starCharge_shift hβ hs)
  rw [g,summed_response hβ hs,he,← mul_assoc,← sq,mul_div_cancel_left₀ _ (sq_pos_of_pos
    (chi_pos hβ hs)).ne']
  rfl

end
end IsingLattice.Charges
