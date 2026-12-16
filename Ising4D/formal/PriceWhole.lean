import Ising4D.formal.PriceInverse
import Ising4D.formal.PalmMoment
import Ising4D.formal.ArmLimit

/-!
# Whole-component inverses in the free volume limit

The comparison uses whole finite-volume components under the original
χ denominator. Their pair law converges against every fixed bounded
test. This identifies the reciprocal after translation to a fixed mark.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent Price PalmEstimate HitSquare Ordered Finset Filter
open scoped Classical Topology

variable {β : ℝ}

/-- Two independent whole components in a finite volume. -/
def pairPalm (S : Finset Site) (β : ℝ) (o : Site) (P : PalmPair) : ℝ :=
  finitePalm S β o P.1 * finitePalm S β o P.2

theorem pairPalm_summable (S : Finset Site) (β : ℝ) (o : Site) :
    Summable (pairPalm S β o) :=
  (hasSum_real_mul (finitePalm_summable S β o).hasSum (finitePalm_summable S β o).hasSum).summable

theorem pairPalm_nonneg (S : Finset Site) (hβ : 0 ≤ β) (o : Site) (P : PalmPair) :
    0 ≤ pairPalm S β o P :=
  mul_nonneg (finitePalm_nonneg S hβ o _) (finitePalm_nonneg S hβ o _)

theorem pairPalm_test (S : Finset Site) (hβ : 0 ≤ β) (o : S) (F : PalmPair → ℝ)
    {M : ℝ} (hf : ∀ P, |F P| ≤ M) :
    (∑' P, pairPalm S β o.val P * F P) =
      integral (markedVolume S β o) (fun K => integral (markedVolume S β o)
        (fun L => F (liftCluster S K,liftCluster S L))) := by
  have ht : Summable (fun P => pairPalm S β o.val P * F P) := by
    refine Summable.of_norm_bounded _ ((pairPalm_summable S β o.val).mul_right M) fun P => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pairPalm_nonneg S hβ o.val P)]
    exact mul_le_mul_of_nonneg_left (hf P) (pairPalm_nonneg S hβ o.val P)
  rw [ht.tsum_prod]
  simp only [pairPalm,mul_assoc,tsum_mul_left]
  rw [finitePalm_test S β o]
  refine sum_congr rfl fun K _ => congrArg (_ * ·) ?_
  exact finitePalm_test S β o (fun L => F (liftCluster S K,L))

theorem pairPalm_tendsto (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) (F : PalmPair → ℝ)
    {M : ℝ} (hf : ∀ P, |F P| ≤ M) :
    Tendsto (fun S => ∑' P, pairPalm S β o P * F P) atTop
      (𝓝 (∑' P, commonLaw β o P * F P)) := by
  apply moving_bounded_test (fun S => pairPalm_nonneg S hβ o) (fun S => pairPalm_summable S β o)
    (commonLaw_mass hβ hs o).summable
    (fun P => (finitePalm_tendsto hβ o P.1).mul (finitePalm_tendsto hβ o P.2))
    _ (fun _ => hf) (fun _ => tendsto_const_nhds)
  have ht (S) : (∑' P, pairPalm S β o P) =
      (∑' K, finitePalm S β o K) * (∑' L, finitePalm S β o L) :=
    (hasSum_real_mul (finitePalm_summable S β o).hasSum
      (finitePalm_summable S β o).hasSum).tsum_eq
  simp_rw [ht]
  rw [(commonLaw_mass hβ hs o).tsum_eq]
  simpa only [one_mul] using (finitePalm_mass_tendsto hβ hs o).mul
    (finitePalm_mass_tendsto hβ hs o)

theorem reciprocal_unit (D : Finset Site) (P : PalmPair) : |(commonCount D P)⁻¹| ≤ 1 := by
  rw [commonCount_card,abs_of_nonneg (by positivity)]
  by_cases he : (D ∩ commonSites P).card = 0
  · simp [he]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he)

def volumeReciprocal (S : Finset Site) (β : ℝ) (o : Site) (n : ℕ) : ℝ :=
  ∑' P, pairPalm S β o P * (commonCount ((box n).map (shift o)) P)⁻¹

theorem volumeReciprocal_tendsto (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) (n : ℕ) :
    Tendsto (fun S => volumeReciprocal S β o n) atTop
      (𝓝 (mean β (fun P => (commonCount (box n) P)⁻¹))) := by
  have he := pairPalm_tendsto hβ hs o _ (reciprocal_unit ((box n).map (shift o)))
  suffices h : (∑' P, commonLaw β o P * (commonCount ((box n).map (shift o)) P)⁻¹) =
      mean β (fun P => (commonCount (box n) P)⁻¹) by rw [← h]; exact he
  rw [← (shiftPair o).tsum_eq,mean]
  refine tsum_congr fun P => ?_
  have hp := commonLaw_shift hβ 0 o P
  rw [zero_add] at hp
  rw [hp,← commonCount_shift,Equiv.symm_apply_apply]

theorem shifted_count (S : Finset Site) (a : S) (n : ℕ)
    (ha : (box n).map (shift a.val) ⊆ S) (K L : Set S) :
    commonCount ((box n).map (shift a.val)) (liftCluster S K,liftCluster S L) =
      HitSquare.count (K ∩ {z | radiusAt S a.val z ≤ n}) (L ∩ {z | radiusAt S a.val z ≤ n}) := by
  let A := (box n).map (shift a.val)
  have hA : A = S.filter (· ∈ A) := by
    ext x
    exact ⟨fun h => mem_filter.mpr ⟨ha h,h⟩,fun h => (mem_filter.mp h).2⟩
  rw [commonCount,show (box n).map (shift a.val) = S.filter (· ∈ A) from hA,
    sum_filter,← sum_coe_sort]
  refine sum_congr rfl fun z _ => ?_
  have hq : z.val ∈ A ↔ radiusAt S a.val z ≤ n := by
    rw [show A = _ from rfl,mem_shift_box,← maxRadius_le,maxRadius_symm]
    rfl
  simp only [commonSites,mem_inter,mem_liftCluster,hq,seen,Set.mem_inter_iff,Set.mem_setOf_eq]
  split_ifs <;> norm_num <;> tauto

theorem volumeReciprocal_in (S : Finset Site) (hβ : 0 ≤ β) (a : S) (n : ℕ)
    (ha : (box n).map (shift a.val) ⊆ S) :
    volumeReciprocal S β a.val n =
      cutInverse (markedVolume S β a) {z | radiusAt S a.val z ≤ n} := by
  rw [volumeReciprocal,pairPalm_test S hβ a _ (reciprocal_unit _)]
  simp only [cutInverse,shifted_count S a n ha,price]

end
end IsingLattice
