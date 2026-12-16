import Ising4D.formal.ContourWeight
import Ising4D.formal.WallCode
import Ising4D.formal.Critical

/-!
# An ordered phase at finite inverse temperature

The numerical value 164 is only a convenient witness. For a contour
of n bonds the energy gain in the exponential is 328 n. Prescribing at
most 325 n binary choices leaves room for the factor four in the sum.
-/

namespace IsingLattice
noncomputable section
open CurrentSwitch IsingCurrent Finset Filter
open scoped Classical Topology

namespace Contour
variable {R : ℕ} {E C : Finset Edge}

theorem code_cost (he : E ⊆ plusBonds (box R)) (hc : C ∈ candidates E) :
    4 * (2 : ℝ) ^ E.card ≤ (code E C).card * Real.exp (2 * 164 * C.card) := by
  obtain ⟨hs,hm⟩ := mem_candidates.mp hc
  obtain ⟨n,hn,_⟩ := hm.axis_lt (hs.trans he)
  have hsize := card_le_card_sdiff_add_card (s := E) (t := scope C)
  have hcap := card_scope C
  have hle : E.card + 2 ≤ (E \ scope C).card + 328 * C.card := by omega
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  calc
    _ = (2 : ℝ)^(E.card + 2) := by rw [pow_add]; ring
    _ ≤ (2 : ℝ)^((E \ scope C).card + 328 * C.card) :=
      pow_le_pow_right₀ (by norm_num) hle
    _ = (2 : ℝ)^(E \ scope C).card * 2^(328 * C.card) := pow_add _ _ _
    _ ≤ ((code E C).card : ℝ) * Real.exp 1 ^ (328 * C.card) := by
      refine mul_le_mul ?_ (pow_le_pow_left₀ (by norm_num) htwo _) (by positivity)
        (Nat.cast_nonneg _)
      exact_mod_cast code_count he hs
    _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf

theorem charge_nonneg (T : Finset Site) (β : ℝ) (C : Finset Edge) : 0 ≤ charge T β C := by
  refine sum_nonneg fun σ _ => ?_
  split
  · exact (weight_pos σ β).le
  · exact le_rfl

theorem total_charge (he : E ⊆ plusBonds (box R)) :
    4 * ∑ C ∈ candidates E, charge (box R) 164 C ≤ partition (box R) 164 := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℝ)^E.card)
  rw [← mul_assoc,mul_comm _ (4 : ℝ),mul_sum]
  calc
    _ ≤ ∑ C ∈ candidates E, ((code E C).card : ℝ) * partition (box R) 164 := by
      refine sum_le_sum fun C hc => ?_
      obtain ⟨hs,hm⟩ := mem_candidates.mp hc
      have hl := charge_le (hs.trans he) hm 164
      exact (mul_le_mul_of_nonneg_right (code_cost he hc) (charge_nonneg _ _ _)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
    _ ≤ _ := by
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (partition_pos _ _).le
      exact_mod_cast total_code he

def minusMass (T : Finset Site) (β : ℝ) : ℝ :=
  ∑ σ : Bits T, if extBit σ 0 = 1 then plusWeight T β σ else 0

theorem minusMass_union (T : Finset Site) (E : Finset Edge) (β : ℝ)
    (h : ∀ σ : Bits T, extBit σ 0 = 1 → ∃ C ∈ candidates E, C ⊆ wall σ) :
    minusMass T β ≤ ∑ C ∈ candidates E, charge T β C := by
  unfold charge minusMass
  rw [sum_comm (s := candidates E)]
  refine sum_le_sum fun σ _ => ?_
  have hh (C : Finset Edge) (_ : C ∈ candidates E) :
      0 ≤ if C ⊆ wall σ then plusWeight T β σ else 0 := by
    split
    · exact (weight_pos σ β).le
    · exact le_rfl
  by_cases hm : extBit σ 0 = 1
  · obtain ⟨C,hc,hs⟩ := h σ hm
    rw [if_pos hm]
    exact le_trans (le_of_eq (if_pos hs).symm) (single_le_sum hh hc)
  · rw [if_neg hm]
    exact sum_nonneg hh

theorem minusMass_bound (R : ℕ) :
    4 * minusMass (box R) 164 ≤ partition (box R) 164 := by
  have hu : minusMass (box R) 164 ≤
      ∑ C ∈ candidates (plusBonds (box R)), charge (box R) 164 C := by
    apply minusMass_union
    intro σ hσ
    obtain ⟨C,hc,hm⟩ := minus_has_minimal σ hσ
    exact ⟨C,mem_candidates.mpr ⟨hc.trans (wall_sub σ),hm⟩,hc⟩
  exact (mul_le_mul_of_nonneg_left hu (by norm_num)).trans (total_charge (Subset.refl _))

theorem magnetisation_eq (T : Finset Site) (β : ℝ) :
    plusMag T β = (partition T β - 2 * minusMass T β) / partition T β := by
  unfold plusMag partition minusMass
  rw [mul_sum,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  rw [← sign_extBit]
  rcases bit_cases (extBit σ 0) with h|h <;> simp [h]
  ring

theorem plusBox_lower (R : ℕ) : 1/2 ≤ plusMag (box R) 164 := by
  rw [magnetisation_eq,le_div_iff₀ (partition_pos _ _)]
  linarith only [minusMass_bound R]

end Contour

theorem spontaneous_witness : 1/2 ≤ spontaneous 164 :=
  ge_of_tendsto (plusBox_tendsto (by norm_num : (0 : ℝ) ≤ 164))
    (Eventually.of_forall Contour.plusBox_lower)

theorem ordered_nonempty : ordered.Nonempty :=
  ⟨164,by norm_num,lt_of_lt_of_le (by norm_num) spontaneous_witness⟩

theorem betaC_upper : betaC ≤ 164 :=
  betaC_le (by norm_num) (lt_of_lt_of_le (by norm_num) spontaneous_witness)

end
end IsingLattice
