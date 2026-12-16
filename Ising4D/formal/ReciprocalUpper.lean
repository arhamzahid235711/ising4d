import Ising4D.formal.DoubleMark
import Ising4D.formal.CouplingG
import Ising4D.formal.PalmFull

/-!
# Coupling upper bound by independent Palm intersections

A response is at most the ordinary supplemented hit probability.
Divide that hit uniformly among all common sites before moving the
distinguished site to zero. The resulting product Palm law controls
the full lattice g without any annular comparison hypothesis.
-/

namespace IsingLattice

open Finset IsingCurrent.ConnectedHit Depleted
open scoped Classical
noncomputable section

variable {β : ℝ}

namespace DoubleMark

def share (P Q : Finset Site) (_ : Site) : ℝ := 1 / ((P ∩ Q).card : ℝ)

theorem share_bounds : Bounded share := by
  intro P Q z
  unfold share
  refine ⟨by positivity,?_⟩
  by_cases h : (P ∩ Q).card = 0
  · simp [h]
  have hl : (1:ℝ) ≤ (↑(P ∩ Q).card : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero h)
  rw [div_le_iff₀ (zero_lt_one.trans_le hl),one_mul]
  exact hl

theorem share_covariant : Covariant share := by
  intro P Q z
  simp only [share,shiftCluster_apply,← map_inter,card_map]

theorem marks_share (P Q : Finset Site) :
    marks share P Q = flag (↑P : Set Site) ↑Q := by
  rw [marks,flag,disjoint_comm,disjoint_coe,disjoint_iff_inter_eq_empty]
  by_cases h : P ∩ Q = ∅
  · simp [h]
  have hp : (↑(P ∩ Q).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h))
  simp only [share,sum_const,nsmul_eq_mul,if_neg h,mul_one_div_cancel hp]

theorem total_share (β : ℝ) (b : Site) :
    total β share b = Loss.mean (ordinaryLaw β 0) (Loss.hitMass (ordinaryLaw β b)) := by
  simp only [total,row,marks_share,Loss.mean,Loss.hitMass]

theorem total_hit (hβ : 0 ≤ β) (hs : Summable (G β)) :
    HasSum (fun b => Loss.mean (ordinaryLaw β 0) (Loss.hitMass (ordinaryLaw β b)))
      (chi β ^ 2 * PalmEstimate.reciprocal β) := by
  have h := transport hβ hs share_bounds share_covariant
  simp only [funext (total_share β)] at h
  exact h

theorem interaction_le (hβ : 0 ≤ β) (hs : Summable (G β)) (b : Site) :
    freeInteraction β 0 b ∅ ≤ total β share b := by
  rw [freeInteraction_response hβ hs]
  have hi : Summable (fun P : Finset Site => ordinaryLaw β 0 P * Loss.deficit β b ↑P) :=
    (Loss.ordinaryWeights hβ hs 0).integrable (fun P => Loss.deficit_abs hβ hs b ↑P)
  refine hi.tsum_le_tsum (fun P => mul_le_mul_of_nonneg_left ?_
    (ordinaryLaw_nonneg hβ hs 0 P)) (total_summable hβ hs share_bounds b)
  simp only [row,marks_share]
  exact deficit_le_hit hβ hs b P

end DoubleMark

theorem g_le_reciprocal (hβ : 0 ≤ β) (hs : Summable (G β)) :
    g β ≤ PalmEstimate.reciprocal β := by
  have h := DoubleMark.transport hβ hs DoubleMark.share_bounds DoubleMark.share_covariant
  rw [g,div_le_iff₀ (sq_pos_of_pos (chi_pos hβ hs)),mul_comm]
  exact ((freeInteraction_summable hβ hs 0).tsum_le_tsum
    (DoubleMark.interaction_le hβ hs) h.summable).trans_eq h.tsum_eq

namespace PalmEstimate

theorem reciprocal_le_smaller_count (hβ : 0 ≤ β) (hs : Summable (G β))
    (X : PalmPair → ℝ) (hx : ∀ P, commonLaw β 0 P ≠ 0 → 1 ≤ X P ∧ X P ≤ fullCount P) :
    reciprocal β ≤ mean β (fun P => 1 / X P) := by
  have hf : Integrable β (fun P => 1 / fullCount P) :=
    integrable_unit hβ hs _ fun P => DoubleMark.share_bounds P.1 P.2 0
  have hi : Integrable β (fun P => 1 / X P) := by
    refine Summable.of_nonneg_of_le ?_ ?_ (commonLaw_mass hβ hs 0).summable
    · intro P
      by_cases hp : commonLaw β 0 P = 0
      · simp [hp]
      exact mul_nonneg (commonLaw_nonneg hβ _ _) (div_nonneg zero_le_one
        (zero_le_one.trans (hx P hp).1))
    · intro P
      by_cases hp : commonLaw β 0 P = 0
      · simp [hp]
      have h := (hx P hp).1
      exact mul_le_of_le_one_right (commonLaw_nonneg hβ _ _)
        ((div_le_iff₀ (zero_lt_one.trans_le h)).mpr (by simpa using h))
  refine Summable.tsum_le_tsum (fun P => ?_) hf hi
  by_cases hp : commonLaw β 0 P = 0
  · simp [hp]
  exact mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le (zero_lt_one.trans_le (hx P hp).1) (hx P hp).2)
    (commonLaw_nonneg hβ _ _)

theorem reciprocal_le_box (hβ : 0 ≤ β) (hs : Summable (G β)) (U : ℕ) :
    reciprocal β ≤ mean β (fun P => 1 / commonCount (box U) P) :=
  reciprocal_le_smaller_count hβ hs _ fun P hp =>
    ⟨commonCount_ge_one hβ U P hp,commonCount_full P U⟩

end PalmEstimate

theorem g_le_box_inverse (hβ : 0 ≤ β) (hs : Summable (G β)) (U : ℕ) :
    g β ≤ PalmEstimate.mean β (fun P => 1 / commonCount (box U) P) :=
  (g_le_reciprocal hβ hs).trans (PalmEstimate.reciprocal_le_box hβ hs U)

end
end IsingLattice
