import Ising4D.formal.MarkMajorant
import Ising4D.formal.ThinLoss

/-!
# Summing the costs of retained and discarded marks

The region is fixed before the finite-domain limit. The bounds are
independent of the finite set. The loss term keeps both displaced
pole factors under the same lattice sum.
-/

namespace IsingLattice.Charges
noncomputable section

open Finset
open scoped Classical

variable {β ξ I : ℝ} {R P N n : ℕ} {c d : Site}

structure MarkRegion (ξ : ℝ) (c d : Site) (R P N n : ℕ) : Prop where
  threshold : 0 ≤ ξ
  inner : 0 < R
  gap : 0 < P
  outer : 0 < N
  cover : N ≤ 2^n
  apart : R+P < maxRadius (c-d)
  twice : 2*R < maxRadius (c-d)

def retainedPole (β ξ : ℝ) (c d : Site) (R N : ℕ) (z : Site) :=
  if admissible β ξ c d R N z then poleWeight β c d z else 0

def excludedPole (β ξ : ℝ) (c d : Site) (R N : ℕ) (z : Site) :=
  if ¬admissible β ξ c d R N z then poleWeight β c d z else 0

def retainedLoss (β ξ : ℝ) (c d : Site) (R N r : ℕ) (z : Site) :=
  if admissible β ξ c d R N z then lossWeight β c d r z else 0

theorem retainedPole_nonneg (hβ : 0 ≤ β) (z : Site) :
    0 ≤ retainedPole β ξ c d R N z :=
  ite_nonneg (pole_nonneg hβ _ _ _) le_rfl

theorem retainedLoss_nonneg (hβ : 0 ≤ β) (r : ℕ) (z : Site) :
    0 ≤ retainedLoss β ξ c d R N r z :=
  ite_nonneg (lossWeight_nonneg hβ _ _ _ _) le_rfl

def exteriorSq (β : ℝ) (R : ℕ) := infiniteBubble β - bubble (G β) R

def markLossCost (β I : ℝ) (R r : ℕ) :=
  4 * exteriorSq β r * (exteriorSq β (min R r) + nearBudget I (min R r) R)

theorem mark_filter (S : Finset Site) (p : Site → Prop) [DecidablePred p]
    (f : Site → ℝ) :
    (∑ z : S, if p z.val then f z.val else 0) = ∑ z ∈ S.filter p, f z := by
  rw [sum_filter]
  exact sum_attach S (fun z => if p z then f z else 0)

theorem sum_retained (hβ : 0 ≤ β) (hs : Summable (G β)) (S : Finset Site) :
    (∑ z : S, retainedPole β ξ c d R N z.val) ≤ exteriorSq β R := by
  unfold retainedPole
  rw [mark_filter]
  exact sum_pole hβ hs _ fun _ hz => (mem_filter.mp hz).2.far

theorem MarkRegion.sum_excluded (h : MarkRegion ξ c d R P N n) (hβ : 0 ≤ β)
    (hs : Summable (G β)) (hir : InfraredMajorant β I) (S : Finset Site) :
    (∑ z : S, excludedPole β ξ c d R N z.val) ≤ badCost β I ξ R P N n := by
  unfold excludedPole
  rw [mark_filter S (fun z => ¬admissible β ξ c d R N z) (poleWeight β c d)]
  exact sum_bad hβ hs hir h.gap h.apart h.outer h.cover h.threshold _ fun _ hz =>
    (mem_filter.mp hz).2

theorem MarkRegion.sum_retained_loss (h : MarkRegion ξ c d R P N n) (hβ : 0 ≤ β)
    (hs : Summable (G β)) (hir : InfraredMajorant β I) (r : ℕ) (S : Finset Site) :
    (∑ z : S, retainedLoss β ξ c d R N r z.val) ≤ markLossCost β I R r := by
  unfold retainedLoss
  rw [mark_filter]
  exact sum_loss_thin hβ hs hir h.inner (min_le_left R r) h.twice r _ fun _ hz => (mem_filter.mp hz).2.far

end
end IsingLattice.Charges
