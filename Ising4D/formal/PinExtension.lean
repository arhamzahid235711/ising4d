import Ising4D.formal.MarkedComparison
import Ising4D.formal.PriceRoots
import Ising4D.formal.PinCharge
import Ising4D.formal.GhostExit

/-!
# Extension of the local disconnection with one fixed pin

The row at x is normalized by G(x) throughout. At a displaced mark v
the normalized mass can be large. Multiplying the entire estimate
by the shifted pair weight keeps that ratio on both terms. Rejected
marks use the raw two-leg estimate before any division by a small
disconnection.
-/

namespace IsingLattice.Charges
noncomputable section

open Finset IsingCurrent CurrentSwitch Price Detector ConnectedHit Narrow
open scoped Classical

variable {S : Finset Site} {γ J : ℝ} {l : ℕ}
  {j : bonds S → ℝ} {a b v z x : S} {h f : S → ℝ}

theorem apart_swap (S : Finset Site) (j : bonds S → ℝ) (a b : S) (h f : S → ℝ) (F : Set S) :
    apart (spinGraph S) j a b h f F = apart (spinGraph S) j b a f h F := by
  rw [apart_mask,apart_mask,average,average,sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun w _ => by
    rw [disconnection_swap,mul_comm (terminalWeight h F a w)]

def shiftedPair (γ : ℝ) (x v : Site) := G γ v ^ 2 * ratioCost γ x v

def shiftedTail (γ : ℝ) (x : Site) (l : ℕ) :=
  ∑' v : Site, if v ∈ box l then 0 else shiftedPair γ x v

def rawShift (γ : ℝ) (x a b v : Site) :=
  G γ (v-a) * G γ (v-b) * (G γ (v-x) / G γ x)

theorem shiftedPair_nonneg (hγ : 0 ≤ γ) (x v : Site) : 0 ≤ shiftedPair γ x v :=
  mul_nonneg (sq_nonneg _) (le_trans (by norm_num) (ratioCost_ge hγ _ _))

theorem shiftedPair_summable (hγ : 0 ≤ γ) (hs : Summable (G γ)) (x : Site) :
    Summable (shiftedPair γ x) := by
  refine Summable.of_nonneg_of_le (shiftedPair_nonneg hγ x) ?_
    ((G_sq_summable hγ hs).mul_right (2 + 1/G γ x))
  intro v
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (div_le_div_of_nonneg_right (G_le_one hγ _) (G_nonneg hγ _)) _) (sq_nonneg _)

theorem shiftedTail_finite (hγ : 0 ≤ γ) (hs : Summable (G γ)) (x : Site) (l : ℕ)
    (V : Finset Site) (hV : ∀ v ∈ V, l < maxRadius v) :
    ∑ v ∈ V, shiftedPair γ x v ≤ shiftedTail γ x l := by
  have hh : Summable (fun v => if v ∈ box l then 0 else shiftedPair γ x v) :=
    Summable.of_nonneg_of_le (fun v => by split <;> simp [shiftedPair_nonneg hγ]) (fun v => by
      split <;> simp [shiftedPair_nonneg hγ]) (shiftedPair_summable hγ hs x)
  refine le_trans ?_ (hh.sum_le_tsum V (fun v _ => by split <;> simp [shiftedPair_nonneg hγ]))
  exact sum_le_sum fun v hv => le_of_eq (if_neg (fun h => not_le_of_gt (hV v hv)
    (maxRadius_le.mpr h))).symm

theorem shiftedTail_nonneg (hγ : 0 ≤ γ) (x : Site) (l : ℕ) :
    0 ≤ shiftedTail γ x l := by
  apply tsum_nonneg
  intro v
  split <;> simp [shiftedPair_nonneg hγ]

theorem rawShift_nonneg (hγ : 0 ≤ γ) (x a b v : Site) : 0 ≤ rawShift γ x a b v :=
  mul_nonneg (mul_nonneg (G_nonneg hγ _) (G_nonneg hγ _))
    (div_nonneg (G_nonneg hγ _) (G_nonneg hγ _))

theorem shifted_pair_le (q : RootBound γ J) {a b : Site} (ha : l1 a ≤ 1) (hb : l1 b ≤ 1)
    (x v : Site) :
    G γ (v-a) * ratioCost γ x v * (G γ (v-b) * 1) ≤ shiftedPair γ x v * J^2 := by
  have hp := q.temp.le
  have hh : 0 ≤ ratioCost γ x v := le_trans (by norm_num) (ratioCost_ge hp _ _)
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (q.upper ha v) hh)
    (mul_le_mul_of_nonneg_right (q.upper hb v) zero_le_one)
    (mul_nonneg (G_nonneg hp _) zero_le_one)
    (mul_nonneg (mul_nonneg q.pos.le (G_nonneg hp _)) hh)).trans_eq ?_
  rw [shiftedPair]
  ring

theorem rawShift_le (q : RootBound γ J) {a b : Site} (ha : l1 a ≤ 1) (hb : l1 b ≤ 1)
    (x v : Site) : rawShift γ x a b v ≤ shiftedPair γ x v * J^2 := by
  refine le_trans ?_ (shifted_pair_le q ha hb x v)
  rw [rawShift,ratioCost]
  linarith only [mul_nonneg (G_nonneg q.temp.le (v-a)) (G_nonneg q.temp.le (v-b))]

theorem raw_between_pin (hγ : 0 ≤ γ) (hs : Summable (G γ))
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ γ)
    (hz : z.val = 0) (h₀ : ∀ u, 0 ≤ h u) (hh : h ≤ atPin γ z x)
    (hf : PalmRule S γ f) (a b v : S) (L T : Set S) :
    pairAt (spinGraph S) j a b h f L T v ≤ rawShift γ x.val a.val b.val v.val := by
  have ht := pin_amount_le hγ hj hub z x v h hh
  rw [hz,sub_zero,← neg_sub v.val x.val,G_neg hγ] at ht
  refine (pairAt_raw _ _ _ _ _ _ _ _ _ hj h₀ hf.nonneg).trans ?_
  refine (mul_le_mul (mul_le_mul (spin_corr_le S j γ hj hγ hub a v) ht
    (Simultaneous.amount_nonneg _ _ _ _ _ hj h₀) (G_nonneg hγ _))
    (weighted_legs hγ hs j hj hub b v f hf.le)
    (legs_nonneg _ _ _ _ _ hj hf.nonneg)
    (mul_nonneg (G_nonneg hγ _) (div_nonneg (G_nonneg hγ _) (G_nonneg hγ _)))).trans_eq ?_
  rw [rawShift]
  ring

/-- The random obstruction concerns only P near the displaced mark. -/
def pinObstacle (P : Set S) (v : Site) (N : ℕ) : Prop :=
  ∃ p ∈ P, maxRadius (p.val-v) ≤ N

def shiftedObstacles (γ : ℝ) (x : Site) (l N : ℕ) (P : Set S) :=
  ∑ v ∈ S, if v ∈ box l then 0 else shiftedPair γ x v * if pinObstacle P v N then 1 else 0

theorem shiftedObstacles_nonneg (hγ : 0 ≤ γ) (x : Site) (l N : ℕ) (P : Set S) :
    0 ≤ shiftedObstacles γ x l N P := by
  refine sum_nonneg fun v _ => ?_
  split
  · exact le_rfl
  exact mul_nonneg (shiftedPair_nonneg hγ _ _) (by split <;> norm_num)

end
end IsingLattice.Charges
