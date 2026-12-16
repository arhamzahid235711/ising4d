import Ising4D.formal.PriceSandwich

/-!
# From a local loss to a hit in a random depleted graph

The full outer volume uses the exact disconnection formula. A finite
outer window uses the zero-error side of the sandwich. Both versions
have the same two inner detour terms.
-/

namespace IsingCurrent.Price

noncomputable section
open Finset Detector Trail ConnectedHit Ordered
open scoped Classical

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
variable (G : Bonds E V) (J : E → ℝ)

theorem extend_outer (a b : V) (h k : V → ℝ) (r : V → ℕ)
    (l d s t L : ℕ) (ha : r a ≤ d) (hd : d ≤ s) (hst : s ≤ t) (ht : t ≤ L)
    (hl : l ≤ L) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y) :
    localJ G J a b h k r s - localJ G J a b h k r t ≤
      between G J a b h k {z | r z ≤ l} ({z | r z ≤ L} \ {z | r z ≤ l}) +
        detourError G J a b h k r l d s := by
  have h₁ := sandwich_lower G J a b h k r l d s ha hd hJ hh hk
  have h₂ := sandwich_upper G J a b h k r t L (ha.trans (hd.trans hst)) ht hJ hh hk
  have h₃ := extendcost G J a b h k {z | r z ≤ l} {z | r z ≤ L}
    (fun _ hz => le_trans hz hl) hJ hh hk
  linarith only [h₁,h₂,h₃]

theorem extend_full (a b : V) (h k : V → ℝ) (r : V → ℕ)
    (l d s : ℕ) (ha : r a ≤ d) (hd : d ≤ s)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y) :
    localJ G J a b h k r s - apart G J a b h k ∅ ≤
      between G J a b h k {z | r z ≤ l} {z | l < r z} +
        detourError G J a b h k r l d s := by
  have h₁ := sandwich_lower G J a b h k r l d s ha hd hJ hh hk
  have h₂ := extendcost G J a b h k {z | r z ≤ l} Set.univ (Set.subset_univ _) hJ hh hk
  have hs : Set.univ \ {z | r z ≤ l} = {z | l < r z} := by ext; simp
  rw [hs] at h₂
  rw [apart_empty G J a b h k hJ]
  linarith only [h₁,h₂]

theorem localJ_nonneg (a b : V) (h k : V → ℝ) (r : V → ℕ) (d : ℕ)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y) :
    0 ≤ localJ G J a b h k r d :=
  sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (hh x) (hk y)) (eventMass_nonneg _ _ _ _ _ hJ)

theorem localJ_le (a b : V) (h k : V → ℝ) (r : V → ℕ) (d : ℕ)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y) :
    localJ G J a b h k r d ≤ amount G J h a ∅ * amount G J k b ∅ := by
  simp only [amount,row,remaining_empty]
  rw [← average_mul]
  refine average_le h k hh hk fun x y => ?_
  rw [← pairW_one]
  refine pairW_mono _ _ _ _ _ hJ hJ (onTotal_one_bound _)
    (fun _ _ => le_of_eq abs_one) (fun n m _ _ => ?_)
  exact (le_abs_self _).trans (onTotal_one_bound _ n m)

theorem localJ_antitone (a b : V) (h k : V → ℝ) (r : V → ℕ)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y) :
    Antitone (localJ G J a b h k r) := by
  intro d s hd
  refine average_le h k hh hk fun x y => ?_
  refine pairW_mono _ _ _ _ _ hJ hJ (onTotal_one_bound _) (onTotal_one_bound _) ?_
  intro n m _ _
  unfold onTotal
  split
  next h =>
    rw [if_pos (mt (show Joins G (n+m) (above G r d) a b → Joins G (n+m) (above G r s) a b
      from fun p => local_increase G r a d s hd (n+m) p) h)]
  · split <;> simp

theorem apart_le_localJ (a b : V) (h k : V → ℝ) (r : V → ℕ) (d : ℕ)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y) :
    apart G J a b h k ∅ ≤ localJ G J a b h k r d := by
  rw [apart, Triple.after_empty]
  refine average_le h k hh hk fun x y => ?_
  refine pairW_mono _ _ _ _ _ hJ hJ (onTotal_one_bound _) (onTotal_one_bound _) ?_
  intro n m _ _
  unfold onTotal
  split
  next h =>
    rw [if_pos (show ¬Joins G (n+m) (above G r d) a b from fun p =>
      h (p.relax fun _ he => he.elim))]
  · split <;> simp

theorem oneFailure_nonneg (a : V) (h : V → ℝ) (r : V → ℕ) (l d : ℕ)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) :
    0 ≤ oneFailure G J a h r l d := by
  refine sum_nonneg fun x _ => mul_nonneg (hh x) (observe_nonneg _ _ _ hJ ?_)
  intro n
  split <;> simp

theorem sumFailure_nonneg (a : V) (h : V → ℝ) (r : V → ℕ) (l d : ℕ)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) :
    0 ≤ sumFailure G J a h r l d :=
  sum_nonneg fun x _ => mul_nonneg (hh x) (eventMass_nonneg _ _ _ _ _ hJ)

theorem detourError_le (a b : V) (h k : V → ℝ) (r : V → ℕ) (l d s : ℕ)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y)
    {F H p q : ℝ}
    (hF : amount G J h a ∅ ≤ F) (hH : amount G J k b ∅ ≤ H)
    (hp : sumFailure G J a h r l d ≤ F * p) (hq : oneFailure G J b k r d s ≤ H * q) :
    detourError G J a b h k r l d s ≤ F * H * (p + q) := by
  have hf := Simultaneous.amount_nonneg G J h a ∅ hJ hh
  have hg := Simultaneous.amount_nonneg G J k b ∅ hJ hk
  have hi := sumFailure_nonneg G J a h r l d hJ hh
  have hj := oneFailure_nonneg G J b k r d s hJ hk
  exact (add_le_add (mul_le_mul hF hq hj (hf.trans hF))
    (mul_le_mul hp hH hg (hi.trans hp))).trans_eq (by ring)

end
end IsingCurrent.Price
