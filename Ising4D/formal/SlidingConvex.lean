import Ising4D.formal.SlidingTail

/-!
# A signed two-layer test

The observation H n averages the two-point function over a pair
of transverse squares separated by 2rn. Its discrete convexity is
exact, with no boundary errors. The difference H 1 - H 2 can thus
be used to bound a much longer secant.
-/

namespace IsingLattice.Sliding

open Finset Filter
open scoped Classical Topology
noncomputable section

variable {β : ℝ} {r p k m : ℕ}

open Plane Spectral

variable {n L : ℕ} {U : ℝ}

def shifted (β : ℝ) (r n : ℕ) (x : Site) := G β (x+axis (2*n*r))

def H (β : ℝ) (r m n : ℕ) :=
  ∑ x ∈ slice 0 m, ∑ y ∈ slice 0 m, shifted β r n (y-x)

theorem layer_shift (r n : ℕ) {y : Site} (hy : y 0 = 0) :
    (axisPlane 0 (2*↑(n*r))).reflect y = y + axis (2*n*r) := by
  funext i
  by_cases hi : i = 0 <;> simp [axisPlane,Plane.axial,along,axis,hi,hy]
  ring

theorem layer_delta (β : ℝ) (r n : ℕ) (x : Site) :
    delta β (ray 0 r + ray 0 r) (x+axis (2*(n+1)*r)) =
      shifted β r (n+2) x + shifted β r n x - 2*shifted β r (n+1) x := by
  unfold shifted delta
  rw [ray_double,← ray_axis,← ray_axis,← ray_axis,add_assoc x,add_sub_assoc x,
      ray_add,ray_sub]
  rw [show (↑(2*(n+1)*r):ℤ)+2*r = ↑(2*(n+2)*r) by push_cast; ring,
      show (↑(2*(n+1)*r):ℤ)-2*r = ↑(2*n*r) by push_cast; ring]

theorem convex (hβ : 0 ≤ β) (r m n : ℕ) :
    0 ≤ H β r m (n+2) + H β r m n - 2*H β r m (n+1) := by
  let t : ℤ := ↑((n+1)*r)
  have hs : ∀ x ∈ slice 0 m, PairSide (axisPlane 0 (2*t)) (ray 0 r) x := by
    intro x hx
    apply axis_side 0 t r x (by positivity)
    rw [(mem_filter.mp hx).2,zero_add]
    unfold t
    exact_mod_cast (show r ≤ (n+1)*r from Nat.le_mul_of_pos_left _ (by omega))
  have hp := pairs_positive (axis_positive 0 t hβ) (axis_reverses 0 t r)
    (slice 0 m) id (fun _ => 1) hs
  unfold H
  refine hp.trans (le_of_eq ?_)
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y hy => ?_
  simp only [one_mul,id_eq,t,layer_shift _ _ (mem_filter.mp hy).2]
  rw [show y + axis (2*(n+1)*r)-x = y-x+axis (2*(n+1)*r) by abel]
  exact layer_delta β r n (y-x)

theorem H_drop (β : ℝ) (r m : ℕ) :
    H β r m 1 - H β r m 2 = ∑ x ∈ slice 0 m, ∑ y ∈ slice 0 m, drop β r (y-x) := by
  unfold H shifted drop
  norm_num [sum_sub_distrib]

theorem H_nonneg (hβ : 0 ≤ β) (r m : ℕ) : 0 ≤ H β r m 1 - H β r m 2 := by
  rw [H_drop]
  exact sum_nonneg fun _ hx => sum_nonneg fun _ hy =>
    drop_nonneg hβ (mem_filter.mp (slice_diff hx hy)).2 r

theorem difference (hβ : 0 ≤ β) (r m : ℕ) (hn : 1 ≤ n) :
    H β r m n - H β r m (n+1) ≤ H β r m 1 - H β r m 2 := by
  induction n,hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => linarith only [ih,convex hβ r m n]

theorem secant (hβ : 0 ≤ β) (r m : ℕ) (hk : 0 < k) (hn : k ≤ n) :
    H β r m k - H β r m n ≤ (n:ℝ)*(H β r m 1 - H β r m 2) := by
  induction n,hn using Nat.le_induction with
  | base => rw [sub_self]; exact mul_nonneg (Nat.cast_nonneg _) (H_nonneg hβ r m)
  | succ n hn ih =>
    rw [Nat.cast_succ]
    linarith only [ih,difference hβ r m (show 1 ≤ n by omega)]

theorem H_near (hβ : 0 ≤ β) (hr : 0 < r) (hL : 0 < L) (h : Upper β r U) (m : ℕ) :
    H β r m 1 - H β r m 2 ≤ (slice 0 m).card*((r:ℝ)*rowBudget β U r L) := by
  rw [H_drop,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ hx => slice_row hβ hr hL h hx

end
end IsingLattice.Sliding
