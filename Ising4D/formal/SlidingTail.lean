import Ising4D.formal.SlidingShell

/-!
# Tail over a transverse plane

We only sum a finite number of shells. The comparison is uniform in
the transverse cutoff, which may be the size of a much larger box.
-/

namespace IsingLattice.Sliding

open Finset Filter
open scoped Classical Topology
noncomputable section

variable {β : ℝ} {r p k m : ℕ}

open PalmEstimate Spectral

variable {U : ℝ} {L n : ℕ} {x y : Site}

theorem slice_dyadic (hβ : 0 ≤ β) (hr : 0 < r) (hp : 0 < p) (h : Upper β r U) (n : ℕ) :
    sliceSum β r (16*(2^n*p)*r) ≤ sliceSum β r (16*p*r) + 4*65^3*U*(r:ℝ)/p := by
  induction n generalizing p with
  | zero =>
    have hn := h.nonneg hβ
    simpa only [pow_zero,one_mul] using
      (le_add_of_nonneg_right (a := sliceSum β r (16*p*r))
        (by positivity : 0 ≤ 4*65^3*U*(r:ℝ)/p))
  | succ n ih =>
    have he : 16*(2*p)*r = 32*p*r := by ring
    have ht := ih (show 0 < 2*p by omega)
    rw [he] at ht
    push_cast at ht
    rw [pow_succ,mul_assoc (2^n)]
    have hx : 4*65^3*U*(r:ℝ)/(2*p) = 2*65^3*U*(r:ℝ)/p := by ring
    have hy : 4*65^3*U*(r:ℝ)/p = 2*(2*65^3*U*(r:ℝ)/p) := by ring
    rw [hx] at ht
    rw [hy]
    linarith only [ht,slice_far hβ hr hp h]

def rowBudget (β U : ℝ) (r L : ℕ) :=
  81*33^3*(L:ℝ)^3*normalizedSpin β r + 4*65^3*U/L

theorem rowBudget_nonneg (hβ : 0 ≤ β) (h : Upper β r U) (L : ℕ) :
    0 ≤ rowBudget β U r L := by
  have hn := h.nonneg hβ
  have hs := spin_nonneg hβ r
  unfold rowBudget
  positivity

theorem slice_all (hβ : 0 ≤ β) (hr : 0 < r) (hL : 0 < L) (h : Upper β r U) (n : ℕ) :
    sliceSum β r n ≤ (r:ℝ)*rowBudget β U r L := by
  let k := n
  have hk : n < 2^k := Nat.lt_two_pow_self
  have hm : 2^k ≤ 16*(2^k*L)*r := by
    rw [show 16*(2^k*L)*r = 2^k*(16*L*r) by ring]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  refine ((sliceSum_mono hβ r (hk.le.trans hm)).trans (slice_dyadic hβ hr hL h k)).trans ?_
  refine (add_le_add_right (slice_near hβ hr hL) _).trans (le_of_eq ?_)
  unfold rowBudget
  ring

theorem slice_diff (hx : x ∈ slice 0 m) (hy : y ∈ slice 0 m) :
    y-x ∈ slice 0 (2*m) := by
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨mem_box.mpr fun i => ?_,by simp [hx',hy']⟩
  have h₁ := mem_box.mp hx i
  have h₂ := mem_box.mp hy i
  simp only [Pi.sub_apply]
  omega

theorem slice_row (hβ : 0 ≤ β) (hr : 0 < r) (hL : 0 < L) (h : Upper β r U)
    (hx : x ∈ slice 0 m) :
    ∑ y ∈ slice 0 m, drop β r (y-x) ≤ (r:ℝ)*rowBudget β U r L := by
  have hs : (slice 0 m).image (fun y => y-x) ⊆ slice 0 (2*m) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact slice_diff hx hy
  rw [← sum_image (f := drop β r) (g := fun y => y-x) (fun _ _ _ _ he => sub_left_inj.mp he)]
  refine le_trans ?_ (slice_all hβ hr hL h (2*m))
  exact sum_le_sum_of_subset_of_nonneg hs (fun _ hz _ => drop_nonneg hβ (mem_filter.mp hz).2 r)

end
end IsingLattice.Sliding
