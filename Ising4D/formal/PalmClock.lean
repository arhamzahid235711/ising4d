import Ising4D.formal.PalmGrowth

/-!
# Choosing integer radii by first passage

The cutoff in the definition is a safety cap, including for
thresholds that are never reached. When the target is attained the
ordinary least crossing is used. The last observation is the
specified endpoint, even if its mass was attained earlier.
-/

namespace IsingLattice.PalmEstimate

open Finset Filter Real
open scoped Classical Topology
noncomputable section

variable {β A C K a d ε : ℝ} {L r U n : ℕ}

variable {x y : ℝ} {i : ℕ}

private theorem cap_exists (β : ℝ) (U : ℕ) (x : ℝ) :
    ∃ r, U ≤ r ∨ x ≤ mass β r := ⟨U, Or.inl le_rfl⟩

def cut (β : ℝ) (U : ℕ) (x : ℝ) : ℕ := Nat.find (cap_exists β U x)

theorem cut_mono (β : ℝ) (U : ℕ) : Monotone (cut β U) :=
  fun _ _ h => Nat.find_mono fun _ hg => hg.imp id h.trans

theorem cut_le (β : ℝ) (U : ℕ) (x : ℝ) : cut β U x ≤ U :=
  Nat.find_min' _ (Or.inl le_rfl)

theorem cut_before (hr : r < cut β U x) : mass β r < x :=
  lt_of_not_ge fun h => Nat.find_min (cap_exists β U x) hr (Or.inr h)

theorem cut_ge (hx : x ≤ mass β U) : x ≤ mass β (cut β U x) := by
  rcases Nat.find_spec (cap_exists β U x) with h|h
  · exact hx.trans (mass_mono β h)
  · exact h

theorem crossing (hβ : 0 ≤ β) (hG : Summable (G β)) (h : Growth β K)
    (hx : K < x) (hu : x ≤ mass β U) :
    2 ≤ cut β U x ∧ x ≤ mass β (cut β U x) ∧ mass β (cut β U x) ≤ x + K := by
  let r := cut β U x
  have hl := cut_ge hu
  have hr : 2 ≤ r := by
    by_contra! hr
    exact (not_le.mpr hx)
      (hl.trans ((mass_mono β (show r ≤ 1 by omega)).trans ((mass_one hβ hG).trans h.1)))
  have hb := cut_before (show r-1 < cut β U x from show r-1 < r by omega)
  have hm := mass_mono β (show r ≤ 2*(r-1) by omega)
  have hh := h.2.1 (show 0 < r-1 by omega)
  refine ⟨hr, hl, ?_⟩
  change mass β r ≤ x + K
  linarith only [hb,hm,hh]

theorem Growth.separated (h : Growth β K) (hL : 0 < L)
    (hk : K < mass β r - mass β L) : 2*L < r := by
  by_contra! hr
  exact (not_le.mpr hk) ((sub_le_sub_right (mass_mono β hr) _).trans (h.2.1 hL))

/-- There are n+2 positive thresholds. Index zero is the first positive one. -/
def radii (β d : ℝ) (U n i : ℕ) : ℕ :=
  if i ≤ n then cut β U (((i:ℝ)+1)*d) else U

theorem radii_mono (β : ℝ) (U n : ℕ) (hd : 0 ≤ d) : Monotone (radii β d U n) := by
  intro i j hij
  unfold radii
  split_ifs with hi hj hj
  · exact cut_mono β U (mul_le_mul_of_nonneg_right (add_le_add_right (Nat.cast_le.mpr hij) _) hd)
  · exact cut_le _ _ _
  · omega
  · exact le_rfl

theorem radii_le (β d : ℝ) (U n i : ℕ) : radii β d U n i ≤ U := by
  unfold radii
  split_ifs
  · exact cut_le _ _ _
  · exact le_rfl

theorem radii_end (β d : ℝ) (U n : ℕ) : radii β d U n (n+1) = U := by simp [radii]

/-- Keep the actual bounded overshoot instead of replacing each increment by d. -/
theorem radii_mass (hβ : 0 ≤ β) (hG : Summable (G β)) (h : Growth β K)
    (hd : 4*K ≤ d) (ht : ((n:ℝ)+2)*d = mass β U) (hi : i ≤ n+1) :
    2 ≤ radii β d U n i ∧
    ((i:ℝ)+1)*d ≤ mass β (radii β d U n i) ∧
    mass β (radii β d U n i) ≤ ((i:ℝ)+1)*d + K := by
  have hp : 0 < K := by linarith only [h.1]
  have hd' : 0 < d := by linarith
  have hx : K < ((i:ℝ)+1)*d := by
    linarith only [hd,hp,mul_nonneg (Nat.cast_nonneg i) hd'.le]
  have hu : ((i:ℝ)+1)*d ≤ mass β U := by
    rw [← ht]
    refine mul_le_mul_of_nonneg_right ?_ hd'.le
    have hj : (i:ℝ) ≤ ↑(n+1) := by exact_mod_cast hi
    push_cast at hj
    linarith
  have hc := crossing hβ hG h hx hu
  unfold radii
  split_ifs with hj
  · exact hc
  · refine ⟨hc.1.trans (cut_le _ _ _),hu,?_⟩
    obtain rfl : i = n+1 := by omega
    push_cast
    linarith only [ht,hp]

theorem radii_step (hβ : 0 ≤ β) (hG : Summable (G β)) (h : Growth β K)
    (hd : 4*K ≤ d) (ht : ((n:ℝ)+2)*d = mass β U) (hi : i ≤ n) :
    let R := radii β d U n
    2 ≤ R i ∧ 2*R i < R (i+1) ∧ d/2 ≤ mass β (R (i+1)) - mass β (R i) ∧
      mass β (R (i+1)) - mass β (R i) ≤ 2*d := by
  obtain ⟨hl,h₁,h₂⟩ := radii_mass hβ hG h hd ht (show i ≤ n+1 by omega)
  obtain ⟨_,h₃,h₄⟩ := radii_mass hβ hG h hd ht (show i+1 ≤ n+1 by omega)
  push_cast at h₃ h₄
  dsimp only
  refine ⟨hl,h.separated (by omega) ?_,?_,?_⟩ <;> linarith only [hd,h₁,h₂,h₃,h₄,h.1]

theorem radii_start (hβ : 0 ≤ β) (hG : Summable (G β)) (h : Growth β K)
    (hd : 4*K ≤ d) (ht : ((n:ℝ)+2)*d = mass β U) :
    mass β (radii β d U n 1) ≤ 3*d := by
  have hl := (radii_mass hβ hG h hd ht (show 1 ≤ n+1 by omega)).2.2
  push_cast at hl
  linarith only [hl,hd,h.1]

end
end IsingLattice.PalmEstimate
