import Ising4D.formal.ExteriorSums

/-!
# Exceptional marks near a random exterior mask

The mask may be any subset of the observed component outside the
specified radius. No regularity of the mask or independence of its
sites is used. A fixed nonnegative function of the *full* component
pays the exceptional marks in every finite observation volume.
-/

namespace IsingLattice.Gest
noncomputable section
open Finset Charges
open scoped Classical

variable {β I : ℝ} {H N L : ℕ} {P : Finset Site}

/-- Potential erasures near v, including the boundary. -/
def neighbours (H N : ℕ) (v : Site) :=
  ((box N).map (shift v)).filter (fun z => H < maxRadius z)

def blocked (H N : ℕ) (v : Site) (P : Finset Site) : ℝ :=
  if Disjoint (neighbours H N v) P then 0 else 1

theorem blocked_bounds (H N : ℕ) (v : Site) (P : Finset Site) :
    0 ≤ blocked H N v P ∧ blocked H N v P ≤ 1 := by
  unfold blocked
  split <;> simp

theorem blocked_abs (H N : ℕ) (v : Site) (P : Finset Site) : |blocked H N v P| ≤ 1 := by
  obtain ⟨hn,hu⟩ := blocked_bounds H N v P
  rwa [abs_of_nonneg hn]

theorem blocked_clear {v : Site} (h : blocked H N v P ≠ 1)
    (z : Site) (hz : z ∈ P) (hu : H < maxRadius z) : N < maxRadius (z-v) := by
  by_contra! he
  have hx : z ∈ neighbours H N v :=
    mem_filter.mpr ⟨mem_map.mpr ⟨z-v,maxRadius_le.mp he,by simp⟩,hu⟩
  exact h (if_neg (fun hd => disjoint_left.mp hd hx hz))

def nearMask (I : ℝ) (H N : ℕ) : ℝ :=
  (2*(N:ℝ)+1)^4 * (2*(I/(H:ℝ)^2))

theorem blocked_avg (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hH : 0 < H) (N : ℕ) (v : Site) :
    (Cylinder.palmWeights hβ hs 0).avg (blocked H N v) ≤ nearMask I H N := by
  let W := Cylinder.palmWeights hβ hs 0
  let K := neighbours H N v
  have hn := zero_le_one.trans (hir.one_le hβ)
  have hc : (K.card:ℝ) ≤ (2*(N:ℝ)+1)^4 := by
    have hw := card_le_card (filter_subset (fun z => H < maxRadius z) ((box N).map (shift v)))
    rw [card_map,box_card] at hw
    exact_mod_cast hw
  have hu (P : Finset Site) : |∑ z ∈ K, member z P| ≤ (K.card:ℝ) := by
    apply (abs_sum_le_sum_abs _ K).trans
    simpa using (sum_le_sum (s := K) (fun z _ => member_abs z P))
  have hvisit (z) (hz : z ∈ K) : W.avg (member z) ≤ 2*(I/(H:ℝ)^2) := by
    have hv : W.avg (member z) = visit β z := by
      simp only [PalmWeights.avg,visit,palmJoint,member,and_self]
      rfl
    rw [hv]
    apply (visit_bounds hβ hs z).2.trans
    apply mul_le_mul_of_nonneg_left _ zero_le_two
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact hir.outside hβ (fun hx => (not_le.mpr (mem_filter.mp hz).2) (maxRadius_le.mpr hx))
  have hb (P : Finset Site) : blocked H N v P ≤ ∑ z ∈ K, member z P := by
    by_cases h : Disjoint K P
    · rw [blocked,if_pos h]
      exact sum_nonneg fun _ _ => (member_bounds _ _).1
    obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp h
    rw [blocked,if_neg h]
    apply le_trans _ (single_le_sum (f := fun z => member z P)
      (fun _ _ => (member_bounds _ _).1) hz)
    simp [member,hz']
  apply (W.avg_le (blocked_abs H N v) hu hb).trans
  rw [sum_avg W K member member_abs]
  exact (sum_le_sum hvisit).trans ((by simp : (∑ _z ∈ K, 2*(I/(H:ℝ)^2)) =
    (K.card:ℝ)*(2*(I/(H:ℝ)^2))).le.trans
    (mul_le_mul_of_nonneg_right hc (by positivity)))

def maskCost (β : ℝ) (a b : Site) (H N L : ℕ) (P : Finset Site) : ℝ :=
  ∑ v ∈ box L, poleWeight β a b v * blocked H N v P

theorem maskCost_nonneg (hβ : 0 ≤ β) (a b : Site) (H N L : ℕ) (P : Finset Site) :
    0 ≤ maskCost β a b H N L P :=
  sum_nonneg fun v _ => mul_nonneg (pole_nonneg hβ _ _ v) (blocked_bounds _ _ _ _).1

theorem maskCost_abs (hβ : 0 ≤ β) (hs : Summable (G β))
    (a b : Site) (H N L : ℕ) (P : Finset Site) :
    |maskCost β a b H N L P| ≤ infiniteBubble β := by
  rw [abs_of_nonneg (maskCost_nonneg hβ a b H N L P)]
  exact (sum_le_sum fun v _ => mul_le_of_le_one_right (pole_nonneg hβ a b v)
    (blocked_bounds _ _ _ _).2).trans (pole_full hβ hs a b _)

@[simp] theorem maskCost_empty (β : ℝ) (a b : Site) (H N L : ℕ) :
    maskCost β a b H N L ∅ = 0 := by simp [maskCost,blocked]

theorem maskCost_avg (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hH : 0 < H) (a b : Site) (N L : ℕ) :
    (Cylinder.palmWeights hβ hs 0).avg (maskCost β a b H N L) ≤
      infiniteBubble β * nearMask I H N := by
  let W := Cylinder.palmWeights hβ hs 0
  have hI := zero_le_one.trans (hir.one_le hβ)
  have hi (v P) : |poleWeight β a b v * blocked H N v P| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (pole_nonneg hβ _ _ _)]
    exact (mul_le_of_le_one_right (pole_nonneg hβ _ _ _) (blocked_abs _ _ _ _)).trans
      ((mul_le_of_le_one_right (G_nonneg hβ _) (G_le_one hβ _)).trans (G_le_one hβ _))
  unfold maskCost
  rw [sum_avg W (box L) _ hi]
  apply le_trans _ (mul_le_mul_of_nonneg_right (pole_full hβ hs a b (box L))
    (show 0 ≤ nearMask I H N by unfold nearMask; positivity))
  rw [sum_mul]
  refine sum_le_sum fun v _ => ?_
  rw [W.avg_mul]
  exact mul_le_mul_of_nonneg_left (blocked_avg hβ hs hir hH N v) (pole_nonneg hβ _ _ _)

end
end IsingLattice.Gest
