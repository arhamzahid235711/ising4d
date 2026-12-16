import Ising4D.formal.NeutralCost
import Ising4D.formal.Cluster

/-!
# A finite two-point bound for hits and exits

The distribution is the actual component mass W from a supplemented pair.
For a small component we pay once for a path through the softened window.
For a large component each distinct visit to the original window contributes
in the one-visit sum. No conditional current probability is used.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset
open scoped Classical

variable {E V : Type*} [Fintype E] [DecidableEq V]

def supplementedHit (G : Bonds E V) (J : E → ℝ) (S : Set V) (a y : V) : ℝ :=
  eventMass G J (pair a y) 0 (fun N => Touch G N (· ∈ S) a)

/-- A single-current hit persists on adding the sourceless copy. -/
theorem singleHit_le_supplemented (G : Bonds E V) (J : E → ℝ) (S : Set V) (a y : V)
    (hJ : ∀ e, 0 ≤ J e) :
    singleHit G J S a y ≤ supplementedHit G J S a y := by
  let F := fun n => if Touch G n (· ∈ S) a then (1 : ℝ) else 0
  have hF (n : Counts E) : |F n| ≤ 1 := by unfold F; split <;> simp
  have he := pairW_first_test G J J (pair a y) 0 F hF
  rw [correlation_zero G J hJ, mul_one] at he
  refine le_trans (le_of_eq he.symm) ?_
  apply pairW_mono G J J _ _ hJ hJ (fun n _ => hF n) (onTotal_one_bound _)
  intro n m _ _
  unfold F onTotal
  split
  next ht =>
    obtain ⟨z, hz, hj⟩ := ht
    rw [if_pos (show Touch G (n+m) (· ∈ S) a from ⟨z, hz, hj.mono le_self_add⟩)]
  · split <;> simp

/-- A visit to a remote set can be charged to any intervening mark set. -/
theorem supplementedHit_cover (G : Bonds E V) (J : E → ℝ) (S T : Set V) (a y : V)
    (hJ : ∀ e, 0 ≤ J e)
    (hc : ∀ N, Touch G N (· ∈ S) a → Touch G N (· ∈ T) a) :
    supplementedHit G J S a y ≤ supplementedHit G J T a y := by
  apply pairW_mono G J J _ _ hJ hJ (onTotal_one_bound _) (onTotal_one_bound _)
  intro n m _ _
  unfold onTotal
  split
  next ht => rw [if_pos (hc _ ht)]
  · split <;> simp

/-- The price of charging each large hit to the many visits in U and
each small hit to one mark of P. -/
def windowPrice (G : Bonds E V) (J : E → ℝ) (U P : Finset V) (s r : ℝ) (a y : V) : ℝ :=
  (∑ z ∈ U, correlation G J (pair a z) * correlation G J (pair z y)) / r +
    ∑ z ∈ P, Real.exp (s*r) * correlation G (soften J (windowCost G U s)) (pair a z) *
      correlation G J (pair z y)

variable [Fintype V]

theorem clusterMass_short_mark (G : Bonds E V) (J : E → ℝ) (U : Finset V) (s r : ℝ)
    (a y z : V) (hJ : ∀ e, 0 ≤ J e) (hs : 0 ≤ s) :
    (∑ K : Set V, if z ∈ K ∧ windowCount U K ≤ r then clusterMass G J a y K else 0) ≤
      Real.exp (s*r) * correlation G (soften J (windowCost G U s)) (pair a z) *
        correlation G J (pair z y) := by
  rw [← clusterMass_test G J a y (fun K => z ∈ K ∧ windowCount U K ≤ r)]
  refine le_trans (le_of_eq ?_) (short_mark G J U s r a y z hJ hs)
  apply pairW_congr_sources
  intro n m _ _
  by_cases hj : Joined G (n+m) a z <;> simp [onTotal, mem_cluster, hj, cluster, localCluster]

omit [Fintype E] [Fintype V] [DecidableEq V] in
/-- The two charges can be checked separately for each deterministic set. -/
theorem window_price_point (U P : Finset V) (K : Set V) (r c : ℝ)
    (hr : 0 < r) (hc : 0 ≤ c) :
    (if ∃ z ∈ P, z ∈ K then c else 0) ≤
      (∑ z ∈ U, if z ∈ K then c else 0) / r +
      ∑ z ∈ P, if z ∈ K ∧ windowCount U K ≤ r then c else 0 := by
  have hU : (∑ z ∈ U, if z ∈ K then c else 0) = windowCount U K * c := by
    rw [windowCount, sum_mul]
    simp only [ite_mul, one_mul, zero_mul]
  rw [hU]
  have hp (z : V) (_ : z ∈ P) :
      0 ≤ if z ∈ K ∧ windowCount U K ≤ r then c else 0 := by split <;> simp [hc]
  have hn := div_nonneg (mul_nonneg (windowCount_nonneg U K) hc) hr.le
  split
  next ht =>
    obtain ⟨z, hz, hk⟩ := ht
    by_cases h : windowCount U K ≤ r
    · have hsingle := single_le_sum hp hz
      rw [if_pos ⟨hk,h⟩] at hsingle
      exact hsingle.trans (le_add_of_nonneg_left hn)
    · apply le_add_of_le_of_nonneg _ (sum_nonneg hp)
      rw [le_div_iff₀ hr, mul_comm c]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge h) hc
  · exact add_nonneg hn (sum_nonneg hp)

/-- Finite analytic reduction for the left side of (hitbox). -/
theorem supplemented_hit_price (G : Bonds E V) (J : E → ℝ)
    (U P : Finset V) (s r : ℝ) (a y : V)
    (hJ : ∀ e, 0 ≤ J e) (hs : 0 ≤ s) (hr : 0 < r) :
    supplementedHit G J P a y ≤ windowPrice G J U P s r a y := by
  have he : supplementedHit G J P a y =
      ∑ K : Set V, if ∃ z ∈ P, z ∈ K then clusterMass G J a y K else 0 :=
    clusterMass_test G J a y (fun K => ∃ z ∈ P, z ∈ K)
  rw [he, windowPrice]
  refine le_trans (sum_le_sum fun K _ =>
    window_price_point U P K r _ hr (clusterMass_nonneg G J a y K hJ)) ?_
  simp only [div_eq_mul_inv]
  rw [sum_add_distrib, ← sum_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hr.le)) ?_
  · rw [sum_comm]
    exact sum_le_sum fun z _ => (clusterMass_visit G J a y z).le
  · rw [sum_comm]
    exact sum_le_sum fun z _ => clusterMass_short_mark G J U s r a y z hJ hs

/-- Use a visit at height R for any exit beyond that height. In the
manuscript the smaller level is floor(m/2) for an exit from radius m. -/
theorem supplemented_exit_price (G : Bonds E V) (J : E → ℝ)
    (U : Finset V) (s r : ℝ) (a y : V) (d : V → ℕ) (R m : ℕ)
    (hJ : ∀ e, 0 ≤ J e) (hs : 0 ≤ s) (hr : 0 < r)
    (hd : Detector.Height G d) (ha : d a ≤ R) (hm : R ≤ m) :
    supplementedHit G J {v | m < d v} a y ≤ windowPrice G J U (heightLevel d R) s r a y := by
  refine le_trans (supplementedHit_cover _ _ _ _ _ _ hJ ?_)
    (supplemented_hit_price G J U (heightLevel d R) s r a y hJ hs hr)
  intro N h
  obtain ⟨v, hv, hj⟩ := h
  obtain ⟨z, hz, hp⟩ := Detector.hit_upper G d hd N _ a v R ha (hm.trans (le_of_lt hv)) hj
  exact ⟨z, by simp [heightLevel,hz], hp.relax fun _ he => Or.inl he⟩


/-- Summing the terminal after a fixed first-leg price. S masks the
deleted endpoints. The full normaliser is always part of h. -/
theorem terminal_leg (G : Bonds E V) (J L : E → ℝ) (S : Set V) (a : V)
    (P : Finset V) (p h : V → ℝ) (hJ : ∀ e, 0 ≤ J e) (hL : J ≤ L)
    (hp : ∀ v, 0 ≤ p v) (hh : ∀ y, 0 ≤ h y) :
    (∑ y, terminalWeight h S a y * ∑ z ∈ P, p z * correlation G J (pair z y)) ≤
      ∑ z ∈ P, p z * terminalRow G L ∅ z h := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro z _
  rw [terminalRow_eq_sum, mul_sum]
  apply sum_le_sum
  intro y _
  have hw : terminalWeight h S a y ≤ terminalWeight h ∅ z y := by
    by_cases hw' : a ∈ S ∨ y ∈ S <;> simp [terminalWeight, hw', hh]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hw (correlation_mono_strengths G L J _ hJ hL)
    (correlation_nonneg G J _ hJ) (terminalWeight_nonneg hh _ _ _)) (hp _)

/-- The weighted counterpart of (hitbox) before the spatial estimates.
The possible mark bank P can also be used for an exit, with T the
exterior of a larger level set. -/
theorem terminal_hit_price (G : Bonds E V) (J L : E → ℝ) (S T : Set V)
    (U P : Finset V) (s r : ℝ) (a : V) (h : V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hL : J ≤ L) (hs : 0 ≤ s) (hr : 0 < r)
    (hh : ∀ y, 0 ≤ h y)
    (hc : ∀ N, Touch G N (· ∈ T) a → Touch G N (· ∈ (P : Set V)) a) :
    (∑ y, terminalWeight h S a y * supplementedHit G J T a y) ≤
      (∑ z ∈ U, correlation G J (pair a z) * terminalRow G L ∅ z h) / r +
      ∑ z ∈ P, Real.exp (s*r) * correlation G (soften J (windowCost G U s)) (pair a z) *
        terminalRow G L ∅ z h := by
  have hb (y : V) : supplementedHit G J T a y ≤ windowPrice G J U P s r a y :=
    (supplementedHit_cover G J T P a y hJ hc).trans
      (supplemented_hit_price G J U P s r a y hJ hs hr)
  refine le_trans (sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (hb y) (terminalWeight_nonneg hh _ _ _)) ?_
  simp only [windowPrice, mul_add, div_eq_mul_inv, ← mul_assoc]
  rw [sum_add_distrib, ← sum_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (terminal_leg G J L S a U _ h hJ hL
    (fun z => correlation_nonneg G J _ hJ) hh) (inv_nonneg.mpr hr.le))
    (terminal_leg G J L S a P _ h hJ hL (fun z =>
      mul_nonneg (Real.exp_pos _).le (correlation_nonneg G _ _ (soften_nonneg _ hJ))) hh)

end
end IsingCurrent
