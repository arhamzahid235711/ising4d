import Ising4D.formal.Marker
import Ising4D.formal.Bypass

/-!
# Localizing and capping one band marker

A missed connection is charged separately for each mark. A spurious
connection is charged only once per band, with the cap as its multiplier.
Interchanging these charges would introduce the entire number of marks.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset IsingLattice
open scoped Classical

variable {E V : Type*} (G : Bonds E V) (d : V → ℕ)

/-- A path inside the closed annulus between l and M reaching the
specified inner level, regardless of the root's location. -/
def LocalVisit (l M : ℕ) (z : V) (N : Counts E) : Prop :=
  ∃ u, d u = l ∧ Joins G N (Detector.belt G d l M) z u

def MissedVisit (l M : ℕ) (a z : V) (N : Counts E) : Prop :=
  Joined G N a z ∧ ¬ LocalVisit G d l M z N

def bandMarker (l M : ℕ) (P : Finset V) (w : V → ℝ) (N : Counts E) : ℝ :=
  ∑ z ∈ P, w z * if LocalVisit G d l M z N then 1 else 0

def cappedMarker (l M : ℕ) (P : Finset V) (w : V → ℝ) (K : ℝ) (N : Counts E) : ℝ :=
  min K (bandMarker G d l M P w N)

theorem localVisit_congr (l M : ℕ) (z : V) (N N' : Counts E)
    (he : ∀ e, ¬ Detector.belt G d l M e → N e = N' e) :
    LocalVisit G d l M z N ↔ LocalVisit G d l M z N' := by
  constructor
  · rintro ⟨u,hu,p⟩
    exact ⟨u,hu,fun S hS => p S fun e hn hi => hS e ((he e hi) ▸ hn) hi⟩
  · rintro ⟨u,hu,p⟩
    exact ⟨u,hu,fun S hS => p S fun e hn hi => hS e ((he e hi).symm ▸ hn) hi⟩

/-- The cap can be read from the annulus alone. -/
theorem cappedMarker_observes (l M : ℕ) (P : Finset V) (w : V → ℝ) (K : ℝ) :
    Observes (fun e => ¬ Detector.belt G d l M e) (cappedMarker G d l M P w K) := by
  intro N N' he
  apply congrArg (min K)
  apply sum_congr rfl
  intro z _
  exact congrArg (w z * ·) (if_congr (localVisit_congr G d l M z N N' he) rfl rfl)

theorem cappedMarker_bounds (l M : ℕ) (P : Finset V) (w : V → ℝ) (K : ℝ)
    (hw : ∀ z ∈ P, 0 ≤ w z) (hK : 0 ≤ K) (N : Counts E) :
    0 ≤ cappedMarker G d l M P w K N ∧ cappedMarker G d l M P w K N ≤ K := by
  refine ⟨le_min hK ?_,min_le_left _ _⟩
  apply sum_nonneg
  intro z hz
  split <;> simp [hw z hz]

/-- In the switched colouring the short arm by itself joins a to z.
A failure of the local test forces an exit of that very arm. -/
theorem missed_exit (hd : Detector.Height G d) (l M : ℕ) (a z : V) (n k : Counts E)
    (ha : d a ≤ l) (hz : l ≤ d z) (hp : Joined G n a z)
    (hm : ¬ LocalVisit G d l M z (n+k)) :
    Touch G n (fun v => M < d v) a := by
  by_contra ht
  have hj : Joins G n (Detector.above G d M) a z := by
    apply (joins_within_localCluster G n _ a z hp).relax
    intro e he
    right
    rcases he with h | h
    · exact Or.inl (fun p => ht ⟨_,h,p⟩)
    · exact Or.inr (fun p => ht ⟨_,h,p⟩)
  obtain ⟨u,hu,hju⟩ := Detector.hit_lower G d hd n _ z a l hz ha hj.symm
  exact hm ⟨u,hu,(hju.mono le_self_add).relax (fun _ h => h.symm)⟩

/-- Spurious local visits require a bypass, even when there is also
a different crossing through a. This witnesses one event for all z. -/
theorem spurious_bypass (l M r : ℕ) (a z : V) (N : Counts E) (hz : r ≤ d z)
    (h : LocalVisit G d l M z N) (hm : ¬ Joined G N a z) :
    Bypass G d l r a N := by
  obtain ⟨u,hu,hp⟩ := h
  have hp' : Joined G N u z := hp.symm.relax (fun _ he => he.elim)
  exact ⟨u,z,hu.le,hz,hp',fun h => hm (h.trans hp')⟩

variable [Fintype E] [Fintype V] [DecidableEq V]

/-- Switch z and y on the missed event. The complement of LocalVisit
is a condition on the unchanged total. No coloured test is retained in
this untested charge. -/
theorem missed_mass (hd : Detector.Height G d) (l M : ℕ) (J : E → ℝ)
    (a z y : V) (hJ : ∀ e, 0 ≤ J e) (ha : d a ≤ l) (hz : l ≤ d z) :
    eventMass G J (pair a y) 0 (MissedVisit G d l M a z) ≤
      singleHit G J {v | M < d v} a z * correlation G J (pair z y) := by
  let P := fun N => ¬ LocalVisit G d l M z N
  have he : eventMass G J (pair a y) 0 (MissedVisit G d l M a z) =
      eventMass G J (pair a z) (pair z y) P := by
    rw [eventMass_pair, pair_chain]
    apply eventMass_congr
    intro n k hn _
    have hp := (source_joined G n a y hn).mono (show n ≤ n+k from le_self_add)
    exact ⟨fun h => ⟨h.2,h.1.symm.trans hp⟩,fun h => ⟨hp.trans h.2.symm,h.1⟩⟩
  let F := fun n => if Touch G n (fun v => M < d v) a then (1 : ℝ) else 0
  have hF (n) : |F n| ≤ 1 := by unfold F; split <;> simp
  rw [he]
  apply le_trans _ (le_of_eq (pairW_first_test G J J (pair a z) (pair z y) F hF))
  apply pairW_mono _ _ _ _ _ hJ hJ (onTotal_one_bound _) (fun n _ => hF n)
  intro n k hn _
  unfold onTotal F
  split
  next hm => rw [if_pos (missed_exit G d hd l M a z n k ha hz (source_joined _ _ _ _ hn) hm)]
  · split <;> simp

omit [Fintype E] [Fintype V] [DecidableEq V] in
/-- The tail charge for a cap K can use any higher integer moment,
without choosing the order in advance. -/
theorem cap_tail_arithmetic {v b t e K : ℝ} (p : ℕ)
    (hv : 0 ≤ v) (ht : 0 ≤ t) (he : 0 ≤ e) (hK : 0 < K)
    (hlo : v ≤ b + t) (hhi : min K b ≤ v + e) :
    |v - min K b| ≤ v^(p+1) / K^p + t + e := by
  have h0 : 0 ≤ v^(p+1) / K^p := by positivity
  apply abs_le.mpr
  constructor
  · linarith only [hhi,ht,h0]
  · rcases le_total K b with h | h
    · rw [min_eq_left h]
      by_cases hkv : K ≤ v
      · have htail : v ≤ v^(p+1) / K^p := by
          rw [le_div_iff₀ (by positivity : 0 < K^p),pow_succ']
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK.le hkv p) hv
        linarith only [htail,hK,ht,he]
      · exact (sub_nonpos.mpr (le_of_not_ge hkv)).trans (by positivity)
    · rw [min_eq_right h]
      linarith only [hlo,h0,he]

omit [Fintype E] [Fintype V] [DecidableEq V] in
/-- The weight of the spurious exception is K, independent of the
number of marks or their total weight. -/
theorem marker_discrepancy (l M r : ℕ) (a : V) (P : Finset V) (w : V → ℝ)
    (K : ℝ) (p : ℕ) (hw : ∀ z ∈ P, 0 ≤ w z) (hK : 0 < K)
    (hr : ∀ z ∈ P, r ≤ d z) (N : Counts E) :
    |rawMarker G a P w N - cappedMarker G d l M P w K N| ≤
      rawMarker G a P w N ^ (p+1) / K^p +
      (∑ z ∈ P, w z * if MissedVisit G d l M a z N then 1 else 0) +
      (if Bypass G d l r a N then K else 0) := by
  have hv := (rawMarker_bounds G a P w hw N).1
  apply cap_tail_arithmetic p hv _ _ hK
  · rw [rawMarker,bandMarker,← sum_add_distrib]
    apply sum_le_sum
    intro z hz
    by_cases hl : LocalVisit G d l M z N
    · by_cases hj : Joined G N a z <;> simp [MissedVisit,hl,hj,hw z hz]
    · simp [MissedVisit,hl]
  · by_cases h : Bypass G d l r a N
    · rw [if_pos h]
      exact (min_le_left _ _).trans (le_add_of_nonneg_left hv)
    · rw [if_neg h,add_zero]
      apply (min_le_right _ _).trans
      apply sum_le_sum
      intro z hz
      by_cases hl : LocalVisit G d l M z N
      · have hj : Joined G N a z := by
          by_contra hm
          exact h (spurious_bypass G d l M r a z N (hr z hz) hl hm)
        rw [if_pos hl,if_pos hj]
      · rw [if_neg hl]
        split <;> simp [hw z hz]
  · apply sum_nonneg
    intro z hz
    split <;> simp [hw z hz]
  · split <;> positivity

end
end IsingCurrent
