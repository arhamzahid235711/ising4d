import Ising4D.formal.PriceDeletion
import Ising4D.formal.TrailCover
import Ising4D.formal.ClosedFactor
import Ising4D.formal.Remote

/-!
# A weighted sandwich for local disconnection

The upper bound has zero error. The lower bound uses two precisely
identified detour masses. The second row in the intermediate expression
is evaluated after removing the random part of the first component.
-/

namespace IsingCurrent.Price

noncomputable section

open Finset ConnectedHit Simultaneous Ordered Detector Trail
open scoped Classical

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
variable (G : Bonds E V) (J : E → ℝ)

/-- The paper's J at radius d. Existing holes are encoded in J and the
two terminal masks, each of which also tests its root. -/
def localJ (a b : V) (h k : V → ℝ) (r : V → ℕ) (d : ℕ) : ℝ :=
  average h k (fun x y => eventMass G J (pair a x) (pair b y)
    (fun N => ¬Joins G N (above G r d) a b))

/-- The factor remaining before a joint local mark is integrated out. -/
def localAmount (a b : V) (h k : V → ℝ) (r : V → ℕ) (d : ℕ) : ℝ :=
  average h k (fun x y => pairW G J J (pair a x) 0
    (fun n m => remaining G J (localCluster G (n+m) (above G r d) a) b y))

def oneFailure (a : V) (h : V → ℝ) (r : V → ℕ) (l d : ℕ) : ℝ :=
  ∑ x, h x * observe G J (pair a x) (fun n => if Miss G n a r l d then 1 else 0)

def sumFailure (a : V) (h : V → ℝ) (r : V → ℕ) (l d : ℕ) : ℝ :=
  ∑ x, h x * eventMass G J (pair a x) 0 (fun N => Miss G N a r l d)

def detourError (a b : V) (h k : V → ℝ) (r : V → ℕ) (l d s : ℕ) : ℝ :=
  amount G J h a ∅ * oneFailure G J b k r d s +
    sumFailure G J a h r l d * amount G J k b ∅

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem local_height (r : V → ℕ) (a : V) (d : ℕ) (ha : r a ≤ d)
    (N : Counts E) (z : V) (hz : z ∈ localCluster G N (above G r d) a) :
    r z ≤ d := by
  have hc : ClosedFor G N (above G r d) (fun v => r v ≤ d) := by
    intro e _ he
    unfold above at he
    omega
  exact (hz _ hc).mp ha

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem local_increase (r : V → ℕ) (a : V) (d s : ℕ) (hd : d ≤ s)
    (N : Counts E) :
    localCluster G N (above G r d) a ⊆ localCluster G N (above G r s) a := by
  intro z p
  exact p.relax fun _ he => he.imp (lt_of_le_of_lt hd) (lt_of_le_of_lt hd)

theorem cutRow_eq (a b : V) (h k : V → ℝ) (L : Set V) :
    cutRow G J a b h k L = average h k (fun x y => pairW G J J (pair a x) 0
      (fun n m => remaining G J (cluster G (n+m) a ∩ L) b y)) := by
  let f := fun K x y => clusterMass G J a x K * remaining G J (K ∩ L) b y
  have he (x y : V) : pairW G J J (pair a x) 0
      (fun n m => remaining G J (cluster G (n+m) a ∩ L) b y) = ∑ K, f K x y :=
    pairW_by_total G J _ _ (fun N => cluster G N a) (fun K => remaining G J (K ∩ L) b y)
  simp_rw [he]
  rw [average_sum]
  refine sum_congr rfl fun K _ => ?_
  rw [arm_empty]
  exact (average_mul h k (fun x => clusterMass G J a x K)
    (fun y => remaining G J (K ∩ L) b y)).symm

omit [Fintype V] in
theorem detour_second (a x b y : V) (r : V → ℕ) (d s : ℕ)
    (ha : r a ≤ d) (hd : d ≤ s) (hJ : ∀ e, 0 ≤ J e) :
    eventMass G J (pair a x) (pair b y) (fun N => ¬Joins G N (above G r s) a b) ≤
      pairW G J J (pair a x) (pair b y)
        (eventTest (singleMiss G (above G r d) a b)) +
      correlation G J (pair a x) * observe G J (pair b y)
        (fun m => if Miss G m b r d s then 1 else 0) := by
  let f (m : Counts E) : ℝ := if Miss G m b r d s then 1 else 0
  have hf (m) : |f m| ≤ 1 := by unfold f; split <;> simp
  have he : correlation G J (pair a x) * observe G J (pair b y) f =
      pairW G J J (pair a x) (pair b y) (fun _ m => f m) := by
    rw [pairW_comm,pairW_first_test _ _ _ _ _ _ hf,mul_comm]
  rw [he,← pairW_add _ _ _ _ _ _ _ (eventTest_bound _) (fun _ m => hf m)]
  refine pairW_mono _ _ _ _ _ hJ hJ (onTotal_one_bound _) (R := 1+1) ?_ ?_
  · exact fun n m => (abs_add_le _ _).trans (add_le_add (eventTest_bound _ n m) (hf m))
  · intro n m _ _
    have hp (h : ¬Joins G (n+m) (above G r s) a b)
        (hc : ¬singleMiss G (above G r d) a b n m) : Miss G m b r d s := by
      obtain ⟨z,hz,hz'⟩ := Set.not_disjoint_iff.mp hc
      refine ⟨z,local_height G r a d ha (n+m) z hz',hz,?_⟩
      intro p
      have h₁ : Joins G (n+m) (above G r s) a z :=
        local_increase G r a d s hd (n+m) hz'
      exact h (h₁.trans (p.mono le_add_self).symm)
    unfold eventTest onTotal f
    split_ifs <;> norm_num
    tauto

omit [Fintype V] in
theorem detour_first (a x b y : V) (r : V → ℕ) (l d : ℕ) (hJ : ∀ e, 0 ≤ J e) :
    pairW G J J (pair a x) 0
      (fun n m => remaining G J (localCluster G (n+m) (above G r d) a) b y) ≤
    pairW G J J (pair a x) 0
      (fun n m => remaining G J (cluster G (n+m) a ∩ {z | r z ≤ l}) b y) +
      eventMass G J (pair a x) 0 (fun N => Miss G N a r l d) * correlation G J (pair b y) := by
  let c := correlation G J (pair b y)
  have hc := correlation_nonneg G J (pair b y) hJ
  let P := fun N => Miss G N a r l d
  have hP (n m) : |onTotal P (fun _ _ => 1) n m * c| ≤ c := by
    rw [abs_mul,abs_of_nonneg hc]
    exact mul_le_of_le_one_left hc (onTotal_one_bound _ _ _)
  rw [eventMass,← pairW_mul_const,
    ← pairW_add _ _ _ _ _ _ _ (fun _ _ => abs_remaining_le G J b y hJ _) hP]
  refine pairW_mono _ _ _ _ _ hJ hJ (fun _ _ => abs_remaining_le G J b y hJ _)
    (R := c+c) ?_ ?_
  · exact fun n m => (abs_add_le _ _).trans
      (add_le_add (abs_remaining_le G J b y hJ _) (hP n m))
  · intro n m _ _
    by_cases h : Miss G (n+m) a r l d
    · rw [onTotal,if_pos h,one_mul]
      exact (remaining_le G J _ b y hJ).trans
        (le_add_of_nonneg_left (remaining_nonneg _ _ _ _ _ hJ))
    · rw [onTotal,if_neg h,zero_mul,add_zero]
      apply remaining_antitone G J b y hJ
      exact fun z hz => by_contra fun p => h ⟨z,hz.2,hz.1,p⟩

theorem survfactor (a b : V) (h k : V → ℝ) (r : V → ℕ)
    (d s : ℕ) (hd : d ≤ s)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y) :
    localAmount G J a b h k r s ≤ localJ G J a b h k r d := by
  refine average_le h k hh hk fun x y => ?_
  have h := (adaptive_sandwich G J (pair a x) (above G r d) a b y (fun _ _ => 1)
    hJ (fun _ _ _ _ => rfl) (fun _ _ => le_of_eq abs_one) (fun _ _ => zero_le_one)).2
  simp only [one_mul] at h
  refine le_trans ?_ h
  exact pairW_mono _ _ _ _ _ hJ hJ (fun _ _ => abs_remaining_le G J b y hJ _)
    (fun _ _ => abs_remaining_le G J b y hJ _) (fun n m _ _ =>
      remaining_antitone G J b y hJ (local_increase G r a d s hd (n+m)))

/-- The right half of the sandwich is exact at any gap. -/
theorem sandwich_upper (a b : V) (h k : V → ℝ) (r : V → ℕ)
    (d l : ℕ) (ha : r a ≤ d) (hd : d ≤ l)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y) :
    cutRow G J a b h k {z | r z ≤ l} ≤ localJ G J a b h k r d := by
  rw [cutRow_eq]
  apply le_trans _ (survfactor G J a b h k r d d le_rfl hJ hh hk)
  refine average_le h k hh hk fun x y => ?_
  refine pairW_mono _ _ _ _ _ hJ hJ (fun _ _ => abs_remaining_le G J b y hJ _)
    (fun _ _ => abs_remaining_le G J b y hJ _) ?_
  intro n m _ _
  apply remaining_antitone G J b y hJ
  exact fun z hz => ⟨hz.relax fun _ he => he.elim,
    (local_height G r a d ha _ z hz).trans hd⟩

/-- The left half pays only a single-colour and a supplemented detour.
The intermediate observation radius d is free. -/
theorem sandwich_lower (a b : V) (h k : V → ℝ) (r : V → ℕ)
    (l d s : ℕ) (ha : r a ≤ d) (hd : d ≤ s)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y) :
    localJ G J a b h k r s ≤ cutRow G J a b h k {z | r z ≤ l} +
      detourError G J a b h k r l d s := by
  have hp (x y : V) :=
    (adaptive_sandwich G J (pair a x) (above G r d) a b y (fun _ _ => 1)
      hJ (fun _ _ _ _ => rfl) (fun _ _ => le_of_eq abs_one) (fun _ _ => zero_le_one)).1
  simp only [one_mul] at hp
  have hm (x y : V) :
      eventMass G J (pair a x) (pair b y) (fun N => ¬Joins G N (above G r s) a b) ≤
      pairW G J J (pair a x) 0
        (fun n m => remaining G J (cluster G (n+m) a ∩ {z | r z ≤ l}) b y) +
      (correlation G J (pair a x) * observe G J (pair b y)
          (fun m => if Miss G m b r d s then 1 else 0) +
        eventMass G J (pair a x) 0 (fun N => Miss G N a r l d) *
          correlation G J (pair b y)) := by
    have he := (detour_second G J a x b y r d s ha hd hJ).trans
      (add_le_add_right (hp x y) _)
    exact he.trans ((add_le_add_right (detour_first G J a x b y r l d hJ) _).trans_eq
      (by ring))
  rw [cutRow_eq]
  apply (average_le h k hh hk hm).trans_eq
  rw [average_add,average_add,average_mul,average_mul]
  simp only [detourError, amount, row, remaining_empty, oneFailure, sumFailure]

end
end IsingCurrent.Price
