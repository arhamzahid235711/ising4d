import Ising4D.formal.HitSquare
import Ising4D.formal.Detector
import Ising4D.formal.BondCovariance

/-!
# A one-sided exterior test for a retained hit

Both switched legs start at v. To detect a hit of K far from v, look
for a path from K to an intermediate sphere, staying outside the sphere.
On a false detection the union of all components intersecting K avoids
both switched legs. Expose this union and pay only a double sourceless
crossing mass. At suitable radii a sum over two spheres is sufficient.
-/

namespace IsingCurrent.HitDetector

open Finset CurrentSwitch Ordered ConnectedHit Detector
open scoped Classical
noncomputable section

variable {E V : Type*} (G : Bonds E V) (r : V → ℕ)

/-- Only edges with both ends at heights at least d are used. -/
def detects (d : ℕ) (K : Set V) (N : Counts E) : Prop :=
  ∃ x ∈ K, ∃ u, r u = d ∧ Joins G N (below G r d) x u

def realHit (v : V) (K : Set V) (N : Counts E) : Prop := v ∈ cover G K N

def near (d : ℕ) (S : Set V) : Prop := ∃ u, r u = d ∧ u ∈ S

theorem detects_reads (d : ℕ) (K : Set V) (N M : Counts E)
    (he : ∀ e, ¬below G r d e → N e = M e) :
    detects G r d K N ↔ detects G r d K M := by
  have h (x u : V) : Joins G N (below G r d) x u ↔ Joins G M (below G r d) x u := by
    constructor
    · intro p S hs
      exact p S (fun e hn hi => hs e ((he e hi) ▸ hn) hi)
    · intro p S hs
      exact p S (fun e hm hi => hs e ((he e hi).symm ▸ hm) hi)
  simp only [detects,h]

theorem detects_true (v : V) (K : Set V) (d : ℕ) (hr : Height G r)
    (hv : r v ≤ d) (hK : ∀ x ∈ K, d ≤ r x) (N : Counts E) :
    realHit G v K N → detects G r d K N := by
  rintro ⟨x,hx,p⟩
  obtain ⟨u,hu,ph⟩ := hit_lower G r hr N _ x v d (hK x hx) hv p
  exact ⟨x,hx,u,hu,ph.relax fun _ he => Or.inr he⟩

theorem detects_near (K : Set V) (d : ℕ) (N : Counts E) :
    detects G r d K N → near r d (cover G K N) := by
  rintro ⟨x,hx,u,hu,p⟩
  exact ⟨u,hu,x,hx,p.relax fun _ he => he.elim⟩

theorem near_crosses (K : Set V) (d R : ℕ) (hr : Height G r) (hd : d ≤ R)
    (hK : ∀ x ∈ K, R ≤ r x) (N : Counts E) :
    near r d (cover G K N) → ∃ u, r u = d ∧ ∃ w, r w = R ∧ Joined G N u w := by
  rintro ⟨u,hu,x,hx,p⟩
  obtain ⟨w,hw,ph⟩ := hit_upper G r hr N _ u x R (hu.trans_le hd) (hK x hx) p.symm
  exact ⟨u,hu,w,hw,ph.relax fun _ he => he.elim⟩

variable [Fintype E] [DecidableEq V] [Fintype V] (J : E → ℝ)

def sphereCost (d R : ℕ) : ℝ :=
  ∑ u with r u = d, ∑ w with r w = R, correlation G J (pair u w) ^ 2

theorem sourceless (u w : V) :
    eventMass G J 0 0 (fun N => Joined G N u w) = correlation G J (pair u w) ^ 2 := by
  have h := one_visit G J u u w
  rw [pair_self,pair_comm w u] at h
  exact h.trans (sq _).symm

theorem near_bound (K : Set V) (d R : ℕ) (hr : Height G r) (hd : d ≤ R)
    (hK : ∀ x ∈ K, R ≤ r x) (hJ : ∀ e, 0 ≤ J e) :
    eventMass G J 0 0 (fun N => near r d (cover G K N)) ≤ sphereCost G r J d R := by
  have h (u : V) : eventMass G J 0 0 (fun N => ∃ w, r w = R ∧ Joined G N u w) ≤
      ∑ w with r w = R, correlation G J (pair u w) ^ 2 := by
    simp_rw [← sourceless G J u]
    refine eventMass_cover G J _ _ hJ _ (fun w N => Joined G N u w) _ ?_
    intro n m _ _ hp
    simpa only [mem_filter,mem_univ,true_and] using hp
  refine (eventMass_cover G J _ _ hJ _ (fun u N => ∃ w, r w = R ∧ Joined G N u w)
    (univ.filter fun u => r u = d) ?_).trans (sum_le_sum fun u _ => h u)
  intro n m _ _ hp
  simpa only [mem_filter,mem_univ,true_and] using near_crosses G r K d R hr hd hK (n+m) hp

/-- Charge an arbitrary test of the cover, on avoidance, to the double
sourceless law. The two original correlations stay as factors. -/
theorem outside_bound (v c x : V) (K : Set V) (F : Set V → Prop) (hJ : ∀ e, 0 ≤ J e) :
    eventMass G J (pair v c) (pair v x) (fun N => F (cover G K N) ∧ ¬realHit G v K N) ≤
    eventMass G J 0 0 (fun N => F (cover G K N)) *
      (correlation G J (pair v c) * correlation G J (pair v x)) := by
  rw [eventMass_by_total G J _ _ (cover G K),eventMass_by_total G J 0 0 (cover G K),sum_mul]
  refine sum_le_sum fun L _ => ?_
  by_cases hf : F L
  · have hs := fixed_avoid G J v c v x K L hJ
    have hc : eventMass G J 0 0 (fun N => cover G K N = L ∧ F (cover G K N)) =
        coverMass G J K L := by
      refine eventMass_congr _ _ _ _ fun n m _ _ => ?_
      exact ⟨And.left, fun he => ⟨he, he.symm ▸ hf⟩⟩
    rw [hc]
    refine (le_of_eq ?_).trans (hs.le.trans (mul_le_mul_of_nonneg_left ?_
      (eventMass_nonneg _ _ _ _ _ hJ)))
    · refine eventMass_congr _ _ _ _ fun n m _ _ => and_congr_right fun he => ?_
      have he' := Joins.refl G (n+m) (fun _ => False) v
      simp only [realHit,he,hf,he',true_and,or_self]
    · have hb := Interaction.after_antitone G J v c v x hJ (Set.empty_subset L)
      dsimp only at hb
      rw [Triple.after_empty] at hb
      exact hb.trans ((le_add_of_nonneg_right (disconnection_nonneg G J v c v x hJ)).trans_eq
        (interaction_add_disconnection G J v c v x))
  · have h0 : eventMass G J (pair v c) (pair v x)
        (fun N => cover G K N = L ∧ F (cover G K N) ∧ ¬realHit G v K N) = 0 :=
      eventMass_zero G J _ _ fun n m _ _ h => hf (h.1 ▸ h.2.1)
    rw [h0]
    exact mul_nonneg (eventMass_nonneg _ _ _ _ _ hJ) (mul_nonneg
      (correlation_nonneg _ _ _ hJ) (correlation_nonneg _ _ _ hJ))

theorem detects_bound (v c x : V) (K : Set V) (d R : ℕ) (hr : Height G r) (hd : d ≤ R)
    (hK : ∀ y ∈ K, R ≤ r y) (hJ : ∀ e, 0 ≤ J e) :
    eventMass G J (pair v c) (pair v x) (detects G r d K) ≤
    eventMass G J (pair v c) (pair v x) (realHit G v K) +
      sphereCost G r J d R * (correlation G J (pair v c) * correlation G J (pair v x)) := by
  rw [eventMass_split G J _ _ _ (realHit G v K)]
  refine add_le_add (eventMass_mono _ _ _ _ hJ fun _ _ _ _ h => h.2) ?_
  refine le_trans ?_ ((outside_bound G J v c x K (near r d) hJ).trans
    (mul_le_mul_of_nonneg_right (near_bound G r J K d R hr hd hK hJ)
      (mul_nonneg (correlation_nonneg _ _ _ hJ) (correlation_nonneg _ _ _ hJ))))
  exact eventMass_mono _ _ _ _ hJ fun _ _ _ _ h => ⟨detects_near _ _ _ _ _ h.1,h.2⟩

open HitSquare

def event (h : V → ℝ) (c v : V) (P : Counts E → Prop) : ℝ :=
  ∑ x, h x * eventMass G J (pair v c) (pair v x) P

theorem event_hit (h : V → ℝ) (c v : V) (K : Set V) :
    event G J h c v (realHit G v K) = previous (switched G J h c v) K := by
  simp only [event,previous,switched,sum_mul]
  rw [sum_comm (f := fun P x =>
    h x * eventMass G J (pair v c) (pair v x) (fun N => cluster G N v = P) * flag P K)]
  refine sum_congr rfl fun x _ => ?_
  rw [eventMass_by_total G J _ _ (fun N => cluster G N v),mul_sum]
  refine sum_congr rfl fun P _ => ?_
  by_cases hp : Disjoint K P
  · rw [flag,if_pos hp,mul_zero]
    have h0 : eventMass G J (pair v c) (pair v x)
        (fun N => cluster G N v = P ∧ realHit G v K N) = 0 := by
      refine eventMass_zero G J _ _ fun n m _ _ ht => ?_
      have h1 := (cover_iff G K (n+m) v).mp ht.2
      exact h1 (ht.1.symm ▸ hp.symm)
    rw [h0,mul_zero]
  · rw [flag,if_neg hp,mul_one]
    refine congrArg (h x * ·) (eventMass_congr _ _ _ _ fun n m _ _ => ?_)
    exact ⟨And.left,fun he => ⟨he,(cover_iff G K (n+m) v).mpr
      (fun hd => hp (he ▸ hd.symm))⟩⟩

theorem event_bound (h : V → ℝ) (c v : V) (K : Set V) (d R : ℕ)
    (hr : Height G r) (hd : d ≤ R) (hK : ∀ y ∈ K, R ≤ r y)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) :
    event G J h c v (detects G r d K) ≤ previous (switched G J h c v) K +
      sphereCost G r J d R * ∑ P, switched G J h c v P := by
  rw [← event_hit,switched_sum,pair_comm c v]
  simp only [event,amount,row,remaining_empty,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  exact (mul_le_mul_of_nonneg_left (detects_bound G r J v c x K d R hr hd hK hJ) (hh x)).trans_eq
    (by ring)

end
end IsingCurrent.HitDetector
