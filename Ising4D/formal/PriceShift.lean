import Ising4D.formal.ContactIntegral
import Ising4D.formal.ClusterInclusion

/-!
# Local deletion prices under relabelling

An isomorphism carries the strengths, the two survival masks, the
observation radius and the incident bonds. This is used to centre
a finite volume at a prescribed mark before exhaustion.
-/

namespace IsingCurrent.Price
noncomputable section

open ConnectedHit Detector CurrentSwitch
open scoped Classical

variable {E E' V V' : Type*} {G : Bonds E V} {H : Bonds E' V'} (s : Inclusion G H)
  {r : V → ℕ} {r' : V' → ℕ} {h k : V → ℝ} {h' k' : V' → ℝ} {F : Set V} {F' : Set V'}

theorem joins_equiv (he : Function.Surjective s.edges)
    (hr : ∀ x, r' (s.vertices x) = r x) (d : ℕ) (N : Counts E) (a b : V) :
    Joins H (pad s.edges N) (above H r' d) (s.vertices a) (s.vertices b) ↔
      Joins G N (above G r d) a b := by
  have hu (e : E) : above H r' d (s.edges e) ↔ above G r d e := by
    simp only [above,s.left,s.right,hr]
  constructor
  · intro h U hc
    let A := s.vertices '' {x | U x}
    have ha (x) : s.vertices x ∈ A ↔ U x := s.vertices.injective.mem_set_image
    have hA : ClosedFor H (pad s.edges N) (above H r' d) (· ∈ A) := by
      intro f
      obtain ⟨e,rfl⟩ := he f
      simp only [pad_image,hu,s.left,s.right,ha]
      exact hc e
    exact (ha a).symm.trans ((h _ hA).trans (ha b))
  · intro h U hc
    apply h (fun x => U (s.vertices x))
    intro e hn hi
    simpa only [s.left,s.right] using hc (s.edges e) (by rwa [pad_image]) (mt (hu e).mp hi)

variable [Fintype E] [Fintype E'] [DecidableEq V] [DecidableEq V']

theorem localEvent_equiv (he : Function.Surjective s.edges)
    (hr : ∀ x, r' (s.vertices x) = r x) (d : ℕ) (J : E → ℝ) (a x b y : V) :
    eventMass H (pad s.edges J) (pair (s.vertices a) (s.vertices x))
      (pair (s.vertices b) (s.vertices y))
      (fun N => ¬ Joins H N (above H r' d) (s.vertices a) (s.vertices b)) =
    eventMass G J (pair a x) (pair b y) (fun N => ¬ Joins G N (above G r d) a b) := by
  unfold eventMass
  rw [← pad_pair,← pad_pair,s.pairW_pad]
  refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
  simp only [onTotal,← pad_add,joins_equiv s he hr]

variable [Fintype V] [Fintype V']

theorem localJ_equiv (he : Function.Surjective s.edges) (hv : Function.Surjective s.vertices)
    (hr : ∀ x, r' (s.vertices x) = r x) (d : ℕ) (J : E → ℝ) (a b : V)
    (hh : ∀ x, h' (s.vertices x) = h x) (hk : ∀ x, k' (s.vertices x) = k x) :
    localJ H (pad s.edges J) (s.vertices a) (s.vertices b) h' k' r' d =
      localJ G J a b h k r d := by
  let v := Equiv.ofBijective s.vertices ⟨s.vertices.injective,hv⟩
  unfold localJ average
  symm
  refine Fintype.sum_equiv v _ _ fun x => Fintype.sum_equiv v _ _ fun y => ?_
  simp only [v,Equiv.ofBijective_apply,hh,hk,localEvent_equiv s he hr]

theorem nearby_equiv (he : Function.Surjective s.edges) (hv : Function.Surjective s.vertices)
    (hr : ∀ x, r' (s.vertices x) = r x) (d : ℕ) (β u : ℝ) (p a b : V)
    (hh : ∀ x, h' (s.vertices x) = h x) (hk : ∀ x, k' (s.vertices x) = k x)
    (hF : ∀ x, s.vertices x ∈ F' ↔ x ∈ F) :
    nearby H F' (incidentPath H β (s.vertices p) u) (s.vertices a) (s.vertices b) h' k' r' d =
      nearby G F (incidentPath G β p u) a b h k r d := by
  have hj : eraseSites H F' (incidentPath H β (s.vertices p) u) =
      pad s.edges (eraseSites G F (incidentPath G β p u)) := by
    funext f
    obtain ⟨e,rfl⟩ := he f
    simp only [pad_image,eraseSites,eraseBonds,replaceOn,Pi.zero_apply,incident,incidentPath,
      Set.mem_singleton_iff,s.left,s.right,s.vertices.injective.eq_iff,hF]
  rw [nearby,nearby,hj]
  refine localJ_equiv s he hv hr d _ a b ?_ ?_ <;>
    intro x <;> simp only [terminalWeight,hF,hh,hk]

theorem localContact_equiv (he : Function.Surjective s.edges) (hv : Function.Surjective s.vertices)
    (hr : ∀ x, r' (s.vertices x) = r x) (d : ℕ) (β u : ℝ) (p : V)
    (hh : ∀ x, h' (s.vertices x) = h x) (hk : ∀ x, k' (s.vertices x) = k x)
    (hF : ∀ x, s.vertices x ∈ F' ↔ x ∈ F) :
    localContact H β (s.vertices p) F' h' k' r' d u = localContact G β p F h k r d u := by
  let w := Equiv.ofBijective s.edges ⟨s.edges.injective,he⟩
  unfold localContact
  symm
  refine Fintype.sum_equiv w _ _ fun e => ?_
  simp only [w,Equiv.ofBijective_apply,s.left,s.right,nearby_equiv s he hv hr d β u p _ _ hh hk hF,
    nearby_equiv s he hv hr d β u p _ _ hk hh hF,speed,incident,Set.mem_singleton_iff,
    s.vertices.injective.eq_iff]

theorem localCost_equiv (he : Function.Surjective s.edges) (hv : Function.Surjective s.vertices)
    (hr : ∀ x, r' (s.vertices x) = r x) (d : ℕ) (β : ℝ) (p : V)
    (hh : ∀ x, h' (s.vertices x) = h x) (hk : ∀ x, k' (s.vertices x) = k x)
    (hF : ∀ x, s.vertices x ∈ F' ↔ x ∈ F) :
    localCost H β (s.vertices p) F' h' k' r' d = localCost G β p F h k r d := by
  unfold localCost
  rw [show localContact H β (s.vertices p) F' h' k' r' d = localContact G β p F h k r d
    from funext fun u => localContact_equiv s he hv hr d β u p hh hk hF]

end
end IsingCurrent.Price
