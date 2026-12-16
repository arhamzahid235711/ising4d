import Ising4D.formal.PinProduct
import Ising4D.formal.PalmExtra

/-!
# Reading the distant part of a marked component

For a root inside the first sphere a path to a distant point must
last cross that sphere. Starting from the distant point, membership
in the exterior approximation can therefore be tested without the
root. An erroneous extra point forces a neutral crossing in the
two-colour sum. The terminal rows below need not have equal mass.
-/

namespace IsingCurrent.Price
noncomputable section
open Detector CurrentSwitch
open scoped Classical

variable {E V : Type*} (G : Bonds E V) (r : V → ℕ)

def farSet (c : ℕ) (N : Counts E) : Set V :=
  {v | ∃ u, r u = c ∧ Joins G N (below G r c) v u}

def surplus (z : V) (c e : ℕ) (N : Counts E) : Prop :=
  ∃ v, e ≤ r v ∧ v ∈ farSet G r c N ∧ ¬Joined G N z v

theorem farSet_agrees (hr : Height G r) (z : V) (c e : ℕ) (hz : r z ≤ c)
    (hc : c ≤ e) (N : Counts E) (hn : ¬surplus G r z c e N)
    (v : V) (hv : e ≤ r v) :
    v ∈ localCluster G N (fun _ => False) z ↔ v ∈ farSet G r c N := by
  constructor
  · intro h
    obtain ⟨u,hu,hp⟩ := hit_lower G r hr N _ v z c (hc.trans hv) hz (Joins.symm h)
    exact ⟨u,hu,hp.relax (fun _ h => Or.inr h)⟩
  · exact fun h => by_contra (fun he => hn ⟨v,hv,h,he⟩)

theorem far_observes {M c : ℕ} (hM : M < c) (f : Set V → ℝ) :
    Observes (outside G r M) (fun N => f (farSet G r c N)) := by
  intro n m h
  have hh (e) (he : ¬below G r c e) : n e = m e := by
    apply h
    unfold outside below
    unfold below at he
    omega
  have he : farSet G r c n = farSet G r c m := by
    ext v
    change (∃ u, r u = c ∧ u ∈ localCluster G n (below G r c) v) ↔
      (∃ u, r u = c ∧ u ∈ localCluster G m (below G r c) v)
    rw [read_counts G _ v n m hh]
  exact congrArg f he

theorem close_observes (z : V) (m : ℕ) (f : Set V → ℝ) :
    Observes (inside G r m) (fun N => f (localCluster G N (above G r m) z)) :=
  fun n k h => congrArg f (read_counts G (above G r m) z n k h)

end
end IsingCurrent.Price

namespace IsingLattice.Charges
noncomputable section
open Finset IsingCurrent CurrentSwitch Price Detector ConnectedHit
open scoped Classical

variable {β θ B I : ℝ} {c e : ℕ} {S : Finset Site} {z : S} {h k : S → ℝ}

theorem surplus_bound (g : GapScale θ B I c e) (hβ : 0 ≤ β) (ht : β ≤ θ)
    (u : ArmRows (spinGraph S) (fun _ => β) z h k) :
    tested (spinGraph S) (fun _ => β) z z h k
      (fun n m => surplus (spinGraph S) (spinRadius S) z c e (n+m)) ≤ gapError B I c e := by
  have hm := mul_le_one₀ u.first_mass
    (Simultaneous.amount_nonneg _ _ _ _ _ u.nonneg u.second) u.second_mass
  refine le_trans ?_ (mul_le_of_le_one_left g.error_nonneg hm)
  rw [← average_amount,tested]
  refine average_le h k u.first u.second fun x y => ?_
  apply le_trans _ (neutral_rate g.top_nonneg g.tail_nonneg g.ir_nonneg g.infrared
    c e g.small g.large g.gap S (fun _ => β) (fun _ => β)
    (fun _ => hβ) (fun _ => ht) (fun _ => hβ) (fun _ => ht) (fun _ _ => rfl) z x z y)
  refine pairW_mono _ _ _ _ _ (fun _ => hβ) (fun _ => hβ)
    (eventTest_bound _) (neutralCount_bound _ _ _ _ _ _ _) fun n m _ _ => ?_
  unfold eventTest
  split
  next h =>
    obtain ⟨v,hv,⟨q,hq,hh⟩,hn⟩ := h
    exact Cylinder.extra_annulus_count _ _ (spinRadius_height S) g.gap z x y n m q v
      hq.le hv (hh.symm.relax (fun _ h => h.elim)) hn
  · exact neutralCount_nonneg _ _ _ _ _ _ _ _ _

end
end IsingLattice.Charges
