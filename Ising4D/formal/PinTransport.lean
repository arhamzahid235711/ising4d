import Ising4D.formal.PinIdentity
import Ising4D.formal.PriceShift
import Ising4D.formal.PairCover

/-!
# Exact transport of the first pair and the full ordered charge

A bijective graph inclusion preserves all source tests. The transport
of the full bond cost uses its integrated deletion identity, including
the isolated diagonal. No limit is taken here.
-/

namespace IsingCurrent.Price
noncomputable section
open CurrentSwitch ConnectedHit Detector Ordered
open scoped Classical

variable {E E' V V' : Type*} [Fintype E] [Fintype E'] [Fintype V] [Fintype V']
  [DecidableEq V] [DecidableEq V'] {G : Bonds E V} {H : Bonds E' V'} (s : Inclusion G H)
  {h k : V → ℝ} {h' k' : V' → ℝ} {F : Set V} {F' : Set V'}

theorem remote_equiv (he : Function.Surjective s.edges) (hv : Function.Surjective s.vertices)
    (β : ℝ) (p : V) (hh : ∀ x, h' (s.vertices x) = h x)
    (hk : ∀ x, k' (s.vertices x) = k x)
    (f : Set V → ℝ) (g : Set V' → ℝ) (hf : ∀ P, g (s.vertices '' P) = f P) :
    integral (remote H (fun _ => β) (s.vertices p) h' k' (fun _ => False)) g =
    integral (remote G (fun _ => β) p h k (fun _ => False)) f := by
  let v := Equiv.ofBijective s.vertices ⟨s.vertices.injective,hv⟩
  have hj : pad s.edges (fun _ => β) = fun _ => β := by
    funext d
    obtain ⟨e,rfl⟩ := he d
    exact pad_image _ _ _
  rw [remote_integral,remote_integral,average,average]
  symm
  refine Fintype.sum_equiv v _ _ fun x => Fintype.sum_equiv v _ _ fun y => ?_
  simp only [v,Equiv.ofBijective_apply,hh,hk]
  have hp := s.pairW_pad (fun _ => β) (fun _ => β) (pair p x) (pair p y)
    (fun n m => g (localCluster H (n+m) (fun _ => False) (s.vertices p)))
  rw [hj,pad_pair,pad_pair] at hp
  rw [hp]
  simp only [← pad_add,Trail.localCluster_pad s (fun _ => False) (fun _ => False)
    (fun _ => Iff.rfl),hf]

omit [Fintype V] [Fintype V'] in
theorem remaining_equiv (he : Function.Surjective s.edges) (β : ℝ)
    (hF : ∀ x, s.vertices x ∈ F' ↔ x ∈ F) (x y : V) :
    remaining H (fun _ => β) F' (s.vertices x) (s.vertices y) =
    remaining G (fun _ => β) F x y := by
  have hj : pad s.edges (eraseSites G F (fun _ => β)) =
      eraseSites H F' (fun _ => β) := by
    funext d
    obtain ⟨e,rfl⟩ := he d
    simp only [pad_image,eraseSites,eraseBonds,replaceOn,Pi.zero_apply,incident,s.left,s.right,hF]
  have hp := s.correlation_pad (eraseSites G F (fun _ => β)) (pair x y)
  rw [hj,pad_pair] at hp
  simp only [remaining,hF,hp]

theorem average_remaining_equiv (he : Function.Surjective s.edges)
    (hv : Function.Surjective s.vertices) (β : ℝ)
    (hh : ∀ x, h' (s.vertices x) = h x) (hk : ∀ x, k' (s.vertices x) = k x)
    (hF : ∀ x, s.vertices x ∈ F' ↔ x ∈ F) :
    average h' k' (remaining H (fun _ => β) F') =
    average h k (remaining G (fun _ => β) F) := by
  let v := Equiv.ofBijective s.vertices ⟨s.vertices.injective,hv⟩
  unfold average
  symm
  refine Fintype.sum_equiv v _ _ fun x => Fintype.sum_equiv v _ _ fun y => ?_
  simp only [v,Equiv.ofBijective_apply,hh,hk,remaining_equiv s he β hF]

theorem globalCost_equiv (he : Function.Surjective s.edges)
    (hv : Function.Surjective s.vertices) {β : ℝ} (hβ : 0 ≤ β)
    (p : V) (hp : p ∉ F)
    (hh : ∀ x, h' (s.vertices x) = h x) (hk : ∀ x, k' (s.vertices x) = k x)
    (hF : ∀ x, s.vertices x ∈ F' ↔ x ∈ F) :
    globalCost H β (s.vertices p) F' h' k' = globalCost G β p F h k := by
  have ht := chargeexact H β (s.vertices p) F' h' k' hβ (mt (hF p).mp hp)
  have hI (x : V) : s.vertices x ∈ insert (s.vertices p) F' ↔ x ∈ insert p F := by
    simp only [Set.mem_insert_iff,s.vertices.injective.eq_iff,hF]
  rw [average_remaining_equiv s he hv β hh hk hF,average_remaining_equiv s he hv β hh hk hI,
    chargeexact G β p F h k hβ hp,hh,hk] at ht
  exact (add_right_cancel ht).symm

end
end IsingCurrent.Price
