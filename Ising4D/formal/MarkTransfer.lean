import Ising4D.formal.PriceInverse
import Ising4D.formal.Held

/-!
# Transferring local functions of a full two-arm cluster

The test depends on membership in the small box, which can depend
on counts outside every observation window. Two detour masses pay
for replacing the full clusters by clusters read within the larger
box. Between those two replacements the entire joint test can be
handled by one-arm comparisons.
-/

namespace IsingCurrent.Price
noncomputable section
open CurrentSwitch Finset Ordered Trail Detector ConnectedHit
open scoped Classical

variable {E V : Type*}

def ReadsNear (r : V → ℕ) (d : ℕ) (f : Set V → ℝ) : Prop :=
  ∀ P Q, (∀ u, r u ≤ d → (u ∈ P ↔ u ∈ Q)) → f P = f Q

theorem near_eq (G : Bonds E V) (N : Counts E) (z : V) (r : V → ℕ) (d m : ℕ)
    (f : Set V → ℝ) (hl : ReadsNear r d f) (h : ¬Miss G N z r d m) :
    f (localCluster G N (fun _ => False) z) = f (localCluster G N (above G r m) z) := by
  apply hl
  intro u hu
  exact ⟨fun a => by_contra fun b => h ⟨u,hu,a,b⟩,fun p C hc =>
    p C (fun e he _ => hc e he (by simp))⟩

theorem read_counts (G : Bonds E V) (I : E → Prop) (z : V)
    (N N' : Counts E) (hc : ∀ e, ¬I e → N e = N' e) :
    localCluster G N I z = localCluster G N' I z := by
  ext u
  constructor
  · exact fun p C hw => p C (fun e h hi => hw e ((hc e hi) ▸ h) hi)
  · exact fun p C hw => p C (fun e h hi => hw e ((hc e hi).symm ▸ h) hi)

variable [Fintype E] [Fintype V] [DecidableEq V]

theorem remote_cut (G : Bonds E V) (J : E → ℝ) (z : V) (h k : V → ℝ)
    (r : V → ℕ) (d m : ℕ) (I I' : E → Prop)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ x, 0 ≤ k x)
    (f : Set V → ℝ) (hf : ∀ P, 0 ≤ f P ∧ f P ≤ 1)
    (he : ∀ N, ¬Miss G N z r d m →
      f (localCluster G N I z) = f (localCluster G N I' z)) :
    integral (remote G J z h k I) f ≤ integral (remote G J z h k I') f +
      pairMissMass G J J ∅ ∅ z h k r d m := by
  let F := fun u v => f (localCluster G (u+v) I' z)
  let T := eventTest (fun u v => Miss G (u+v) z r d m)
  have hb (P) := (abs_of_nonneg (hf P).1).trans_le (hf P).2
  have ht (u v) : |T u v| ≤ 1 := eventTest_bound _ _ _
  have hh' (u v) : f (localCluster G (u+v) I z) ≤ F u v + T u v := by
    by_cases hx : Miss G (u+v) z r d m
    · exact (hf _).2.trans (le_add_of_nonneg_of_le (hf _).1 (by simp [T,eventTest,hx]))
    rw [show T u v = 0 by simp [T,eventTest,hx],add_zero,he _ hx]
  rw [remote_integral,remote_integral]
  simp only [average,pairMissMass,terminalWeight,Set.mem_empty_iff_false,or_self,if_false,
    ← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hh x) (hk y))
  change _ ≤ pairW G J J (pair z x) (pair z y) F + pairW G J J (pair z x) (pair z y) T
  rw [← pairW_add _ _ _ _ _ _ _ (show ∀ u v, |F u v| ≤ 1 from fun _ _ => hb _) ht]
  exact pairW_mono _ _ _ _ _ hJ hJ (fun _ _ => hb _)
    (fun u v => (abs_add_le _ _).trans (add_le_add (hb _) (ht u v)))
    (fun u v _ _ => hh' u v)

variable {G : Bonds E V} {J : E → ℝ} {z : V} {h k w : V → ℝ}
  {I : E → Prop} {δ ε : ℝ}

theorem Held.cluster_cut (h1 : Held G J J z h w I δ) (h2 : Held G J J z k w I ε)
    (hJ : ∀ e, 0 ≤ J e) (hk : ∀ x, 0 ≤ k x) (hw : ∀ x, 0 ≤ w x)
    (hm : amount G J k z ∅ ≤ 1) (ht : amount G J w z ∅ ≤ 1) (hε : 0 ≤ ε)
    (O : E → Prop) (hi : ∀ e, ¬O e → I e)
    (f : Set V → ℝ) (hf : ∀ P, 0 ≤ f P ∧ f P ≤ 1) :
    integral (remote G J z h k O) f ≤ integral (remote G J z w w O) f + (δ+ε) := by
  have hb (P) := (abs_of_nonneg (hf P).1).trans_le (hf P).2
  rw [remote_test _ _ _ _ _ _ _ hJ hb,remote_test _ _ _ _ _ _ _ hJ hb]
  refine Held.joint h1 h2 hJ hJ hw hk hw ht hm ht hε
    (fun n m => f (localCluster G (n+m) O z)) ?_ ?_ (fun _ _ => hf _)
  · intro m n n' he
    exact congrArg f (read_counts G O z (n+m) (n'+m)
      (fun e h => by simp only [Pi.add_apply,he e (hi e h)]))
  intro n m m' he
  exact congrArg f (read_counts G O z (n+m) (n+m')
    (fun e h => by simp only [Pi.add_apply,he e (hi e h)]))

theorem Held.cluster_whole (h1 : Held G J J z h w I δ) (h2 : Held G J J z k w I ε)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ x, 0 ≤ k x) (hw : ∀ x, 0 ≤ w x)
    (hm : amount G J k z ∅ ≤ 1) (ht : amount G J w z ∅ ≤ 1) (hε : 0 ≤ ε)
    (r : V → ℕ) (d m : ℕ) (hi : ∀ e, ¬above G r m e → I e)
    (f : Set V → ℝ) (hf : ∀ P, 0 ≤ f P ∧ f P ≤ 1) (hl : ReadsNear r d f) :
    integral (remote G J z h k (fun _ => False)) f ≤
      integral (remote G J z w w (fun _ => False)) f +
      ((δ+ε) + pairMissMass G J J ∅ ∅ z h k r d m + pairMissMass G J J ∅ ∅ z w w r d m) := by
  have he (N : Counts E) := near_eq G N z r d m f hl
  have ha := remote_cut G J z h k r d m (fun _ => False) (above G r m) hJ hh hk f hf he
  have hb := Held.cluster_cut h1 h2 hJ hk hw hm ht hε (above G r m) hi f hf
  have hc := remote_cut G J z w w r d m (above G r m) (fun _ => False) hJ hw hw f hf
    (fun N h => (he N h).symm)
  linarith only [ha,hb,hc]

end
end IsingCurrent.Price
