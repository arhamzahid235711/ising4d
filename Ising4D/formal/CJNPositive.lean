import Ising4D.formal.CJNInteraction
import Ising4D.formal.CJNCompare

/-!
# Coefficient signs and monotonicity at every finite order

The induction is simultaneous over *all* nonnegative strengths on
the fixed bond list, including complete erasures of sites. Signs for
L and R through n give signs for H through n+1. The one-bond secant
then orders L through n. The two first derivative identities advance
the signs for both L and R to n+1.
-/

namespace IsingCurrent.CJN
noncomputable section
open CurrentSwitch Finset Jet
open scoped Classical
variable {V E : Type*} (G : Bonds E V) [Fintype E] [DecidableEq V]

def Good (n : ℕ) : Prop :=
  ∀ J : E → ℝ, (∀ e, 0 ≤ J e) →
    (∀ x, PosTo n (L G J x)) ∧ (∀ K, PosTo n (R G J K))

variable {G} {n : ℕ}

theorem Good.off (p : Good G n) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (K : Set V) (x : V) :
    PosTo n (Loff G J K x) := by
  by_cases hx : x ∈ K
  · rw [Loff_in G J K hx]; exact posTo_zero
  · rw [Loff_out G J K hx hJ]
    exact ((p _ (eraseSites_nonneg G K J hJ)).1 x).keep_of K

variable [Fintype V]

theorem Good.leg_pos (p : Good G n) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (x y z : V) :
    PosTo n (leg G J x y z) := by
  refine posTo_sum _ _ fun K _ => ?_
  exact (((p J hJ).2 K).sq.scale (clusterMass_nonneg G J x y K hJ)).mul
    (p.off J hJ K z)

theorem Good.H_pos (p : Good G n) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (u v : V) :
    PosTo (n+1) (H G J u v) := by
  refine posTo_cons (by rw [H_nil]) ?_
  intro w
  rw [D_H G J u v w hJ]
  exact (p.leg_pos J hJ u w v).add (p.leg_pos J hJ v w u)

theorem Good.gap (p : Good G n) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (K : Set V) (x : V) :
    PosTo n (L G J x - Loff G J K x) := by
  by_cases hx : x ∈ K
  · rw [Loff_in G J K hx,sub_zero]
    exact (p J hJ).1 x
  rw [Loff_out G J K hx hJ]
  have hm : eraseSites G K J ≤ J := by
    intro e
    simp only [eraseSites,eraseBonds,replaceOn,Pi.zero_apply]
    split
    · exact hJ e
    · exact le_rfl
  have h := L_mono_of_H G _ J x (eraseSites_nonneg G K J hJ) hm p.H_pos
  intro w hw
  rw [val_sub,keep_val]
  split
  · exact h w hw
  · rw [sub_zero]; exact (p J hJ).1 x w hw

theorem Good.step (p : Good G n) : Good G (n+1) := by
  intro J hJ
  constructor
  · intro x
    refine posTo_cons (by rw [L_nil]) ?_
    intro y
    rw [cjn_ratio G J x y hJ]
    exact posTo_sum _ _ fun K _ =>
      ((p J hJ).2 K).sq.scale (clusterMass_nonneg G J x y K hJ)
  · intro K
    refine posTo_cons (by rw [R_nil _ _ _ hJ]; exact zero_le_one) ?_
    intro x
    rw [D_R G J K x hJ]
    exact ((p J hJ).2 K).mul (p.gap J hJ K x)

variable (G)

theorem positive (n : ℕ) : Good G n := by
  induction n with
  | zero =>
    intro J hJ
    constructor
    · intro x w hw
      rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw),L_nil]
    · intro K w hw
      rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw),R_nil G J K hJ]
      exact zero_le_one
  | succ n ih => exact ih.step

theorem L_mono (J K : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (h : J ≤ K) (x : V) (w : List V) :
    L G J x w ≤ L G K x w := by
  have hp := L_mono_of_H G J K x hJ h (positive G w.length).H_pos w le_rfl
  rwa [val_sub,sub_nonneg] at hp

end
end IsingCurrent.CJN
