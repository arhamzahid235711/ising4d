import Ising4D.formal.Bridge

/-!
# Exact masses of the two kinds of bridge

Deleting all selected copies leaves a four-source current and a
sourceless current. Switch the two sources on the far side. In the
reverse direction the disconnection event forces the bond empty.
Every equality below keeps both original sourceless normalisers.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch
open scoped Classical

variable {E V : Type*} (G : Bonds E V)

def bridgeTest (e : E) (a x u v : V) (n m : Counts E) : ℝ :=
  if BridgeCut G e a x u v (n+m) then 1 else 0

def bridgeSelected (e : E) (a x u v : V) (R T : ℕ → Prop) (n m : Counts E) : ℝ :=
  selectCount e R (fun n m => selectCount e T (fun m n => bridgeTest G e a x u v n m) m n) n m

theorem bridgeTest_bound (e : E) (a x u v : V) (n m : Counts E) :
    |bridgeTest G e a x u v n m| ≤ 1 := by unfold bridgeTest; split <;> simp

theorem ignores_second_bridge (e : E) (a x u v : V) (R : ℕ → Prop) :
    IgnoresBond e (fun m n => selectCount e R (bridgeTest G e a x u v) n m) := by
  intro m m' n he
  have hh : BridgeCut G e a x u v (n+m) ↔ BridgeCut G e a x u v (n+m') :=
    BridgeCut.congr fun f hf => by simp [he f hf]
  simp only [selectCount,bridgeTest,hh]

theorem ignores_first_bridge (e : E) (a x u v : V) (T : ℕ → Prop) :
    IgnoresBond e (fun n m => selectCount e T (fun m n => bridgeTest G e a x u v n m) m n) := by
  intro n n' m he
  have hh : BridgeCut G e a x u v (n+m) ↔ BridgeCut G e a x u v (n'+m) :=
    BridgeCut.congr fun f hf => by simp [he f hf]
  simp only [selectCount,bridgeTest,hh]

variable [Fintype E] [DecidableEq V] (J : E → ℝ)

theorem bridge_removed (e : E) (a x u v : V) (ho : Oriented G e u v)
    (R T : ℕ → Prop) {c d : ℝ}
    (hr : ∀ k, R k → oddCopies k) (ht : ∀ k, T k → evenCopies k)
    (hs : HasSum (edgeSelect R (J e)) c) (hs' : HasSum (edgeSelect T (J e)) d) :
    pairW G J J (pair a x) 0 (bridgeSelected G e a x u v R T) =
      c * d * pairW G J J (pair a x + pair u v) 0
        (bridgeSelected G e a x u v noCopies noCopies) := by
  have h1 := remove_selected G J J (pair a x) 0 (pair u v) e R _
    (fun k hk => (if_neg (hr k hk)).trans ho.pair)
    (ignores_first_bridge G e a x u v T) hs
    (fun n m => selectCount_bound e T (fun m n => bridgeTest_bound G e a x u v n m) m n)
  have h2 := remove_selected G J J 0 (pair a x + pair u v) 0 e T _
    (fun k hk => if_pos (ht k hk))
    (ignores_second_bridge G e a x u v noCopies) hs'
    (fun m n => selectCount_bound e noCopies (bridgeTest_bound G e a x u v) n m)
  rw [zero_add,pairW_comm G J J 0,pairW_comm G J J 0] at h2
  refine h1.trans ?_
  rw [mul_assoc]
  refine congrArg (c * ·) (Eq.trans ?_ (h2.trans (congrArg (d * ·) ?_)))
  · refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
    simp only [selectCount]
    split_ifs <;> rfl
  · refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
    simp only [bridgeSelected,selectCount]
    split_ifs <;> rfl

theorem empty_bridge_switch (e : E) (a x u v : V) (ho : Oriented G e u v) :
    pairW G J J (pair a x + pair u v) 0 (bridgeSelected G e a x u v noCopies noCopies) =
      disconnection G J a u v x := by
  let A := pair a x + pair u v
  let P := fun N : Counts E => N e = 0 ∧ Joined G N a u ∧ ¬ Joined G N a v
  let F := fun (N _ : Counts E) => if P N then (1 : ℝ) else 0
  have hs := path_switch G J J (fun _ => False) A 0 v x F
    (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    (M := 1) (fun _ _ => by unfold F; split <;> simp)
  have ha : A + pair v x = pair a u := by
    rw [show A = pair a x + pair u v from rfl,add_assoc,pair_chain,pair_comm u x,pair_chain]
  rw [ha,zero_add] at hs
  refine Eq.trans ?_ (hs.trans ?_)
  · refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
    by_cases he : (n+m) e = 0
    · obtain ⟨hn,hm⟩ := Nat.add_eq_zero_iff.mp he
      simp only [bridgeSelected,selectCount,noCopies,hn,hm,if_true,bridgeTest,BridgeCut,
        joins_off_empty G e (n+m) _ _ he,onTotal,F,P,he,true_and]
      split_ifs <;> tauto
    · have hne : ¬ (n e = 0 ∧ m e = 0) := fun hz => he (Nat.add_eq_zero_iff.mpr hz)
      simp only [bridgeSelected,selectCount,noCopies,onTotal,F,P,he,false_and,if_false,ite_self]
      split_ifs <;> tauto
  · refine pairW_congr_sources _ _ _ _ _ fun n m hn hm => ?_
    have hu := (finite_source_joined G n a u hn).mono (show n ≤ n+m from le_self_add)
    have hx := (finite_source_joined G m v x hm).mono (show m ≤ n+m from le_add_self)
    by_cases hv : Joined G (n+m) a v
    · simp [onTotal,F,P,hv]
    · have he : (n+m) e = 0 := Nat.eq_zero_of_not_pos fun hp =>
        hv (hu.trans (ho.joins hp (by simp)))
      simp [onTotal,F,P,hu,hx,hv,he]

/-- Eq. (onepiv) before summing the terminal x. All positive odd
multiplicities in the first current and all even multiplicities in
the second are retained. -/
theorem support_bridge_mass (e : E) (a x u v : V) (ho : Oriented G e u v) :
    eventMass G J (pair a x) 0 (SupportBridge G e a x u v) =
      Real.sinh (J e) * Real.cosh (J e) * disconnection G J a u v x := by
  have h := bridge_removed G J e a x u v ho oddCopies evenCopies
    (fun _ h => h) (fun _ h => h) (oddCopies_sum _) (evenCopies_sum _)
  rw [empty_bridge_switch G J e a x u v ho] at h
  refine Eq.trans ?_ h
  refine pairW_congr_sources _ _ _ _ _ fun n m hn hm => ?_
  by_cases hc : BridgeCut G e a x u v (n+m)
  · have hn' := hc.first_odd hn
    have hm' := hc.second_even ho hm
    have hp : 0 < n e := Nat.pos_of_ne_zero fun hz => hn' (by simp [hz])
    have ht : 0 < (n+m) e := hp.trans_le le_self_add
    simp only [onTotal,SupportBridge,bridgeSelected,selectCount,bridgeTest,ht,hc,hn',hm',if_true,and_self]
  · simp [onTotal,SupportBridge,bridgeSelected,selectCount,bridgeTest,hc]

/-- Requiring one copy in the entire sum changes the factor. -/
theorem one_bridge_mass (e : E) (a x u v : V) (ho : Oriented G e u v) :
    eventMass G J (pair a x) 0 (OneBridge G e a x u v) =
      J e * disconnection G J a u v x := by
  have h := bridge_removed G J e a x u v ho oneCopy noCopies
    (by intro k hk; unfold oneCopy at hk; subst k; exact one_ne_zero)
    (by intro k hk; unfold noCopies at hk; subst k; exact Nat.cast_zero) (oneCopy_sum _) (noCopies_sum _)
  rw [empty_bridge_switch G J e a x u v ho,mul_one] at h
  refine Eq.trans ?_ h
  refine pairW_congr_sources _ _ _ _ _ fun n m hn _ => ?_
  by_cases hc : BridgeCut G e a x u v (n+m)
  · have hn' := hc.first_odd hn
    have hp : 0 < n e := Nat.pos_of_ne_zero fun hz => hn' (by simp [hz])
    have he : (n+m) e = 1 ↔ oneCopy (n e) ∧ noCopies (m e) := by
      unfold oneCopy noCopies
      rw [Pi.add_apply]
      omega
    simp only [onTotal,OneBridge,bridgeSelected,selectCount,bridgeTest,hc,and_true,if_true,he]
    split_ifs <;> tauto
  · simp [onTotal,OneBridge,bridgeSelected,selectCount,bridgeTest,hc]

end
end IsingCurrent
