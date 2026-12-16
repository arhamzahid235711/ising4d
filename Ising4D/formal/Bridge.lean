import Ising4D.formal.MarkedCount
import Ising4D.formal.Pairing
import Ising4D.formal.FirstExit

/-!
# Oriented support bridges and one-copy bridges

Deleting a bond here removes every copy in both currents. The oriented
test places a,u together on one side and v,x together on the other.
Under sources ax and ∅ the first count is necessarily odd and the
second even. A marked arrival at v is unique, and v lies in the source
component of the first current alone. The argument allows parallel
bonds and a vertex type with infinitely many isolated sites.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch
open scoped Classical

variable {E V : Type*} {G : Bonds E V} {e f : E} {a x u v w : V} {N : Counts E}

theorem Oriented.joins (ho : Oriented G e u v) {I : E → Prop} (hp : 0 < N e) (hi : ¬I e) :
    Joins G N I u v := by
  have h := Joins.edge G N I e hp hi
  rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  · exact h.symm

theorem Oriented.pair [DecidableEq V] (ho : Oriented G e u v) :
    pair (G.left e) (G.right e) = pair u v := by
  rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact pair_comm _ _

theorem Oriented.unique (ho : Oriented G e u v) (hw : Oriented G e w v) : u = w := by
  rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases hw with ⟨rfl,h⟩|⟨rfl,h⟩
  · rfl
  · exact h
  · exact h
  · rfl

/-- The cut test ignores the marked count. -/
def BridgeCut (G : Bonds E V) (e : E) (a x u v : V) (N : Counts E) : Prop :=
  Joins G N (· = e) a u ∧ Joins G N (· = e) v x ∧ ¬ Joins G N (· = e) a v

/-- Test on the uncoloured support. The bond is understood to be
oriented from u to v. -/
def SupportBridge (G : Bonds E V) (e : E) (a x u v : V) (N : Counts E) : Prop :=
  0 < N e ∧ BridgeCut G e a x u v N

def OneBridge (G : Bonds E V) (e : E) (a x u v : V) (N : Counts E) : Prop :=
  N e = 1 ∧ BridgeCut G e a x u v N

theorem BridgeCut.separates (h : BridgeCut G e a x u v N) :
    ¬ Joins G N (· = e) a x := fun hp => h.2.2 (hp.trans h.2.1.symm)

theorem BridgeCut.ne (h : BridgeCut G e a x u v N) : v ≠ a := by
  rintro rfl
  exact h.2.2 (Joins.refl _ _ _ _)

theorem BridgeCut.congr {M : Counts E} (h : ∀ f, f ≠ e → N f = M f) :
    BridgeCut G e a x u v N ↔ BridgeCut G e a x u v M := by
  simp only [BridgeCut, joins_congr G N M (· = e) _ _ h]

theorem joins_off_empty (G : Bonds E V) (e : E) (N : Counts E) (a b : V) (he : N e = 0) :
    Joins G N (· = e) a b ↔ Joined G N a b := by
  constructor
  · exact fun h S hs => h S fun f hf _ => hs f hf (by simp)
  · intro h S hs
    apply h S
    rintro f hf _
    exact hs f hf fun h => by subst f; exact (ne_of_gt hf) he

/-- A path in a component avoiding v can avoid any bond incident to v.
The component may already have other excluded bonds. -/
theorem Oriented.off_of_not_joined (ho : Oriented G e u v) {I : E → Prop}
    (h : Joins G N I a x) (hn : ¬ Joins G N I a v) :
    Joins G N (· = e) a x := by
  let P := Joins G N I a
  have pc : ClosedFor G N I P := by
    intro f hf hi
    have hp := Joins.edge G N I f hf hi
    exact ⟨fun hz => hz.trans hp, fun hz => hz.trans hp.symm⟩
  intro S hs
  have aux (U : V → Prop) (hu : ClosedFor G N (· = e) U) (ha : U a) : U x := by
    have hc : ClosedFor G N I (fun z => P z ∧ U z) := by
      intro f hf hi
      have hp := pc f hf hi
      by_cases he : f = e
      · subst f
        have hl : ¬ P (G.left e) := by
          rcases ho with ⟨_,rfl⟩|⟨_,rfl⟩
          · exact fun h => hn (hp.mp h)
          · exact hn
        exact iff_of_false (fun hz => hl hz.1) (fun hz => hl (hp.mpr hz.1))
      · exact and_congr hp (hu f hf he)
    exact ((h _ hc).mp ⟨Joins.refl _ _ _ _,ha⟩).2
  exact ⟨aux S hs,fun hx => by_contra fun ha =>
    aux (fun z => ¬ S z) (fun f hf hi => not_congr (hs f hf hi)) ha hx⟩

/-- At most one oriented bridge enters a given destination. -/
theorem SupportBridge.unique (ho : Oriented G e u v) (hw : Oriented G f w v)
    (h : SupportBridge G e a x u v N) (h' : SupportBridge G f a x w v N) :
    e = f ∧ u = w := by
  have he : e = f := by
    by_contra hne
    have hu := hw.off_of_not_joined h.2.1 h.2.2.2
    exact h'.2.2.2 (hu.trans (ho.joins h.1 hne))
  subst f
  exact ⟨rfl,ho.unique hw⟩

variable [Fintype E] [DecidableEq V]

/-- The two-source connection also holds for a finite graph on the
full lattice vertex type. -/
theorem finite_source_joined (G : Bonds E V) (n : Counts E) (a x : V)
    (hn : G.boundary n = pair a x) : Joined G n a x := by
  have h : ∀ u ∉ ({a} : Finset V), site a u = 0 := by
    intro u hu
    simp only [site,if_neg (show u ≠ a from fun h => hu (Finset.mem_singleton.mpr h))]
  obtain ⟨u,hu,hj⟩ := component_hits_source G n (site a) {a} x h hn
  rw [Finset.mem_singleton.mp hu] at hj
  exact hj.symm

theorem BridgeCut.first_odd {n m : Counts E} (hn : G.boundary n = pair a x)
    (h : BridgeCut G e a x u v (n+m)) : oddCopies (n e) := by
  intro he
  have hp := finite_source_joined G (parityCounts n) a x
    ((boundary_parityCounts G n).trans hn)
  apply h.separates
  intro S hs
  apply hp S
  intro f hf _
  have ho : (n f : Fin 2) ≠ 0 := fun hz => by simp [parityCounts,hz] at hf
  have hn' : 0 < n f := Nat.pos_of_ne_zero fun hz => ho (by simp [hz])
  exact hs f (hn'.trans_le le_self_add) fun h => by subst f; exact ho he

theorem BridgeCut.second_even (ho : Oriented G e u v) {n m : Counts E} (hm : G.boundary m = 0)
    (h : BridgeCut G e a x u v (n+m)) : evenCopies (m e) := by
  by_contra he
  have he' : (m e : Fin 2) ≠ 0 := he
  have hq := erase_parity G m e
  rw [if_neg he',ho.pair,hm] at hq
  have hb : G.boundary (Function.update m e 0) = pair u v := by
    have h1 := congrArg (· + pair u v) hq
    simp only [zero_add,CurrentSwitch.add_cancel] at h1
    exact h1.symm
  have hp := finite_source_joined G _ _ _ hb
  apply h.2.2
  refine h.1.trans ?_
  intro S hs
  apply hp S
  intro f hf _
  have hne : f ≠ e := by rintro rfl; simp at hf
  rw [Function.update_of_ne hne] at hf
  exact hs f (hf.trans_le le_add_self) hne

theorem BridgeCut.first_visit (ho : Oriented G e u v) {n m : Counts E}
    (hn : G.boundary n = pair a x) (h : BridgeCut G e a x u v (n+m)) :
    Joined G n a v := by
  by_contra hv
  have hax := ho.off_of_not_joined (finite_source_joined G n a x hn) hv
  exact h.separates (hax.mono le_self_add)

end
end IsingCurrent
