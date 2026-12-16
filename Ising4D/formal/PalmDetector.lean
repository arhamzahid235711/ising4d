import Ising4D.formal.PalmArms

/-!
# From single-arm separated counts to arbitrary joint Palm tests

The inner detector uses only bonds in an inner box. The outer
detector uses only bonds not wholly inside a larger box. A true
member cannot be missed by the outer detector. Every false positive
gives a path in the complement of the root component.
-/

namespace IsingLattice.Cylinder

open IsingCurrent CurrentSwitch Finset Filter
open scoped Classical Topology
noncomputable section

variable {β : ℝ} {E V : Type*} {D : Finset Site}

def visible (I : E → Prop) (n : Counts E) : Counts E := fun e => if I e then n e else 0

theorem visible_add (I : E → Prop) (n m : Counts E) :
    visible I n + visible I m = visible I (n+m) := by
  funext e
  by_cases he : I e <;> simp [visible,he]

theorem visible_join (G : Bonds E V) (N : Counts E) (I : E → Prop) (a b : V) :
    Joined G (visible I N) a b ↔ Joins G N (fun e => ¬ I e) a b := by
  constructor
  · intro h S hs
    refine h S fun e he hi => hs e ?_ ?_
    · by_cases hp : I e
      · simpa [visible,hp] using he
      · simp [visible,hp] at he
    · exact fun hp => by simp [visible,hp] at he
  · intro h S hs
    exact h S fun e he hi => hs e (by simpa [visible,not_not.mp hi] using he) (by simp)

theorem visible_join_full (G : Bonds E V) (N : Counts E) (I : E → Prop) {a b : V}
    (h : Joined G (visible I N) a b) : Joined G N a b := by
  apply h.mono
  intro e
  by_cases hi : I e <;> simp [visible,hi]

/-- Reaching any vertex of a set only needs edges that are not
wholly inside the set. This includes the trivial path. -/
theorem visible_reach (G : Bonds E V) (N : Counts E) (I : E → Prop) (C : Set V)
    (hi : ∀ e, ¬ I e → G.left e ∈ C ∧ G.right e ∈ C)
    {o z : V} (ho : o ∈ C) (hz : Joined G N o z) :
    ∃ q ∈ C, Joined G (visible I N) z q := by
  let F (x : V) := ∃ q ∈ C, Joined G (visible I N) x q
  have hC (x : V) (h : x ∈ C) : F x := ⟨x,h,Joins.refl _ _ _ _⟩
  have hc : ClosedFor G N (fun _ => False) F := by
    intro e he _
    by_cases hp : I e
    · have hj := Joins.edge G (visible I N) (fun _ => False) e
        (by simpa [visible,hp] using he) (by simp)
      exact ⟨fun ⟨q,hq,hj'⟩ => ⟨q,hq,hj.symm.trans hj'⟩,
             fun ⟨q,hq,hj'⟩ => ⟨q,hq,hj.trans hj'⟩⟩
    · exact iff_of_true (hC _ (hi e hp).1) (hC _ (hi e hp).2)
  exact (hz F hc).mp (hC o ho)

/-- Positive edges of a component disjoint from the root never
encounter a vertex of the root component. -/
theorem joined_away (G : Bonds E V) (N : Counts E) {o z q : V}
    (hn : ¬ Joined G N o z) (hj : Joined G N z q) :
    Joins G N (fun e => Joined G N o (G.left e) ∨ Joined G N o (G.right e)) z q := by
  unfold Joined at hj
  rw [joins_iff_path] at hj ⊢
  induction hj with
  | refl => exact .refl
  | @tail x y p hp ih =>
    have hx : ¬ Joined G N o x := fun h => hn (h.trans ((joins_iff_path _ _ _ _ _).mpr p).symm)
    obtain ⟨e,he,_,hxy⟩ := hp
    have ht := Joins.edge G N (fun _ => False) e he (by simp)
    refine ih.tail ⟨e,he,?_,hxy⟩
    rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact fun h => hx (h.elim id (fun h => h.trans ht.symm))
    · exact fun h => hx (h.elim (fun h => h.trans ht) id)

abbrev ObservedCounts (D : Finset Site) := Counts (window D)

def inside (D B : Finset Site) (e : window D) : Prop := e.val ∈ window B

def outside (D C : Finset Site) (e : window D) : Prop := e.val ∉ window C

def innerData (D B : Finset Site) (p : Arm (window D)) : ObservedCounts D :=
  visible (inside D B) p.2

def outerData (D C : Finset Site) (p : Arm (window D)) : ObservedCounts D :=
  visible (outside D C) p.2

def innerSet (D A : Finset Site) (p : ObservedCounts D × ObservedCounts D) : Finset Site :=
  A.filter fun z => Joined (windowGraph (window D)) (p.1+p.2) 0 z

def outerSet (D C R : Finset Site) (p : ObservedCounts D × ObservedCounts D) : Finset Site :=
  R.filter fun z => ∃ q ∈ C, Joined (windowGraph (window D)) (p.1+p.2) z q

def innerMiss (D A B : Finset Site) (p : Arms D) : Prop :=
  ∃ z ∈ A, Joined (windowGraph (window D)) (p.1.2+p.2.2) 0 z ∧
    ¬ Joins (windowGraph (window D)) (p.1.2+p.2.2) (fun e => ¬ inside D B e) 0 z

def outerExtra (D C R : Finset Site) (p : Arms D) : Prop :=
  ∃ z ∈ R, ¬ Joined (windowGraph (window D)) (p.1.2+p.2.2) 0 z ∧
    ∃ q ∈ C, Joined (windowGraph (window D)) (p.1.2+p.2.2) z q

theorem inner_correct (D A B : Finset Site) (p : Arms D) (h : ¬ innerMiss D A B p) :
    A ∩ armComponent D 0 p = innerSet D A (innerData D B p.1,innerData D B p.2) := by
  ext z
  have he : z ∈ armComponent D 0 p ↔ Joined (windowGraph (window D)) (p.1.2+p.2.2) 0 z := by
    rw [← mem_coe,armComponent_coe,mem_cluster]
  simp only [mem_inter,he,innerSet,mem_filter,innerData,visible_add]
  constructor
  · rintro ⟨hz,hj⟩
    exact ⟨hz,(visible_join _ _ _ _ _).mpr (by
      by_contra hn
      exact h ⟨z,hz,hj,hn⟩)⟩
  · exact fun ⟨hz,hj⟩ => ⟨hz,visible_join_full _ _ _ hj⟩

theorem outer_correct (D C R : Finset Site) (hC : 0 ∈ C) (p : Arms D)
    (h : ¬ outerExtra D C R p) :
    R ∩ armComponent D 0 p = outerSet D C R (outerData D C p.1,outerData D C p.2) := by
  ext z
  have he : z ∈ armComponent D 0 p ↔ Joined (windowGraph (window D)) (p.1.2+p.2.2) 0 z := by
    rw [← mem_coe,armComponent_coe,mem_cluster]
  simp only [mem_inter,he,outerSet,mem_filter,outerData,visible_add]
  constructor
  · rintro ⟨hz,hj⟩
    exact ⟨hz,visible_reach _ _ _ C
      (fun e he => (mem_bonds.mp (mem_window.mp (not_not.mp he))).1) hC hj⟩
  · rintro ⟨hz,q,hq,hj⟩
    exact ⟨hz,by
      by_contra hn
      exact h ⟨z,hz,hn,q,hq,visible_join_full _ _ _ hj⟩⟩

theorem outerExtra_away (D C R : Finset Site) (p : Arms D) (h : outerExtra D C R p) :
    let G := windowGraph (window D)
    let N := p.1.2 + p.2.2
    ∃ z ∈ R, z ∉ armComponent D 0 p ∧ ∃ q ∈ C,
      Joins G N (fun e => G.left e ∈ armComponent D 0 p ∨ G.right e ∈ armComponent D 0 p) z q := by
  obtain ⟨z,hz,hn,q,hq,hj⟩ := h
  dsimp only
  simp only [← mem_coe (s := armComponent D 0 p),armComponent_coe,mem_cluster]
  exact ⟨z,hz,hn,q,hq,joined_away _ _ hn hj⟩

variable {δ ε η : ℝ}

/-- The error δ controls an arbitrary bounded test of both
observations on a *single* weighted current. The terminal labels
are integrated out before testing. -/
def ArmTV (hβ : 0 ≤ β) (hs : Summable (G β)) (D B C : Finset Site) (δ : ℝ) : Prop :=
  (armWeights hβ hs 0 (window D)).Split (innerData D B) (outerData D C) δ

theorem split_observed (hβ : 0 ≤ β) (hs : Summable (G β)) (D A B C R : Finset Site)
    (hC : 0 ∈ C) (hm : ArmTV hβ hs D B C δ)
    (hi : (armsWeights hβ hs 0 D).failure (innerMiss D A B) ≤ ε)
    (ho : (armsWeights hβ hs 0 D).failure (outerExtra D C R) ≤ η) :
    (armsWeights hβ hs 0 D).Split (fun p => A ∩ armComponent D 0 p)
      (fun p => R ∩ armComponent D 0 p) ((δ+δ)+4*(ε+η)) := by
  unfold ArmTV at hm
  have hl := (hm.prod hm).map (innerSet D A) (outerSet D C R)
  exact hl.replace _ _ (inner_correct D A B) (outer_correct D C R hC) hi ho

/-- No uniformity in the temperature or the macroscopic test region is
needed to take the volume limit. A quantitative application must
provide all three right-hand sides at the actual scales. -/
theorem split_component (hβ : 0 ≤ β) (hs : Summable (G β)) (A B C R : Finset Site)
    (hC : 0 ∈ C)
    (hm : ∀ᶠ D : Finset Site in atTop, ArmTV hβ hs D B C δ)
    (hi : ∀ᶠ D : Finset Site in atTop,
      (armsWeights hβ hs 0 D).failure (innerMiss D A B) ≤ ε)
    (ho : ∀ᶠ D : Finset Site in atTop,
      (armsWeights hβ hs 0 D).failure (outerExtra D C R) ≤ η) :
    (palmWeights hβ hs 0).Split (fun K => A ∩ K)
      (fun K => R ∩ K) ((δ+δ)+4*(ε+η)) := by
  apply PalmWeights.split_limit (armsWeights hβ hs 0) (fun D => armComponent D 0)
    (armComponent_eventual hβ hs 0)
  filter_upwards [hm, hi, ho] with D hd he hf
  exact split_observed hβ hs D A B C R hC hd he hf

/-- The total error has four single-arm terms. Each of the two
detector failures on one pair costs a factor eight after comparing
the joint and independent tests for both pairs. -/
theorem countTV_detectors (hβ : 0 ≤ β) (hs : Summable (G β)) (L l m r U : ℕ)
    (hm : ∀ᶠ D : Finset Site in atTop, ArmTV hβ hs D (box l) (box m) δ)
    (hi : ∀ᶠ D : Finset Site in atTop,
      (armsWeights hβ hs 0 D).failure (innerMiss D (box L) (box l)) ≤ ε)
    (ho : ∀ᶠ D : Finset Site in atTop,
      (armsWeights hβ hs 0 D).failure (outerExtra D (box m) (radialBand r U)) ≤ η) :
    PalmEstimate.CountTV β L r U (4*δ + 8*(ε+η)) := by
  have hC : (0:Site) ∈ box m := by simp [mem_box]
  have h := countTV_of_palmSplit hβ hs L r U
    (split_component hβ hs _ _ _ _ hC hm hi ho)
  convert h using 1
  ring

end
end IsingLattice.Cylinder
