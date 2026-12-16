import Ising4D.formal.Detector
import Ising4D.formal.ShortPath

/-!
# Neutral crossings reduced to two-point functions

The low-occupancy terms of Neutral are bounded here without assumptions
on the length of a trail. A source path has to hit a visible sphere
before it can use forbidden edges. We charge a path to that sphere by
its number of distinct vertices in the local window. The final bound
contains only the two-point functions at the actual couplings and at
two specified reductions of those couplings.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset
open scoped Classical

variable {E V : Type*}

/-- Every edge touching the inside of the sphere and staying within it
is usable by the local test. Heights can change by at most one per bond. -/
structure VisibleSphere (G : Bonds E V) (I : E → Prop) (d : V → ℕ)
    (R : ℕ) (a y : V) : Prop where
  height : Detector.Height G d
  visible : ∀ e, ¬ Detector.above G d R e → ¬ I e
  inside : d a ≤ R
  outside : R ≤ d y

theorem visible_path (G : Bonds E V) (N : Counts E) (I : E → Prop) (d : V → ℕ)
    (R : ℕ) (a y : V) (hv : VisibleSphere G I d R a y) (hj : Joined G N a y) :
    ∃ z, d z = R ∧ Joins G N I a z := by
  obtain ⟨z, hz, hp⟩ := Detector.hit_upper G d hv.height N _ a y R hv.inside hv.outside hj
  exact ⟨z, hz, hp.relax fun e he => Or.inr (not_not.mp fun h => hv.visible e h he)⟩

theorem visible_window_path (G : Bonds E V) (N : Counts E) (I : E → Prop) (d : V → ℕ)
    (R : ℕ) (a y : V) (U : Finset V) (r : ℝ) (hv : VisibleSphere G I d R a y)
    (hj : Joined G N a y) (hc : windowCount U (localCluster G N I a) ≤ r) :
    ∃ z, d z = R ∧ WindowPath G N U r a z := by
  obtain ⟨z, hz, hp⟩ := visible_path G N I d R a y hv hj
  exact ⟨z, hz, _, Joins.refl _ _ _ _, hp, hc,
    (joins_within_localCluster G N I a z hp).relax fun _ he => Or.inr he⟩

/-- A low-occupancy path reaching a height beyond R already visits the
height R with the same occupancy budget. -/
theorem window_path_to_level (G : Bonds E V) (N : Counts E) (d : V → ℕ)
    (R : ℕ) (a y : V) (U : Finset V) (r : ℝ) (hd : Detector.Height G d)
    (ha : d a ≤ R) (hy : R ≤ d y) (hc : WindowPath G N U r a y) :
    ∃ z, d z = R ∧ WindowPath G N U r a z := by
  obtain ⟨S, has, _, hb, hp⟩ := hc
  obtain ⟨z, hz, hj⟩ := Detector.hit_upper G d hd N _ a y R ha hy hp
  have hj' : Joins G N (incident G Sᶜ) a z := hj.relax fun _ he => Or.inl he
  have hzs : z ∈ S := not_not.mp (joins_off G N Sᶜ a z (not_not.mpr has) hj')
  exact ⟨z, hz, S, has, hzs, hb, hj'⟩

/-- Some short path from a reaches at least the indicated height. -/
def ReachesHeight (G : Bonds E V) (N : Counts E) (U : Finset V) (r : ℝ)
    (a : V) (d : V → ℕ) (R : ℕ) : Prop :=
  ∃ y, R ≤ d y ∧ WindowPath G N U r a y

variable [Fintype V]

def heightLevel (d : V → ℕ) (R : ℕ) : Finset V :=
  univ.filter (fun z => d z = R)

def heightBand (d : V → ℕ) (m M : ℕ) : Finset V :=
  univ.filter (fun z => m ≤ d z ∧ d z ≤ M)

variable [Fintype E] [DecidableEq V]

/-- Finite counterpart of the initial excursion estimate in detnear.
d can be distance from the centre, even when a is displaced. -/
theorem terminal_short_to_level (G : Bonds E V) (J L : E → ℝ) (S : Set V) (U : Finset V)
    (s r : ℝ) (a : V) (d : V → ℕ) (R : ℕ) (h : V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hL : J ≤ L) (hs : 0 ≤ s) (hh : ∀ y, 0 ≤ h y)
    (hd : Detector.Height G d) (ha : d a ≤ R) :
    terminalObserve G J S a h (fun _ n =>
      if ReachesHeight G n U r a d R then 1 else 0) ≤
      Real.exp (s*r) * ∑ z ∈ heightLevel d R,
        correlation G (soften J (windowCost G U s)) (pair a z) * terminalRow G L ∅ z h := by
  apply terminal_short_path G J L S U (heightLevel d R) s r a h
    (fun _ n => ReachesHeight G n U r a d R) hJ hL hs hh
  intro _ n _ hc
  obtain ⟨y, hy, hp⟩ := hc
  obtain ⟨z, hz, hj⟩ := window_path_to_level G n d R a y U r hd ha hy hp
  exact ⟨z, by simp [heightLevel,hz], hj⟩

/-- The first leg is softened in U and the continuation uses J. -/
def shortExitPrice (G : Bonds E V) (J : E → ℝ) (U : Finset V) (s r : ℝ)
    (d : V → ℕ) (R : ℕ) (a y : V) : ℝ :=
  ∑ z ∈ heightLevel d R, Real.exp (s*r) *
    correlation G (soften J (windowCost G U s)) (pair a z) * correlation G J (pair z y)

theorem smallWindowMass_le (G : Bonds E V) (J : E → ℝ) (I : E → Prop)
    (U : Finset V) (s r : ℝ) (d : V → ℕ) (R : ℕ) (a y : V)
    (hJ : ∀ e, 0 ≤ J e) (hs : 0 ≤ s) (hv : VisibleSphere G I d R a y) :
    smallWindowMass G J I U r a y a ≤ shortExitPrice G J U s r d R a y := by
  apply short_path_cover G J U (heightLevel d R) s r a y
    (fun n => windowCount U (localCluster G n I a) < r) hJ hs
  intro n hn hc
  obtain ⟨z, hz, hj⟩ := visible_window_path G n I d R a y U r hv
    (source_joined G n a y hn) (le_of_lt hc)
  exact ⟨z, by simp [heightLevel,hz], hj⟩

/-- This includes both orders of the arms. The visibility hypotheses use
all w in W for the inner deficit and only w in Q for the outer deficit. -/
theorem neutral_cost (G : Bonds E V) (J K : E → ℝ) (I : E → Prop)
    (a x b y : V) (P Q U W : Finset V) (s t α β : ℝ)
    (d : V → V → ℕ) (r R : ℕ)
    (hs : 0 < s) (ht : 0 < t) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e) (hJK : ∀ e, ¬I e → J e = K e)
    (hu : ∀ z ∈ P, ∀ w ∈ W, VisibleSphere G I (d z) r z w)
    (hw : ∀ z ∈ P, ∀ w ∈ Q, VisibleSphere G I (d w) R w z) :
    pairW G J K (pair a x) (pair b y) (neutralCount G I (MeetsBoth P Q) a x b y) ≤
      correlation G J (pair a x) * correlation G K (pair b y) *
      ((∑ z ∈ U, ∑ w ∈ W, correlation G J (pair z w) * correlation G K (pair z w)) / (s*t) +
       (∑ z ∈ P, ∑ w ∈ W, shortExitPrice G J U α s (d z) r z w *
          correlation G K (pair z w)) / t +
       (∑ z ∈ P, ∑ w ∈ Q, shortExitPrice G J W β t (d w) R w z *
          correlation G K (pair z w))) := by
  apply (neutral_crossing_bound G J K I a x b y P Q U W s t hs ht hJ hK hJK).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (correlation_nonneg G J _ hJ)
    (correlation_nonneg G K _ hK))
  refine add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ ht.le)) ?_
  · exact sum_le_sum fun z hz => sum_le_sum fun w hw' =>
      mul_le_mul_of_nonneg_right (smallWindowMass_le G J I U α s (d z) r z w hJ hα
        (hu z hz w hw')) (correlation_nonneg G K _ hK)
  · apply sum_le_sum
    intro z hz
    apply sum_le_sum
    intro w hw'
    apply mul_le_mul_of_nonneg_right _ (correlation_nonneg G K _ hK)
    simpa only [smallWindowMass, pair_comm w z] using
      smallWindowMass_le G J I W β t (d w) R w z hJ hβ (hw z hz w hw')


/-- Metric information used to place the two local spheres. In the box
model r measures distance from zero and d distance from any centre. -/
structure RadialHeights (G : Bonds E V) (r : V → ℕ) (d : V → V → ℕ) : Prop where
  height : ∀ z, Detector.Height G (d z)
  centre : ∀ z, d z z = 0
  change : ∀ z v, r z ≤ r v + d z v ∧ r v ≤ r z + d z v

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem visible_in_belt (G : Bonds E V) (r : V → ℕ) (d : V → V → ℕ)
    (m M R : ℕ) (z w : V) (hd : RadialHeights G r d)
    (hi : m + R ≤ r z) (ho : r z + R ≤ M)
    (hfar : r z + R ≤ r w ∨ r w + R ≤ r z) :
    VisibleSphere G (Detector.belt G r m M) (d z) R z w := by
  refine ⟨hd.height _, ?_, by simp [hd.centre], ?_⟩
  · intro e he
    have hl := hd.change z (G.left e)
    have hr := hd.change z (G.right e)
    unfold Detector.above at he
    unfold Detector.belt Detector.above Detector.below
    omega
  · have hc := hd.change z w
    omega

omit [Fintype E] [DecidableEq V] in
/-- Every exit mark at scale m/2 has an entire collar of radius m/4
on which couplings are softened. The opposite source may be anywhere in
the outer window. -/
theorem inner_exit_geometry (G : Bonds E V) (r : V → ℕ) (d : V → V → ℕ)
    (m M : ℕ) (z w : V) (hd : RadialHeights G r d) (hgap : 32*m ≤ M)
    (hz : z ∈ heightLevel r (2*m)) (hw : w ∈ heightBand r ((M+3)/4) M) :
    VisibleSphere G (Detector.belt G r m M) (d z) (m/2) z w ∧
      ∀ u ∈ heightLevel (d z) (m/2), ∀ v, d u v ≤ m/4 → v ∈ heightBand r m (4*m) := by
  simp only [heightLevel, heightBand, mem_filter, mem_univ, true_and] at hz hw ⊢
  constructor
  · apply visible_in_belt G r d m M (m/2) z w hd <;> omega
  · intro u hu v hv
    have hx := hd.change z u
    have hy := hd.change u v
    omega

omit [Fintype E] [DecidableEq V] in
/-- For an outer deficit, start at the exact level floor(M/2).
The ball of radius floor(M/16) about each exit mark lies inside the
outer softening window even when M is odd. -/
theorem outer_exit_geometry (G : Bonds E V) (r : V → ℕ) (d : V → V → ℕ)
    (m M : ℕ) (z w : V) (hd : RadialHeights G r d) (hm : 1 ≤ m) (hgap : 32*m ≤ M)
    (hz : z ∈ heightLevel r (2*m)) (hw : w ∈ heightLevel r (M/2)) :
    VisibleSphere G (Detector.belt G r m M) (d w) (M/8) w z ∧
      ∀ u ∈ heightLevel (d w) (M/8), ∀ v, d u v ≤ M/16 →
        v ∈ heightBand r ((M+3)/4) M := by
  simp only [heightLevel, heightBand, mem_filter, mem_univ, true_and] at hz hw ⊢
  constructor
  · apply visible_in_belt G r d m M (M/8) w z hd <;> omega
  · intro u hu v hv
    have hx := hd.change w u
    have hy := hd.change u v
    omega

/-- The finite two-point reduction at the actual radii in Lemma
(neutral). For an inner deficit the sum is over the whole outer window,
with division by t. No factor of t is available for the outer deficit. -/
theorem neutral_radial_cost (G : Bonds E V) (J K : E → ℝ) (r : V → ℕ) (d : V → V → ℕ)
    (m M : ℕ) (a x b y : V) (s t α β : ℝ)
    (hd : RadialHeights G r d) (hm : 1 ≤ m) (hgap : 32*m ≤ M)
    (hs : 0 < s) (ht : 0 < t) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e)
    (hJK : ∀ e, ¬Detector.belt G r m M e → J e = K e) :
    let P := heightLevel r (2*m)
    let Q := heightLevel r (M/2)
    let U := heightBand r m (4*m)
    let W := heightBand r ((M+3)/4) M
    pairW G J K (pair a x) (pair b y)
      (neutralCount G (Detector.belt G r m M) (MeetsBoth P Q) a x b y) ≤
      correlation G J (pair a x) * correlation G K (pair b y) *
      ((∑ z ∈ U, ∑ w ∈ W, correlation G J (pair z w) * correlation G K (pair z w)) / (s*t) +
       (∑ z ∈ P, ∑ w ∈ W, shortExitPrice G J U α s (d z) (m/2) z w *
          correlation G K (pair z w)) / t +
       (∑ z ∈ P, ∑ w ∈ Q, shortExitPrice G J W β t (d w) (M/8) w z *
          correlation G K (pair z w))) :=
  neutral_cost G J K (Detector.belt G r m M) a x b y _ _ _ _ s t α β d (m/2) (M/8)
    hs ht hα hβ hJ hK hJK
    (fun z hz w hw => (inner_exit_geometry G r d m M z w hd hgap hz hw).1)
    (fun z hz w hw => (outer_exit_geometry G r d m M z w hd hm hgap hz hw).1)

end
end IsingCurrent
