import Ising4D.formal.CylinderTV

/-!
# Total variation on fully explored source components

Fix finitely many roots. An event may read both currents on all
bonds touching their components in the uncoloured sum, including
the absent boundary bonds. The event may depend on this data jointly.
No deterministic cutoff on counts or on the component size is imposed.
A fixed box suffices up to an exponentially small error at a fixed
summable temperature. Only after this choice is the volume enlarged.
-/

namespace IsingLattice.Cylinder

noncomputable section

open IsingCurrent CurrentSwitch MeasureTheory Filter
open scoped Topology ENNReal Classical

def Agrees (R : Finset Site) (p q : Counts Edge × Counts Edge) : Prop :=
  ∀ a ∈ R, ∀ e : Edge, (Joined latticeGraph (p.1+p.2) a (latticeGraph.left e) ∨
    Joined latticeGraph (p.1+p.2) a (latticeGraph.right e)) →
      p.1 e = q.1 e ∧ p.2 e = q.2 e

def ReadsComponents (R : Finset Site) (U : Set (Counts Edge × Counts Edge)) : Prop :=
  ∀ p q, Agrees R p q → (p ∈ U ↔ q ∈ U)

def escapes (R : Finset Site) (r : ℕ) : Set (Counts Edge × Counts Edge) :=
  ⋃ a ∈ R, hit a (↑(box r))ᶜ

theorem escapes_measurable (R : Finset Site) (r : ℕ) : MeasurableSet (escapes R r) :=
  MeasurableSet.biUnion R.countable_toSet fun a _ => hit_measurable a _

def extendCounts (H : Finset Edge) (k : Counts H) : Counts Edge :=
  fun e => if h : e ∈ H then k ⟨e,h⟩ else 0

def exploredTest (H : Finset Edge) (U : Set (Counts Edge × Counts Edge)) :
    Set (Counts H × Counts H) :=
  {q | (extendCounts H q.1,extendCounts H q.2) ∈ U}

theorem in_window_of_touch {r : ℕ} (e : Edge)
    (he : latticeGraph.left e ∈ box r ∨ latticeGraph.right e ∈ box r) :
    e ∈ window (box (r+1)) := by
  have hd : l1 (e.val.2-e.val.1) = 1 := (nearest _ _).mpr (Or.inl e.property)
  refine mem_window.mpr (mem_bonds.mpr ⟨?_,e.property⟩)
  rcases he with h|h
  · exact ⟨box_mono (Nat.le_succ _) h,Simon.neighbour_mem h hd⟩
  · exact ⟨Simon.neighbour_mem h (by rw [← neg_sub,l1_neg]; exact hd),box_mono (Nat.le_succ _) h⟩

theorem componentTest_eq {R : Finset Site} {U : Set (Counts Edge × Counts Edge)}
    (h : ReadsComponents R U) (r : ℕ) {p : Counts Edge × Counts Edge} (hp : p ∉ escapes R r) :
    p ∈ U ↔ p ∈ pairCylinder (window (box (r+1))) (exploredTest (window (box (r+1))) U) := by
  let H := window (box (r+1))
  let q := (extendCounts H (H.restrict p.1),extendCounts H (H.restrict p.2))
  refine h p q ?_
  intro a ha e he
  have hi (z : Site) (hz : Joined latticeGraph (p.1+p.2) a z) : z ∈ box r := by
    by_contra hn
    exact hp (Set.mem_iUnion₂.mpr ⟨a,ha,z,hn,hz⟩)
  have hm : e ∈ H := in_window_of_touch e (he.imp (hi _) (hi _))
  simp only [q,extendCounts,dif_pos hm]
  exact ⟨rfl,rfl⟩

theorem componentTest_error {R : Finset Site} {U : Set (Counts Edge × Counts Edge)}
    (h : ReadsComponents R U) (r : ℕ) (μ : Measure (Counts Edge × Counts Edge))
    [IsFiniteMeasure μ] :
    |μ.real U - μ.real (pairCylinder (window (box (r+1)))
        (exploredTest (window (box (r+1))) U))| ≤ μ.real (escapes R r) := by
  let H := window (box (r+1))
  let V := pairCylinder H (exploredTest H U)
  have h₁ : U ⊆ V ∪ escapes R r := fun _ hp =>
    or_iff_not_imp_right.mpr fun hn => (componentTest_eq h r hn).mp hp
  have h₂ : V ⊆ U ∪ escapes R r := fun _ hp =>
    or_iff_not_imp_right.mpr fun hn => (componentTest_eq h r hn).mpr hp
  rw [abs_sub_le_iff,sub_le_iff_le_add',sub_le_iff_le_add']
  exact ⟨(measureReal_mono h₁).trans (measureReal_union_le _ _),
    (measureReal_mono h₂).trans (measureReal_union_le _ _)⟩

variable {β : ℝ} {A : Bits Site} {P : Finset Site}

theorem escapes_small (hβ : 0 ≤ β) (hs : Summable (G β)) (hA : Supported A P)
    (B : Bits Site) (R : Finset Site) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, ((measure β A).prod (measure β B)).real (escapes R r) < ε ∧
      ∀ S, (padded β A B S).real (escapes R r) < ε := by
  choose p C hp hc ht using fun a => finite_escape_exponential hβ hs hA a
  let M := fun (a : Site) (r : ℕ) => Real.exp (-p a * r) * C a
  have h (a : Site) : Tendsto (M a) atTop (𝓝 0) := by
    simpa only [zero_mul] using ((Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos (hp a))
        (tendsto_natCast_atTop_atTop (R := ℝ)))).mul_const (C a))
  have htend := tendsto_finset_sum (f := M) R (fun a _ => h a)
  simp only [Finset.sum_const_zero] at htend
  filter_upwards [htend.eventually_lt_const hε] with r hr
  constructor
  · refine (measureReal_biUnion_finset_le R _).trans_lt
      ((Finset.sum_le_sum fun a _ => ?_).trans_lt hr)
    have he := measure_hit_le hβ A B a (↑(box r))ᶜ (fun S => ht a S B r)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (hc a).le))
  · intro S
    refine (measureReal_biUnion_finset_le R _).trans_lt
      ((Finset.sum_le_sum fun a _ => ?_).trans_lt hr)
    rw [padded_hit hβ]
    exact ht a S B r

/-- Uniform over joint events determined by the explored data.
The root list, source masks and temperature remain fixed. -/
theorem component_tv (hβ : 0 ≤ β) (hs : Summable (G β)) (hA : Supported A P)
    (B : Bits Site) (R : Finset Site) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ S in atTop, ∀ U, ReadsComponents R U →
      |(padded β A B S).real U - ((measure β A).prod (measure β B)).real U| < ε := by
  have he : 0 < ε / 3 := by positivity
  obtain ⟨r,hr,hr'⟩ := (escapes_small hβ hs hA B R he).exists
  let H := window (box (r+1))
  filter_upwards [cylinder_tv hβ H A B he] with S hS
  intro U hu
  let μ := padded β A B S
  let ν := (measure β A).prod (measure β B)
  let V := pairCylinder H (exploredTest H U)
  letI : IsFiniteMeasure μ := padded_finite hβ A B S
  have h₁ : |μ.real U - μ.real V| < ε/3 := (componentTest_error hu r μ).trans_lt (hr' S)
  have h₂ : |μ.real V - ν.real V| < ε/3 := hS _
  have h₃ : |ν.real V - ν.real U| < ε/3 := by
    rw [abs_sub_comm]
    exact (componentTest_error hu r ν).trans_lt hr
  refine (abs_sub_le _ (μ.real V) _).trans_lt ?_
  exact (add_lt_add h₁ ((abs_sub_le _ (ν.real V) _).trans_lt
    (add_lt_add h₂ h₃))).trans_eq (by ring)

theorem component_tendsto (hβ : 0 ≤ β) (hs : Summable (G β)) (hA : Supported A P)
    (B : Bits Site) {R : Finset Site} {U : Set (Counts Edge × Counts Edge)}
    (hu : ReadsComponents R U) :
    Tendsto (fun S => (padded β A B S).real U) atTop
      (𝓝 (((measure β A).prod (measure β B)).real U)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [component_tv hβ hs hA B R hε] with S hS
  rw [Real.dist_eq]
  exact hS _ hu

end
end IsingLattice.Cylinder
