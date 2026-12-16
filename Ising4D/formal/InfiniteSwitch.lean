import Ising4D.formal.ReadPaths

/-!
# Tested path switching on the full free lattice

First hold the uncoloured total and the first counts on I fixed.
Force the toggled path to use only a finite set of bonds outside I.
A cylinder of the held data together with that event is still local.
Pass to the free limit, enlarge the path window, and use uniqueness
of the finite-dimensional distributions of the held data. No source
normalisation, positive correlation or summability is required.
-/

namespace IsingLattice.Cylinder

open CurrentSwitch IsingCurrent MeasureTheory Filter
open scoped Classical Topology ENNReal
noncomputable section

namespace Tested

abbrev Config := Counts Edge × Counts Edge
abbrev Data := Edge → ℕ × ℕ

def record (I : Edge → Prop) (N n : Counts Edge) : Data :=
  fun e => (N e, if I e then n e else 0)

def view (I : Edge → Prop) (p : Config) : Data :=
  record I (p.1+p.2) p.1

def path (T : Edge → Prop) (a b : Site) : Set Config :=
  {p | Joins latticeGraph (p.1+p.2) T a b}

theorem measurable_view (I : Edge → Prop) : Measurable (view I) := by
  refine measurable_pi_lambda _ fun e => ?_
  have h₁ : Measurable (fun p : Config => p.1 e) := (measurable_pi_apply e).comp measurable_fst
  have h₂ : Measurable (fun p : Config => p.2 e) := (measurable_pi_apply e).comp measurable_snd
  refine (h₁.add h₂).prodMk ?_
  by_cases hi : I e
  · simpa only [if_pos hi] using h₁
  · simpa only [if_neg hi] using (measurable_const : Measurable (fun _ : Config => (0:ℕ)))

variable {β : ℝ} {I T : Edge → Prop}

theorem padded_record (S : Finset Site) (I : Edge → Prop)
    (N n n' : Counts (bonds S))
    (he : ∀ e, I (label S e) → n e = n' e) :
    record I (pad (label S) N) (pad (label S) n) =
      record I (pad (label S) N) (pad (label S) n') := by
  ext e
  · rfl
  by_cases h : e ∈ Set.range (label S)
  · obtain ⟨f,rfl⟩ := h
    by_cases h' : I (label S f)
    · simp only [record,if_pos h',pad_image,he f h']
    · simp [record,h']
  · simp [record,pad_out _ _ _ h]

/-- T is the forbidden set for the path. It may be larger than I. -/
theorem padded_switch (hβ : 0 ≤ β) (S : Finset Site) (A B : Bits Site) (a b : Site)
    (hi : ∀ e, I e → T e) (U : Set Data) :
    padded β A B S (view I ⁻¹' U ∩ path T a b) =
      padded β (A + pair a b) (B + pair a b) S (view I ⁻¹' U ∩ path T a b) := by
  let F := fun N n : Counts (bonds S) =>
    if record I (pad (label S) N) (pad (label S) n) ∈ U then (1:ℝ) else 0
  let P := fun N => Joins (graph S) N (fun e => T (label S e)) a b
  have hf (N n n' : Counts (bonds S)) (he : ∀ e, T (label S e) → n e = n' e) :
      F N n = F N n' := by
    unfold F
    rw [padded_record S I N n n' (fun e h => he e (hi _ h))]
  have hb (N n) : |F N n| ≤ 1 := by unfold F; split <;> simp
  have hh :
      (fun n m => @ite ℝ (padPair S n m ∈ view I ⁻¹' U ∩ path T a b) (Classical.propDecidable _) 1 0) =
        onTotal P (fun n m => F (n+m) n) := by
    funext n m
    simp only [Set.mem_inter_iff,Set.mem_preimage,view,path,Set.mem_setOf,padPair,
      ← pad_add,joins_padded,onTotal,F,P]
    split_ifs <;> simp_all only [and_self,not_true_eq_false] <;> tauto
  rw [padded_apply hβ,padded_apply hβ]
  rw [hh]
  exact congrArg ENNReal.ofReal (path_switch (graph S) _ _ _ A B a b F
    (fun _ _ => rfl) hf hb)

/-- An event determined by the counts of the two currents on H. -/
def Local (H : Finset Edge) (V : Set Config) : Prop :=
  ∀ p q : Config, (∀ e ∈ H, p.1 e = q.1 e ∧ p.2 e = q.2 e) → p ∈ V → q ∈ V

theorem local_cylinder {H : Finset Edge} {V : Set Config} (hv : Local H V) :
    ∃ W, V = pairCylinder H W := by
  let f (p : Config) : Counts H × Counts H := (H.restrict p.1,H.restrict p.2)
  refine ⟨f '' V,Set.ext fun p => ⟨fun h => ⟨p,h,rfl⟩,?_⟩⟩
  rintro ⟨q,hq,he⟩
  change f q = f p at he
  exact hv q p (fun e h =>
    ⟨congrFun (congrArg Prod.fst he) ⟨e,h⟩,congrFun (congrArg Prod.snd he) ⟨e,h⟩⟩) hq

theorem local_limit (hβ : 0 ≤ β) (A B : Bits Site) {H : Finset Edge} {V : Set Config}
    (hv : Local H V) :
    Tendsto (fun S => padded β A B S V) atTop (𝓝 (((measure β A).prod (measure β B)) V)) := by
  obtain ⟨W,rfl⟩ := local_cylinder hv
  have ht := ENNReal.tendsto_ofReal (finitePair_tendsto hβ H A B
    (fun n m => if (n,m) ∈ W then 1 else 0) (fun n m => indicator_bound W (n,m)))
  rw [measure_pairCylinder hβ]
  exact ht.congr fun S => by rw [padded_apply hβ]; rfl

def forbid (I : Edge → Prop) (D : Finset Edge) : Edge → Prop :=
  fun e => I e ∨ e ∉ D

theorem local_event (D H : Finset Edge) (I : Edge → Prop) (a b : Site)
    (W : Set (H → ℕ × ℕ)) :
    Local (H ∪ D) (view I ⁻¹' (H.restrict ⁻¹' W) ∩ path (forbid I D) a b) := by
  intro p q he h
  have hv : H.restrict (view I p) = H.restrict (view I q) := by
    funext e
    obtain ⟨h₁,h₂⟩ := he e (Finset.mem_union_left _ e.property)
    simp only [Finset.restrict,view,record,Pi.add_apply,h₁,h₂]
  refine ⟨?_,?_⟩
  · change H.restrict (view I q) ∈ W
    rw [← hv]
    exact h.1
  intro U hu
  refine h.2 U fun e hp hi => hu e ?_ hi
  obtain ⟨h₁,h₂⟩ := he e (Finset.mem_union_right _ (not_not.mp fun hd => hi (Or.inr hd)))
  simpa only [Pi.add_apply,h₁,h₂] using hp

theorem finite_window (hβ : 0 ≤ β) (A B : Bits Site) (a b : Site) (I : Edge → Prop)
    (D H : Finset Edge) (W : Set (H → ℕ × ℕ)) :
    ((measure β A).prod (measure β B))
      (view I ⁻¹' (H.restrict ⁻¹' W) ∩ path (forbid I D) a b) =
    ((measure β (A + pair a b)).prod (measure β (B + pair a b)))
      (view I ⁻¹' (H.restrict ⁻¹' W) ∩ path (forbid I D) a b) := by
  have hu := local_event D H I a b W
  apply tendsto_nhds_unique (local_limit hβ A B hu)
  exact (local_limit hβ _ _ hu).congr fun S =>
    (padded_switch hβ S A B a b (fun _ h => Or.inl h) _).symm

theorem path_mono (I : Edge → Prop) (a b : Site) :
    Monotone (fun r => path (forbid I (window (box r))) a b) := by
  intro r s h p hp U hu
  exact hp U fun e he hi => hu e he fun h' => hi (h'.imp_right (mt (fun hx => window_mono (box_mono h) hx)))

theorem path_exhaust (I : Edge → Prop) (a b : Site) :
    path I a b = ⋃ r, path (forbid I (window (box r))) a b := by
  ext p
  rw [Set.mem_iUnion]
  constructor
  · intro h
    obtain ⟨r,hr⟩ := (joined_iff_window _ a b).mp ((maskCounts_joined I p.1 p.2 a b).mpr h)
    refine ⟨r,fun U hu => hr U ?_⟩
    intro e he _
    change 0 < (maskCounts I p.1 + maskCounts I p.2) e.val at he
    have hi : ¬I e.val := fun h => by simp [maskCounts,h] at he
    exact hu e.val (by simpa only [Pi.add_apply,maskCounts,if_neg hi] using he)
      (not_or.mpr ⟨hi,not_not.mpr e.property⟩)
  · rintro ⟨r,hr⟩ U hu
    exact hr U fun e he hi => hu e he (fun h => hi (Or.inl h))

theorem marginal_switch (hβ : 0 ≤ β) (A B : Bits Site) (a b : Site) (I : Edge → Prop)
    (H : Finset Edge) (W : Set (H → ℕ × ℕ)) :
    ((measure β A).prod (measure β B))
      (view I ⁻¹' (H.restrict ⁻¹' W) ∩ path I a b) =
    ((measure β (A + pair a b)).prod (measure β (B + pair a b)))
      (view I ⁻¹' (H.restrict ⁻¹' W) ∩ path I a b) := by
  have hm : Monotone (fun r => view I ⁻¹' (H.restrict ⁻¹' W) ∩
      path (forbid I (window (box r))) a b) := fun _ _ he =>
    Set.inter_subset_inter_right _ (path_mono I a b he)
  rw [path_exhaust,Set.inter_iUnion,hm.measure_iUnion,hm.measure_iUnion]
  exact iSup_congr fun r => finite_window hβ A B a b I _ H W

def image (β : ℝ) (A B : Bits Site) (a b : Site) (I : Edge → Prop) : Measure Data :=
  (((measure β A).prod (measure β B)).restrict (path I a b)).map (view I)

instance image_finite (β : ℝ) (A B : Bits Site) (a b : Site) (I : Edge → Prop) :
    IsFiniteMeasure (image β A B a b I) := by
  unfold image
  infer_instance

theorem image_apply (β : ℝ) (A B : Bits Site) (a b : Site) (I : Edge → Prop)
    {U : Set Data} (hu : MeasurableSet U) :
    image β A B a b I U =
      ((measure β A).prod (measure β B)) (view I ⁻¹' U ∩ path I a b) := by
  rw [image,Measure.map_apply (measurable_view I) hu,
    Measure.restrict_apply (hu.preimage (measurable_view I))]

theorem image_switch (hβ : 0 ≤ β) (A B : Bits Site) (a b : Site) (I : Edge → Prop) :
    image β A B a b I = image β (A + pair a b) (B + pair a b) a b I := by
  let P (H : Finset Edge) := (image β A B a b I).map (H.restrict (π := fun _ => ℕ × ℕ))
  have hp : IsProjectiveLimit (α := fun _ : Edge => ℕ × ℕ) (image β A B a b I) P :=
    fun _ => rfl
  haveI (H : Finset Edge) : IsFiniteMeasure (P H) := by unfold P; infer_instance
  apply hp.unique
  intro H
  apply Measure.ext
  intro U hu
  have hr := Finset.measurable_restrict (X := fun _ => ℕ × ℕ) H
  unfold P
  rw [Measure.map_apply hr hu,Measure.map_apply hr hu,image_apply _ _ _ _ _ _ (hu.preimage hr),
    image_apply _ _ _ _ _ _ (hu.preimage hr)]
  exact (marginal_switch hβ A B a b I H U).symm

end Tested

/-- Switch a pair in both currents on the event that the corresponding
path exists off I. The joint test sees the entire uncoloured total and
every first-current count on I. The measures retain both source masses. -/
theorem infinite_path_switch (β : ℝ) (hβ : 0 ≤ β) (A B : Bits Site)
    (a b : Site) (I : Edge → Prop) {U : Set Tested.Data} (hu : MeasurableSet U) :
    ((measure β A).prod (measure β B))
      (Tested.view I ⁻¹' U ∩ Tested.path I a b) =
    ((measure β (A + pair a b)).prod (measure β (B + pair a b)))
      (Tested.view I ⁻¹' U ∩ Tested.path I a b) := by
  rw [← Tested.image_apply _ _ _ _ _ _ hu,← Tested.image_apply _ _ _ _ _ _ hu,
    Tested.image_switch hβ A B a b I]


namespace Tested

def restore (d : Data) : Config :=
  (fun e => (d e).2,fun e => (d e).1 - (d e).2)

theorem measurable_restore : Measurable restore := by
  refine Measurable.prodMk (measurable_pi_lambda _ fun e => ?_)
    (measurable_pi_lambda _ fun e => ?_)
  · exact measurable_snd.comp (measurable_pi_apply e)
  · exact (measurable_of_countable (fun t : ℕ × ℕ => t.1 - t.2)).comp (measurable_pi_apply e)

theorem restore_total (I : Edge → Prop) (p : Config) :
    (restore (view I p)).1 + (restore (view I p)).2 = p.1 + p.2 := by
  funext e
  simp only [restore,view,record,Pi.add_apply]
  split <;> simp

theorem restore_held (I : Edge → Prop) (p : Config) (e : Edge) (h : I e) :
    (restore (view I p)).1 e = p.1 e := by simp [restore,view,record,h]

end Tested

/-- Equality of the laws of arbitrary jointly measurable test data,
including any real-valued bounded test. Invariance is required only
for redistributions preserving the total and the first counts on I. -/
theorem infinite_test_switch {β : ℝ} (hβ : 0 ≤ β) (A B : Bits Site) (a b : Site)
    (I : Edge → Prop) {X : Type*} [MeasurableSpace X] (f : Tested.Config → X)
    (hf : Measurable f) (hr : ∀ p q : Tested.Config, p.1 + p.2 = q.1 + q.2 →
      (∀ e, I e → p.1 e = q.1 e) → f p = f q) :
    (((measure β A).prod (measure β B)).restrict (Tested.path I a b)).map f =
      (((measure β (A + pair a b)).prod (measure β (B + pair a b))).restrict
        (Tested.path I a b)).map f := by
  have he : f ∘ Tested.restore ∘ Tested.view I = f :=
    funext fun p => hr _ _ (Tested.restore_total I p) (Tested.restore_held I p)
  have hx (A B : Bits Site) :
      (Tested.image β A B a b I).map (f ∘ Tested.restore) =
        (((measure β A).prod (measure β B)).restrict (Tested.path I a b)).map f := by
    rw [Tested.image,Measure.map_map (hf.comp Tested.measurable_restore) (Tested.measurable_view I)]
    exact congrArg (fun g => Measure.map g _) he
  rw [← hx,← hx,Tested.image_switch hβ A B a b I]

end
end IsingLattice.Cylinder
