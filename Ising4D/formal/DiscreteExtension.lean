import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Extending projective count laws to the full countable product

The state space of each bond is the discrete set of natural numbers.
For any error budget, use only the one-bond marginals to choose a compact
product of finite intervals. Every measurable cylinder is closed. A
decreasing sequence of cylinders with empty intersection must eventually
miss this compact product. The lost mass is then bounded by the *finite*
sum of tails on the coordinates of one cylinder. This proves continuity
of the cylinder content at the empty set before invoking Carathéodory.
-/

namespace IsingCurrent.DiscreteExtension

noncomputable section

open MeasureTheory Filter
open scoped Classical Topology ENNReal

variable {ι : Type*}

/-- A cylinder in which one count exceeds a threshold. -/
def over (i : ι) (k : ℕ) : Set (ι → ℕ) := {q | k < q i}

def base (i : ι) (k : ℕ) : Set (({i} : Finset ι) → ℕ) :=
  {q | k < q ⟨i,by simp⟩}

theorem base_measurable (i : ι) (k : ℕ) : MeasurableSet (base i k) :=
  (Set.to_countable _).measurableSet

theorem over_mem (i : ι) (k : ℕ) : over i k ∈ measurableCylinders (fun _ : ι => ℕ) :=
  (mem_measurableCylinders _).mpr ⟨{i},base i k,base_measurable i k,rfl⟩

theorem cylinder_closed {A : Set (ι → ℕ)} (h : A ∈ measurableCylinders (fun _ : ι => ℕ)) :
    IsClosed A := by
  obtain ⟨I,S,_,rfl⟩ := (mem_measurableCylinders _).mp h
  exact (isClosed_discrete S).preimage (Finset.continuous_restrict I)

def cube (N : ι → ℕ) : Set (ι → ℕ) := Set.univ.pi fun i => Set.Iic (N i)

theorem cube_compact (N : ι → ℕ) : IsCompact (cube N) :=
  isCompact_univ_pi fun i => (Set.finite_Iic (N i)).isCompact

theorem misses_cube (N : ι → ℕ) (A : ℕ → Set (ι → ℕ))
    (hc : ∀ n, IsClosed (A n)) (ha : Antitone A) (he : (⋂ n, A n) = ∅) :
    ∃ n, Disjoint (cube N) (A n) := by
  by_contra! h
  have hn (n : ℕ) : (cube N ∩ A n).Nonempty := Set.not_disjoint_iff_nonempty_inter.mp (h n)
  obtain ⟨q,hq⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => cube N ∩ A n)
    (fun n => Set.inter_subset_inter_right _ (ha (Nat.le_succ n))) hn
    ((cube_compact N).inter_right (hc 0))
    (fun n => (cube_compact N).isClosed.inter (hc n))
  have hq' : q ∈ ⋂ n, A n := Set.mem_iInter.mpr fun n => (Set.mem_iInter.mp hq n).2
  rw [he] at hq'
  exact hq'

theorem cover (N : ι → ℕ) {I : Finset ι} {U : Set (I → ℕ)}
    (hd : Disjoint (cube N) (cylinder (α := fun _ => ℕ) I U)) :
    cylinder (α := fun _ => ℕ) I U ⊆ ⋃ i ∈ I, over i (N i) := by
  intro q hq
  by_contra h
  let r := fun i => min (q i) (N i)
  have hi : I.restrict (π := fun _ => ℕ) r = I.restrict q := by
    funext i
    exact min_eq_left (le_of_not_gt (fun h' =>
      h (Set.mem_iUnion.mpr ⟨i.val,Set.mem_iUnion.mpr ⟨i.property,h'⟩⟩)))
  have hr : r ∈ cube N := fun i _ => Set.mem_Iic.mpr (min_le_right (q i) (N i))
  exact Set.disjoint_left.mp hd hr (show I.restrict r ∈ U from hi.symm ▸ hq)

variable {P : ∀ I : Finset ι, Measure (I → ℕ)}
    (hp : IsProjectiveMeasureFamily (α := fun _ : ι => ℕ) P)
    [∀ I, IsFiniteMeasure (P I)]

theorem over_tendsto_zero (i : ι) :
    Tendsto (fun k => projectiveFamilyContent hp (over i k)) atTop (𝓝 0) := by
  have ha : Antitone (base i) := fun _ _ h _ hq => h.trans_lt hq
  have he : (⋂ n, base i n) = ∅ := by
    ext q
    refine iff_false_intro fun h => ?_
    exact lt_irrefl (q ⟨i,by simp⟩) (Set.mem_iInter.mp h (q ⟨i,by simp⟩))
  have ht := tendsto_measure_iInter_atTop (μ := P {i})
    (fun n => (base_measurable i n).nullMeasurableSet) ha ⟨0,measure_ne_top _ _⟩
  rw [he,measure_empty] at ht
  exact ht.congr fun k => (projectiveFamilyContent_cylinder hp (base_measurable i k)).symm

variable [Countable ι]

theorem content_tendsto_zero (A : ℕ → Set (ι → ℕ))
    (hm : ∀ n, A n ∈ measurableCylinders (fun _ : ι => ℕ))
    (ha : Antitone A) (he : (⋂ n, A n) = ∅) :
    Tendsto (fun n => projectiveFamilyContent hp (A n)) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨δ,hδ,hδsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  choose N hN using fun i => ((over_tendsto_zero hp i).eventually_lt_const (hδ i)).exists
  obtain ⟨n,hn⟩ := misses_cube N A (fun k => cylinder_closed (hm k)) ha he
  obtain ⟨I,U,_,hU⟩ := (mem_measurableCylinders _).mp (hm n)
  rw [hU] at hn
  have hm' (i) (_ : i ∈ I) := over_mem i (N i)
  filter_upwards [eventually_ge_atTop n] with k hk
  refine (projectiveFamilyContent_mono hp (hm k)
    (isSetRing_measurableCylinders.biUnion_mem I hm') ?_).trans ?_
  · exact (ha hk).trans (hU.symm ▸ cover N hn)
  · refine (addContent_biUnion_le isSetRing_measurableCylinders hm').trans ?_
    exact ((Finset.sum_le_sum (fun i _ => (hN i).le)).trans
      (ENNReal.sum_le_tsum I)).trans hδsum.le

theorem sigma_subadditive : (projectiveFamilyContent hp).IsSigmaSubadditive := by
  refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum isSetRing_measurableCylinders
    (fun f hf hu hd => ?_)
  exact addContent_iUnion_eq_sum_of_tendsto_zero isSetRing_measurableCylinders
    (projectiveFamilyContent hp) (fun _ _ => projectiveFamilyContent_ne_top hp)
    (fun A => content_tendsto_zero hp A) hf hu hd

def extension : Measure (ι → ℕ) :=
  (projectiveFamilyContent hp).measure isSetSemiring_measurableCylinders
    generateFrom_measurableCylinders.ge (sigma_subadditive hp)

theorem extension_spec : IsProjectiveLimit (extension hp) P := by
  intro I
  ext U hU
  rw [Measure.map_apply (Finset.measurable_restrict I) hU, extension, AddContent.measure_eq,
    ← cylinder, projectiveFamilyContent_cylinder hp hU]
  · exact generateFrom_measurableCylinders.symm
  · exact cylinder_mem_measurableCylinders _ _ hU

end
end IsingCurrent.DiscreteExtension
