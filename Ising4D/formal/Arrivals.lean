import Ising4D.formal.LatticeBridge

/-!
# Counting arrivals of oriented bridges

Charge an oriented support bridge to the vertex it enters. Distinct
directions of arrival at a fixed destination are mutually exclusive.
The destination must lie in the single first-current component and
cannot be the starting vertex. This proves the size lower bound
pointwise in the destination before any countable summation.
-/

namespace IsingLattice.Cylinder

noncomputable section

open IsingCurrent CurrentSwitch MeasureTheory Filter
open scoped Topology ENNReal Classical

abbrev SignedStep := Fin 4 × Bool

def direction (d : SignedStep) : Site := if d.2 then step d.1 else -step d.1

theorem direction_l1 (d : SignedStep) : l1 (direction d) = 1 := by
  unfold direction
  split <;> simp

theorem direction_injective : Function.Injective direction := by
  have hn (i j : Fin 4) : step i ≠ -step j := by
    intro h
    have he := congrFun h i
    have hp : 0 ≤ step j i := by unfold step; split <;> simp
    rw [step_self,Pi.neg_apply] at he
    omega
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  cases b <;> cases c <;> simp only [direction,Bool.false_eq_true,if_false,if_true] at h
  · exact Prod.ext (step_injective (neg_injective h)) rfl
  · exact (hn _ _ h.symm).elim
  · exact (hn _ _ h).elim
  · exact Prod.ext (step_injective h) rfl

def arrivalEdge (v : Site) (d : SignedStep) : Edge :=
  if d.2 then ⟨(v-step d.1,v),d.1,(sub_add_cancel v (step d.1)).symm⟩
  else ⟨(v,v+step d.1),d.1,rfl⟩

theorem arrival_oriented (v : Site) (d : SignedStep) :
    Oriented latticeGraph (arrivalEdge v d) (v-direction d) v := by
  unfold arrivalEdge direction
  split
  · exact Or.inl ⟨rfl,rfl⟩
  · rw [sub_neg_eq_add]
    exact Or.inr ⟨rfl,rfl⟩

def arrival (a x v : Site) (d : SignedStep) : Set (Counts Edge × Counts Edge) :=
  bridgeEvent (arrivalEdge v d) a x (v-direction d) v (0 < ·)

theorem arrival_measurable (a x v : Site) (d : SignedStep) : MeasurableSet (arrival a x v d) :=
  bridgeEvent_measurable _ _ _ _ _ _

theorem arrival_disjoint (a x v : Site) :
    Pairwise (fun d f => Disjoint (arrival a x v d) (arrival a x v f)) := by
  intro d f hne
  refine Set.disjoint_left.mpr fun p hd hf => ?_
  have hu := (SupportBridge.unique (a := a) (x := x) (N := p.1+p.2)
    (arrival_oriented v d) (arrival_oriented v f) hd hf).2
  exact hne (direction_injective (sub_right_injective hu))

theorem arrival_first_visit {a x v : Site} {d : SignedStep} {p : Counts Edge × Counts Edge}
    (hp : p ∈ arrival a x v d) (hn : Joined latticeGraph p.1 a x) :
    v ≠ a ∧ p.1 ∈ visits a v := by
  exact ⟨hp.2.ne,by_contra fun hv => hp.2.separates
    (((arrival_oriented v d).off_of_not_joined hn hv).mono le_self_add)⟩

variable {β : ℝ}

theorem ae_first_connected (hβ : 0 ≤ β) (hs : Summable (G β)) (a x : Site) :
    ∀ᵐ p ∂(measure β (pair a x)).prod (measure β 0), Joined latticeGraph p.1 a x := by
  have h := ae_source_joined hβ hs a x
  rw [ae_iff] at h ⊢
  refine measure_mono_null (t := {n | ¬Joined latticeGraph n a x} ×ˢ Set.univ) ?_ ?_
  · exact fun _ hp => ⟨hp,trivial⟩
  · rw [Measure.prod_prod,h,zero_mul]

theorem arrival_sum (hβ : 0 ≤ β) (hs : Summable (G β)) (a x v : Site) :
    ∑ d : SignedStep, Real.sinh β * Real.cosh β * J β a (v-direction d) v x =
      ((measure β (pair a x)).prod (measure β 0)).real (⋃ d, arrival a x v d) := by
  rw [measureReal_iUnion_fintype (arrival_disjoint a x v) (arrival_measurable a x v)]
  exact Finset.sum_congr rfl fun d _ => (support_bridge hβ hs _ _ _ _ _
    (arrival_oriented v d)).symm

theorem arrivals_le (hβ : 0 ≤ β) (hs : Summable (G β)) (a x v : Site) :
    (if v = a then G β (x-a) else 0) +
      ∑ d : SignedStep, Real.sinh β * Real.cosh β * J β a (v-direction d) v x ≤
      (measure β (pair a x)).real (visits a v) := by
  rw [arrival_sum hβ hs]
  by_cases h : v = a
  · subst v
    have he : (⋃ d, arrival a x a d) = ∅ := by
      ext p
      rw [Set.mem_iUnion]
      exact iff_false_intro fun ⟨_,h⟩ => h.2.ne rfl
    have hu : visits a a = Set.univ := Set.eq_univ_iff_forall.mpr fun _ => Joins.refl _ _ _ _
    rw [he,measureReal_empty,add_zero,if_pos rfl,hu,measureReal_def,measure_total hβ,
      freeCorr_pair hβ,ENNReal.toReal_ofReal (G_nonneg hβ _)]
  · rw [if_neg h,zero_add]
    let μ := (measure β (pair a x)).prod (measure β 0)
    have hm : (⋃ d, arrival a x v d) ≤ᵐ[μ] (visits a v ×ˢ Set.univ) := by
      filter_upwards [ae_first_connected hβ hs a x] with p hp
      intro hv
      obtain ⟨_,hd⟩ := Set.mem_iUnion.mp hv
      exact ⟨(arrival_first_visit hd hp).2,trivial⟩
    have hl := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hm)
    change μ.real _ ≤ μ.real _ at hl
    rw [show μ = _ from rfl,measureReal_prod_prod,
      measureReal_def (measure β 0),measure_total hβ,freeCorr_zero hβ,
      ENNReal.ofReal_one,ENNReal.toReal_one,mul_one] at hl
    exact hl

end
end IsingLattice.Cylinder
