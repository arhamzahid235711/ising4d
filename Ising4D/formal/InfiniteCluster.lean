import Ising4D.formal.ClusterTail
import Ising4D.formal.CurrentParity
import Ising4D.formal.Cluster

/-!
# Infinite-current cluster tails

A hit of any set by the component of a is witnessed by a finite
path, hence by a count cylinder in some box. An upper bound for all
finite ambient systems passes to these cylinders and then to their
increasing union. This applies both to the two-point switching bound
and to the exponential escape estimate.
-/

namespace IsingLattice.Cylinder

noncomputable section

open IsingCurrent CurrentSwitch MeasureTheory Filter
open scoped Topology ENNReal Classical

variable {β : ℝ} {A : Bits Site} {P : Finset Site}

def hit (a : Site) (T : Set Site) : Set (Counts Edge × Counts Edge) :=
  {p | ∃ z ∈ T, Joined latticeGraph (p.1+p.2) a z}

def hitWindow (D : Finset Site) (a : Site) (T : Set Site) :
    Set (Counts Edge × Counts Edge) :=
  {p | ∃ z ∈ T, joinedWindow D (p.1+p.2) a z}

theorem hitWindow_mono (a : Site) (T : Set Site) : Monotone (fun r => hitWindow (box r) a T) := by
  rintro _ _ h _ ⟨z,hz,hp⟩
  exact ⟨z,hz,joinedWindow_mono (box_mono h) hp⟩

theorem hitWindow_eq (D : Finset Site) (a : Site) (T : Set Site) :
    hitWindow D a T = pairCylinder (window D)
      {p | ∃ z ∈ T, Joined (windowGraph (window D)) (p.1+p.2) a z} := rfl

theorem hit_eq_iUnion (a : Site) (T : Set Site) :
    hit a T = ⋃ r, hitWindow (box r) a T := by
  ext p
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨z,hz,hp⟩
    obtain ⟨r,hr⟩ := (joined_iff_window _ _ _).mp hp
    exact ⟨r,z,hz,hr⟩
  · rintro ⟨r,z,hz,hp⟩
    exact ⟨z,hz,joinedWindow_full hp⟩

theorem hit_measurable (a : Site) (T : Set Site) : MeasurableSet (hit a T) := by
  rw [hit_eq_iUnion]
  refine MeasurableSet.iUnion fun r => ?_
  rw [hitWindow_eq]
  exact pairCylinder_measurable _ _

theorem measure_hit_le (hβ : 0 ≤ β) (A B : Bits Site) (a : Site) (T : Set Site) {C : ℝ}
    (hC : ∀ S, eventMass (graph S) (fun _ => β) A B
      (fun N => ∃ z ∈ T, Joined (graph S) N a z) ≤ C) :
    ((measure β A).prod (measure β B)) (hit a T) ≤ ENNReal.ofReal C := by
  rw [hit_eq_iUnion]
  apply le_of_tendsto (tendsto_measure_iUnion_atTop (hitWindow_mono a T))
  refine Eventually.of_forall fun r => ?_
  let D := box r
  let H := window D
  let U := {p : Counts H × Counts H | ∃ z ∈ T, Joined (windowGraph H) (p.1+p.2) a z}
  let f := fun n m : Counts H => if (n,m) ∈ U then (1 : ℝ) else 0
  change ((measure β A).prod (measure β B)) (hitWindow D a T) ≤ _
  rw [hitWindow_eq,measure_pairCylinder hβ]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_tendsto (finitePair_tendsto hβ H A B f (fun n m => indicator_bound U _))
  refine Eventually.of_forall fun S => ?_
  have he : finitePair β H A B f S = eventMass (graph S) (fun _ => β) A B
      (fun N => ∃ z ∈ T, Joins (graph S) N (fun e => e.val ∉ bonds D) a z) := by
    refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
    simp only [f,U,Set.mem_setOf_eq,onTotal,H,readCounts_add,joined_readCounts]
  rw [he]
  refine le_trans (eventMass_mono _ _ _ _ (fun _ => hβ) ?_) (hC S)
  rintro _ _ _ _ ⟨z,hz,hj⟩
  exact ⟨z,hz,fun R hr => hj R fun e he _ => hr e he (by simp)⟩

theorem measure_join_le (hβ : 0 ≤ β) (A B : Bits Site) (a z : Site) :
    ((measure β A).prod (measure β B)) {p | Joined latticeGraph (p.1+p.2) a z} ≤
      ENNReal.ofReal (freeCorr β (A + pair a z) * freeCorr β (B + pair a z)) := by
  have he : {p : Counts Edge × Counts Edge | Joined latticeGraph (p.1+p.2) a z} =
      hit a {z} := by ext; simp [hit]
  rw [he]
  refine measure_hit_le hβ A B a {z} fun S => ?_
  simp only [Set.mem_singleton_iff,exists_eq_left]
  refine (join_switched _ _ _ _ _ _ (fun _ => hβ)).trans ?_
  exact mul_le_mul (finiteCorr_le S hβ _) (finiteCorr_le S hβ _)
    (finiteCorr_nonneg S hβ _) (freeCorr_nonneg hβ _)

theorem measure_escape_exponential (hβ : 0 ≤ β) (hs : Summable (G β)) (hA : Supported A P)
    (a : Site) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧ ∀ (B : Bits Site) (r : ℕ),
      ((measure β A).prod (measure β B)) (hit a (↑(box r))ᶜ) ≤
        ENNReal.ofReal (Real.exp (-p * r) * C) := by
  obtain ⟨p,C,hp,hc,ht⟩ := finite_escape_exponential hβ hs hA a
  exact ⟨p,C,hp,hc,fun B r => measure_hit_le hβ A B a _ fun S => ht S B r⟩

theorem measure_escape_tendsto (hβ : 0 ≤ β) (hs : Summable (G β)) (hA : Supported A P)
    (B : Bits Site) (a : Site) :
    Tendsto (fun r => ((measure β A).prod (measure β B)) (hit a (↑(box r))ᶜ)) atTop (𝓝 0) := by
  obtain ⟨p,C,hp,_,ht⟩ := measure_escape_exponential hβ hs hA a
  have h := ENNReal.tendsto_ofReal
    ((Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hp)
      (tendsto_natCast_atTop_atTop (R := ℝ)))).mul_const C)
  rw [zero_mul,ENNReal.ofReal_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le _)
    (ht B)

theorem ae_finite_pair_clusters (hβ : 0 ≤ β) (hs : Summable (G β)) (hA : Supported A P)
    (B : Bits Site) :
    ∀ᵐ p ∂(measure β A).prod (measure β B), ∀ a, (cluster latticeGraph (p.1+p.2) a).Finite := by
  rw [ae_all_iff]
  intro a
  rw [ae_iff]
  refine le_zero_iff.mp (ge_of_tendsto (measure_escape_tendsto hβ hs hA B a)
    (Eventually.of_forall fun r => measure_mono ?_))
  intro p hp
  by_contra hn
  exact hp ((box r).finite_toSet.subset fun z hz => by_contra fun h => hn ⟨z,h,hz⟩)

theorem ae_finite_clusters (hβ : 0 ≤ β) (hs : Summable (G β)) (hA : Supported A P) :
    ∀ᵐ n ∂measure β A, ∀ a, (cluster latticeGraph n a).Finite := by
  have h := ae_finite_pair_clusters hβ hs hA 0
  rw [ae_iff] at h ⊢
  let U := {n : Counts Edge | ¬ ∀ a, (cluster latticeGraph n a).Finite}
  have he : ((measure β A).prod (measure β 0)) (U ×ˢ Set.univ) = 0 := by
    refine measure_mono_null ?_ h
    rintro ⟨n,m⟩ ⟨hn,_⟩ hf
    exact hn fun a => (hf a).subset fun _ hj => Joins.mono hj le_self_add
  rw [Measure.prod_prod,measure_total hβ,freeCorr_zero hβ,ENNReal.ofReal_one,mul_one] at he
  exact he

end
end IsingLattice.Cylinder
