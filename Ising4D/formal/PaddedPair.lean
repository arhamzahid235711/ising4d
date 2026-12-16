import Ising4D.formal.InfiniteParity
import Mathlib.MeasureTheory.Measure.Real

/-!
# Finite and infinite pair laws on the same count space

Before taking the free limit, extend both finite count configurations
by zero on every missing bond. A vertex omitted from the volume is
isolated. The source bits still live on the full vertex type and the
mass of a source mask is the corresponding spin correlation.
-/

namespace IsingLattice.Cylinder

noncomputable section

open IsingCurrent CurrentSwitch MeasureTheory Filter
open scoped Topology ENNReal Classical

variable {β : ℝ} {H : Finset Edge} {S : Finset Site}

def padPair (S : Finset Site) (n m : Counts (bonds S)) : Counts Edge × Counts Edge :=
  (pad (label S) n,pad (label S) m)

def padded (β : ℝ) (A B : Bits Site) (S : Finset Site) : Measure (Counts Edge × Counts Edge) :=
  Measure.sum fun p : Counts (bonds S) × Counts (bonds S) =>
    ENNReal.ofReal (W (graph S) (fun _ => β) A p.1 * W (graph S) (fun _ => β) B p.2) •
      Measure.dirac (padPair S p.1 p.2)

theorem padded_apply (hβ : 0 ≤ β) (A B : Bits Site) (S : Finset Site)
    (U : Set (Counts Edge × Counts Edge)) :
    padded β A B S U = ENNReal.ofReal (pairW (graph S) (fun _ => β) (fun _ => β)
      A B (fun n m => if padPair S n m ∈ U then 1 else 0)) := by
  let w := W (graph S) (fun _ => β)
  let t := fun p : Counts (bonds S) × Counts (bonds S) =>
    w A p.1 * w B p.2 * if padPair S p.1 p.2 ∈ U then 1 else 0
  have hw (p : Counts (bonds S) × Counts (bonds S)) : 0 ≤ w A p.1 * w B p.2 :=
    mul_nonneg (W_nonneg _ _ A (fun _ => hβ) _) (W_nonneg _ _ B (fun _ => hβ) _)
  have hn (p) : 0 ≤ t p := by unfold t; split <;> simp [hw]
  have hd (p) : t p ≤ w A p.1 * w B p.2 := by unfold t; split <;> simp [hw]
  have hs : Summable t := Summable.of_nonneg_of_le hn hd
    (summable_mul_of_summable_norm (summable_real_norm (summable_W _ _ A))
      (summable_real_norm (summable_W _ _ B)))
  rw [padded,Measure.sum_apply_of_countable,pairW_eq_tsum,ENNReal.ofReal_tsum_of_nonneg hn hs]
  refine tsum_congr fun p => ?_
  by_cases h : padPair S p.1 p.2 ∈ U <;>
    simp [Measure.smul_apply,Measure.dirac_apply,h,t,w]

theorem padded_total (hβ : 0 ≤ β) (A B : Bits Site) (S : Finset Site) :
    padded β A B S Set.univ = ENNReal.ofReal (finiteCorr S β A * finiteCorr S β B) := by
  rw [padded_apply hβ]
  simp only [Set.mem_univ,if_true,pairW_one,finiteCorr]

theorem padded_finite (hβ : 0 ≤ β) (A B : Bits Site) (S : Finset Site) :
    IsFiniteMeasure (padded β A B S) :=
  ⟨by rw [padded_total hβ]; exact ENNReal.ofReal_lt_top⟩

theorem padded_real (hβ : 0 ≤ β) (A B : Bits Site) (S : Finset Site)
    (U : Set (Counts Edge × Counts Edge)) :
    (padded β A B S).real U = pairW (graph S) (fun _ => β) (fun _ => β)
      A B (fun n m => if padPair S n m ∈ U then 1 else 0) := by
  rw [measureReal_def,padded_apply hβ,ENNReal.toReal_ofReal]
  rw [pairW_eq_tsum]
  refine tsum_nonneg fun p => mul_nonneg (mul_nonneg (W_nonneg _ _ _ (fun _ => hβ) p.1)
    (W_nonneg _ _ _ (fun _ => hβ) p.2)) ?_
  split <;> simp

theorem joins_padded (S : Finset Site) (N : Counts (bonds S)) (I : Edge → Prop) (a z : Site) :
    Joins latticeGraph (pad (label S) N) I a z ↔
      Joins (graph S) N (fun e => I (label S e)) a z := by
  constructor
  · intro h P hp
    apply h P
    intro f hf hi
    by_cases hr : f ∈ Set.range (label S)
    · obtain ⟨e,rfl⟩ := hr
      rw [pad_image] at hf
      exact hp e hf hi
    · rw [pad_out _ _ _ hr] at hf
      exact (lt_irrefl _ hf).elim
  · intro h P hp
    exact h P fun e he hi => hp (label S e) (by rw [pad_image]; exact he) hi

theorem padded_hit (hβ : 0 ≤ β) (A B : Bits Site) (S : Finset Site) (a : Site) (T : Set Site) :
    (padded β A B S).real (hit a T) = eventMass (graph S) (fun _ => β) A B
      (fun N => ∃ z ∈ T, Joined (graph S) N a z) := by
  rw [padded_real hβ]
  refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
  simp only [hit,padPair,Set.mem_setOf_eq,onTotal,← pad_add,IsingCurrent.Joined,joins_padded]

theorem padded_cylinder (hβ : 0 ≤ β) (H : Finset Edge) (A B : Bits Site) (S : Finset Site)
    (U : Set (Counts H × Counts H)) :
    (padded β A B S).real (pairCylinder H U) =
      finitePair β H A B (fun n m => if (n,m) ∈ U then 1 else 0) S := by
  rw [padded_real hβ]
  rfl

theorem measure_pairCylinder_real (hβ : 0 ≤ β) (A B : Bits Site) (H : Finset Edge)
    (U : Set (Counts H × Counts H)) :
    ((measure β A).prod (measure β B)).real (pairCylinder H U) =
      pairTest β H A B (fun n m => if (n,m) ∈ U then 1 else 0) := by
  rw [measureReal_def,measure_pairCylinder hβ,ENNReal.toReal_ofReal]
  rw [pairTest_eq_tsum hβ _ _ _ _ (fun n m => indicator_bound U (n,m))]
  refine tsum_nonneg fun p => mul_nonneg (mul_nonneg (law_bounds hβ H A p.1).1
    (law_bounds hβ H B p.2).1) ?_
  split <;> simp

end
end IsingLattice.Cylinder
