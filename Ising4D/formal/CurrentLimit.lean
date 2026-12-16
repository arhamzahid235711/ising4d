import Ising4D.formal.Restriction
import Ising4D.formal.FreeDisconnection
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Finite-edge marginals of the free lattice current

For a window H of labelled bonds, keep the factorial weight of the
specified counts. Multiply by the exterior spin correlation with the
boundary of these counts added to the prescribed sources. Divide by
the sum of the same numerator for the sourceless case. This common
denominator is at least one by the all-zero count.

The exterior correlations increase with the volume and are bounded by
one. The entire countable sum is therefore controlled by the ordinary
finite product exponential series. No summability assumption on the
lattice two-point function is needed for these limits.
-/

namespace IsingLattice.Cylinder

noncomputable section
open IsingCurrent CurrentSwitch Finset Filter
open scoped Topology Classical

/-- One label for every unit lattice edge, oriented in a positive direction. -/
abbrev Edge := {e : Site × Site // Forward e.1 e.2}

def label (S : Finset Site) : (bonds S) ↪ Edge where
  toFun e := ⟨e.val, (mem_bonds.mp e.property).2⟩
  inj' := fun _ _ h => Subtype.ext (congrArg (fun e : Edge => e.val) h)

def window (S : Finset Site) : Finset Edge := univ.map (label S)

theorem mem_window {H : Finset Site} {e : Edge} : e ∈ window H ↔ e.val ∈ bonds H := by
  rw [window,Finset.mem_map]
  constructor
  · rintro ⟨a,_,rfl⟩
    exact a.property
  · intro h
    exact ⟨⟨e.val,h⟩,mem_univ _,rfl⟩

theorem window_mono {S T : Finset Site} (h : S ⊆ T) : window S ⊆ window T :=
  fun _ he => mem_window.mpr (bonds_mono h (mem_window.mp he))

theorem eventually_window (H : Finset Edge) :
    ∀ᶠ S : Finset Site in atTop, H ⊆ window S := by
  change ∀ᶠ S : Finset Site in atTop, ∀ e ∈ H, e ∈ window S
  rw [eventually_all_finset]
  intro e _
  filter_upwards [eventually_site e.val.1, eventually_site e.val.2] with S hl hr
  exact mem_window.mpr (mem_bonds.mpr ⟨⟨hl,hr⟩,e.property⟩)

def windowGraph (H : Finset Edge) : Bonds H Site where
  left e := e.val.val.1
  right e := e.val.val.2
  ne e := forward_ne e.val.property

variable {S T : Finset Site} {H : Finset Edge} {β : ℝ}

def embedding (h : H ⊆ window S) : Inclusion (windowGraph H) (graph S) where
  vertices := Function.Embedding.refl _
  edges := {
    toFun := fun e => ⟨e.val.val,mem_window.mp (h e.property)⟩
    inj' := fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun e : bonds S => e.val) he))
  }
  left _ := rfl
  right _ := rfl

theorem in_embedding (h : H ⊆ window S) (e : bonds S) :
    e ∈ Set.range (embedding h).edges ↔ label S e ∈ H := by
  constructor
  · rintro ⟨a,rfl⟩
    exact a.property
  · intro he
    exact ⟨⟨label S e,he⟩,rfl⟩

/-- The graph remaining after dropping just the observed bonds. -/
def strengths (β : ℝ) (H : Finset Edge) (S : Finset Site) : bonds S → ℝ :=
  eraseBonds (fun e => label S e ∈ H) (fun _ => β)

theorem strengths_eq (β : ℝ) (h : H ⊆ window S) :
    eraseBonds (· ∈ Set.range (embedding h).edges) (fun _ => β) = strengths β H S := by
  funext e
  simp only [strengths,eraseBonds,replaceOn,in_embedding h]

theorem strengths_nonneg (hβ : 0 ≤ β) (H : Finset Edge) (S : Finset Site) :
    ∀ e, 0 ≤ strengths β H S e := eraseBonds_nonneg _ _ (fun _ => hβ)

def finiteReduced (β : ℝ) (H : Finset Edge) (A : Bits Site) (S : Finset Site) : ℝ :=
  correlation (graph S) (strengths β H S) A

theorem finiteReduced_nonneg (hβ : 0 ≤ β) (H : Finset Edge) (A : Bits Site) (S : Finset Site) :
    0 ≤ finiteReduced β H A S := correlation_nonneg _ _ _ (strengths_nonneg hβ H S)

theorem finiteReduced_le (hβ : 0 ≤ β) (H : Finset Edge) (A : Bits Site) (S : Finset Site) :
    finiteReduced β H A S ≤ 1 :=
  (eraseBonds_le (graph S) (fun _ => β) (fun e => label S e ∈ H) A
    (fun _ => hβ)).trans (finiteCorr_le_one S hβ A)

theorem finiteReduced_zero (hβ : 0 ≤ β) (H : Finset Edge) (S : Finset Site) :
    finiteReduced β H 0 S = 1 := correlation_zero _ _ (strengths_nonneg hβ H S)

theorem finiteReduced_mono (hβ : 0 ≤ β) (H : Finset Edge) (A : Bits Site) :
    Monotone (finiteReduced β H A) := by
  intro S T hst
  have he : pad (volumeInclusion hst).vertices A = A := by
    funext x
    exact pad_image (volumeInclusion hst).vertices A x
  have hp := (volumeInclusion hst).correlation_le (strengths β H S) (strengths β H T) A
    (strengths_nonneg hβ H S) (strengths_nonneg hβ H T) (fun _ => le_rfl)
  rw [he] at hp
  exact hp

def reduced (β : ℝ) (H : Finset Edge) (A : Bits Site) : ℝ :=
  ⨆ S, finiteReduced β H A S

theorem finiteReduced_tendsto (hβ : 0 ≤ β) (H : Finset Edge) (A : Bits Site) :
    Tendsto (finiteReduced β H A) atTop (𝓝 (reduced β H A)) := by
  apply tendsto_atTop_ciSup (finiteReduced_mono hβ H A)
  refine ⟨1, ?_⟩
  rintro _ ⟨S,rfl⟩
  exact finiteReduced_le hβ H A S

theorem reduced_nonneg (hβ : 0 ≤ β) (H : Finset Edge) (A : Bits Site) :
    0 ≤ reduced β H A :=
  ge_of_tendsto (finiteReduced_tendsto hβ H A) (Eventually.of_forall (finiteReduced_nonneg hβ H A))

theorem reduced_le (hβ : 0 ≤ β) (H : Finset Edge) (A : Bits Site) :
    reduced β H A ≤ 1 :=
  le_of_tendsto (finiteReduced_tendsto hβ H A) (Eventually.of_forall (finiteReduced_le hβ H A))

theorem reduced_zero (hβ : 0 ≤ β) (H : Finset Edge) :
    reduced β H 0 = 1 := by
  have h := finiteReduced_tendsto hβ H 0
  rw [show finiteReduced β H 0 = (fun _ => 1) from funext (finiteReduced_zero hβ H)] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- Window numerator before dividing by the common sourceless sum. -/
def finiteNumerator (β : ℝ) (H : Finset Edge) (A : Bits Site) (S : Finset Site)
    (q : Counts H) : ℝ :=
  weight (fun _ => β) q * finiteReduced β H (A + (windowGraph H).boundary q) S

def numerator (β : ℝ) (H : Finset Edge) (A : Bits Site) (q : Counts H) : ℝ :=
  weight (fun _ => β) q * reduced β H (A + (windowGraph H).boundary q)

theorem finiteNumerator_bounds (hβ : 0 ≤ β) (H : Finset Edge) (A : Bits Site)
    (S : Finset Site) (q : Counts H) :
    0 ≤ finiteNumerator β H A S q ∧ finiteNumerator β H A S q ≤ weight (fun _ => β) q :=
  ⟨mul_nonneg (weight_nonneg _ (fun _ => hβ) q) (finiteReduced_nonneg hβ _ _ _),
    mul_le_of_le_one_right (weight_nonneg _ (fun _ => hβ) q) (finiteReduced_le hβ _ _ _)⟩

theorem numerator_bounds (hβ : 0 ≤ β) (H : Finset Edge) (A : Bits Site) (q : Counts H) :
    0 ≤ numerator β H A q ∧ numerator β H A q ≤ weight (fun _ => β) q :=
  ⟨mul_nonneg (weight_nonneg _ (fun _ => hβ) q) (reduced_nonneg hβ _ _),
    mul_le_of_le_one_right (weight_nonneg _ (fun _ => hβ) q) (reduced_le hβ _ _)⟩

theorem finiteNumerator_tendsto (hβ : 0 ≤ β) (H : Finset Edge) (A : Bits Site) (q : Counts H) :
    Tendsto (fun S => finiteNumerator β H A S q) atTop (𝓝 (numerator β H A q)) :=
  (finiteReduced_tendsto hβ H _).const_mul _

def finiteDen (β : ℝ) (H : Finset Edge) (S : Finset Site) : ℝ :=
  ∑' q, finiteNumerator β H 0 S q

def den (β : ℝ) (H : Finset Edge) : ℝ := ∑' q, numerator β H 0 q

theorem finiteNumerator_summable (hβ : 0 ≤ β) (H : Finset Edge) (A : Bits Site)
    (S : Finset Site) : Summable (finiteNumerator β H A S) :=
  Summable.of_nonneg_of_le (fun q => (finiteNumerator_bounds hβ H A S q).1)
    (fun q => (finiteNumerator_bounds hβ H A S q).2) (hasSum_weight _).summable

theorem numerator_summable (hβ : 0 ≤ β) (H : Finset Edge) (A : Bits Site) :
    Summable (numerator β H A) :=
  Summable.of_nonneg_of_le (fun q => (numerator_bounds hβ H A q).1)
    (fun q => (numerator_bounds hβ H A q).2) (hasSum_weight _).summable

theorem finiteDen_one_le (hβ : 0 ≤ β) (H : Finset Edge) (S : Finset Site) :
    1 ≤ finiteDen β H S := by
  have h := (finiteNumerator_summable hβ H 0 S).le_tsum 0
    (fun q _ => (finiteNumerator_bounds hβ H 0 S q).1)
  simpa only [finiteDen,finiteNumerator,weight_zero,Bonds.boundary_zero,zero_add,
    finiteReduced_zero hβ,one_mul] using h

theorem finiteDen_tendsto (hβ : 0 ≤ β) (H : Finset Edge) :
    Tendsto (finiteDen β H) atTop (𝓝 (den β H)) := by
  refine tendsto_tsum_of_dominated_convergence (f := finiteNumerator β H 0)
    (hasSum_weight (fun _ : H => β)).summable (finiteNumerator_tendsto hβ H 0)
    (Eventually.of_forall fun S q => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (finiteNumerator_bounds hβ H 0 S q).1]
  exact (finiteNumerator_bounds hβ H 0 S q).2

theorem den_one_le (hβ : 0 ≤ β) (H : Finset Edge) : 1 ≤ den β H :=
  ge_of_tendsto (finiteDen_tendsto hβ H) (Eventually.of_forall (finiteDen_one_le hβ H))

/-- Actual restricted finite-volume current mass when H is present in S. -/
def finiteLaw (β : ℝ) (H : Finset Edge) (A : Bits Site) (S : Finset Site) (q : Counts H) : ℝ :=
  finiteNumerator β H A S q / finiteDen β H S

/-- Infinite-volume window mass. Its total will be the free spin correlation. -/
def law (β : ℝ) (H : Finset Edge) (A : Bits Site) (q : Counts H) : ℝ :=
  numerator β H A q / den β H

theorem finiteLaw_bounds (hβ : 0 ≤ β) (H : Finset Edge) (A : Bits Site)
    (S : Finset Site) (q : Counts H) :
    0 ≤ finiteLaw β H A S q ∧ finiteLaw β H A S q ≤ weight (fun _ => β) q := by
  have h := finiteNumerator_bounds hβ H A S q
  have hd := finiteDen_one_le hβ H S
  exact ⟨div_nonneg h.1 (zero_le_one.trans hd), (div_le_self h.1 hd).trans h.2⟩

theorem law_bounds (hβ : 0 ≤ β) (H : Finset Edge) (A : Bits Site) (q : Counts H) :
    0 ≤ law β H A q ∧ law β H A q ≤ weight (fun _ => β) q := by
  have h := numerator_bounds hβ H A q
  have hd := den_one_le hβ H
  exact ⟨div_nonneg h.1 (zero_le_one.trans hd), (div_le_self h.1 hd).trans h.2⟩

theorem finiteLaw_tendsto (hβ : 0 ≤ β) (H : Finset Edge) (A : Bits Site) (q : Counts H) :
    Tendsto (fun S => finiteLaw β H A S q) atTop (𝓝 (law β H A q)) :=
  (finiteNumerator_tendsto hβ H A q).div (finiteDen_tendsto hβ H)
    (zero_lt_one.trans_le (den_one_le hβ H)).ne'

theorem finiteLaw_summable (hβ : 0 ≤ β) (H : Finset Edge) (A : Bits Site)
    (S : Finset Site) : Summable (finiteLaw β H A S) :=
  (finiteNumerator_summable hβ H A S).div_const _

theorem law_summable (hβ : 0 ≤ β) (H : Finset Edge) (A : Bits Site) :
    Summable (law β H A) := (numerator_summable hβ H A).div_const _

end
end IsingLattice.Cylinder
