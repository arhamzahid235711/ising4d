import Ising4D.formal.TerminalControl
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Free limit of a shifted terminal weight

The lattice denominator is kept fixed through the volume limit.
Uniformity below concerns a fixed finite set of roots and endpoint
rules. An absolute tolerance can be chosen after all the bands at a
fixed temperature and scale are specified.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent CurrentSwitch Finset Real Filter
open scoped Classical Topology

variable {γ F κ : ℝ} {h : Site → ℝ} {x o : Site} {R : ℕ} {S : Finset Site}

def projectedRow (S : Finset Site) (γ : ℝ) (x : Site) (h : Site → ℝ) : ℝ :=
  ∑' y, spinPair S γ x y * h y

theorem projectedRow_eq (S : Finset Site) (γ : ℝ) (x : S) (h : Site → ℝ) :
    projectedRow S γ x.val h =
      terminalRow (spinGraph S) (fun _ => γ) ∅ x (fun y => h y.val) := by
  have hs : Function.support (fun y => spinPair S γ x.val y * h y) ⊆
      Set.range (embedSites S) := by
    intro y hy
    by_cases h : y ∈ S
    · exact ⟨⟨y,h⟩,rfl⟩
    · exact (hy (by simp [spinPair,h])).elim
  rw [projectedRow,← (embedSites S).injective.tsum_eq hs,tsum_fintype,terminalRow_eq_sum]
  apply sum_congr rfl
  intro y _
  change spinPair S γ x.val y.val * h y.val = _
  rw [spinPair_eq γ x.property y.property,finiteCorr_embed_pair S γ x y,mul_comm]
  simp [terminalWeight]

theorem projectedRow_tendsto (hγ : 0 ≤ γ) (hh : ∀ y, 0 ≤ h y)
    (hs : HasSum (fun y => G γ (y-x) * h y) F) :
    Tendsto (fun S => projectedRow S γ x h) atTop (𝓝 F) := by
  have hpt (y : Site) : Tendsto (fun S => spinPair S γ x y * h y) atTop
      (𝓝 (G γ (y-x) * h y)) := by
    rw [← freeCorr_pair hγ]
    exact (spinPair_tendsto hγ x y).mul_const _
  have hdom (S : Finset Site) (y : Site) : ‖spinPair S γ x y * h y‖ ≤ G γ (y-x) * h y := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hh y)]
    apply mul_le_mul_of_nonneg_right _ (hh y)
    by_cases hv : x ∈ S ∧ y ∈ S
    · rw [spinPair_eq γ hv.1 hv.2,abs_of_nonneg (finiteCorr_nonneg _ hγ _),← freeCorr_pair hγ]
      exact finiteCorr_le S hγ _
    · rw [spinPair,dif_neg hv,abs_zero]
      exact G_nonneg hγ _
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun S y => spinPair S γ x y * h y) (g := fun y => G γ (y-x) * h y)
    hs.summable hpt (Eventually.of_forall hdom)
  rw [hs.tsum_eq] at ht
  exact ht

theorem projectedRow_eventually (hγ : 0 ≤ γ) (hh : ∀ y, 0 ≤ h y) (x : Site) (hk : 0 < κ) :
    ∀ᶠ S in atTop, ∀ F, HasSum (fun y => G γ (y-x) * h y) F →
      |projectedRow S γ x h - F| ≤ κ := by
  by_cases hs : Summable (fun y => G γ (y-x) * h y)
  · have ht := Metric.tendsto_nhds.mp (projectedRow_tendsto hγ hh hs.hasSum) κ hk
    filter_upwards [ht] with S hS F hf
    rw [Real.dist_eq,hf.tsum_eq] at hS
    exact hS.le
  · exact Eventually.of_forall fun _ _ hf => (hs hf.summable).elim

/-- Include the original rule h and all deterministic labels from a
fixed box. A missing or zero row is allowed. -/
def RowTolerance (S : Finset Site) (γ : ℝ) (o : Site) (R : ℕ) (h : Site → ℝ) (κ : ℝ) : Prop :=
  ∀ x : S, radiusAt S o x ≤ R → ∀ v : Site → ℝ,
    (v = h ∨ ∃ z, maxRadius (z-o) ≤ R ∧ v = fixedWeight γ o z) →
    ∀ F, HasSum (fun y => G γ (y-x.val) * v y) F →
      |terminalRow (spinGraph S) (fun _ => γ) ∅ x (fun y => v y.val) - F| ≤ κ

theorem RowTolerance.eventually (hγ : 0 ≤ γ) (o : Site) (R : ℕ)
    (hh : ∀ y, 0 ≤ h y) (hk : 0 < κ) :
    ∀ᶠ S in atTop, RowTolerance S γ o R h κ := by
  let A := (box R).image (fun y => y + o)
  let V := insert h (A.image (fixedWeight γ o))
  have hm (y : Site) (hy : maxRadius (y-o) ≤ R) : y ∈ A :=
    mem_image.mpr ⟨y-o,maxRadius_le.mp hy,sub_add_cancel _ _⟩
  have hu : ∀ᶠ S in atTop, ∀ x ∈ A, ∀ v ∈ V, ∀ F, HasSum (fun y => G γ (y-x) * v y) F →
      |projectedRow S γ x v - F| ≤ κ := by
    apply (eventually_all_finset A).mpr
    intro x _
    apply (eventually_all_finset V).mpr
    intro v hv
    apply projectedRow_eventually hγ _ x hk
    rcases mem_insert.mp hv with rfl|hv
    · exact hh
    obtain ⟨z,_,rfl⟩ := mem_image.mp hv
    exact fixedWeight_nonneg hγ o z
  filter_upwards [hu] with S hS
  intro x hx v hv F hf
  rw [← projectedRow_eq]
  apply hS _ (hm x.val hx) _ _ F hf
  apply mem_insert.mpr
  exact hv.imp_right fun ⟨z,hz,he⟩ => mem_image.mpr ⟨z,hm z hz,he.symm⟩

end
end IsingLattice
