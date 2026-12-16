import Ising4D.formal.ModifiedMeasure
import Ising4D.formal.AmbientRow
import Ising4D.formal.ArmContrast

/-!
# Retaining the endpoint in the weighted current measure

On the infinite lattice we keep the actual terminal site. The root and
the endpoint are masked before testing the source pair, including the
diagonal. Summability is required only for the full-lattice spin row
against the original weights.
-/

namespace IsingLattice.Cylinder.Modified

noncomputable section

open MeasureTheory IsingCurrent CurrentSwitch Filter
open scoped Classical Topology ENNReal

abbrev EndpointSpace := Site × Counts Edge

def terminal (κ : Edge → ℝ) (X : Set Site) (a : Site) (h : Site → ℝ) :
    Measure EndpointSpace :=
  Measure.sum fun y => ENNReal.ofReal (terminalWeight h X a y) •
    (current κ (pair a y)).map (Prod.mk y)

structure RowData (γ : ℝ) (a : Site) (h : Site → ℝ) : Prop where
  beta : 0 ≤ γ
  nonneg : ∀ y, 0 ≤ h y
  summable : Summable (fun y => G γ (y-a) * h y)

structure Reduced (γ : ℝ) (κ : Edge → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ κ e
  upper : ∀ e, κ e ≤ γ

variable {κ : Edge → ℝ} {γ M : ℝ} {H : Finset Edge} {a : Site} {h : Site → ℝ}

theorem RowData.constant (hγ : 0 ≤ γ) (hs : Summable (G γ)) (a : Site) :
    RowData γ a (fun _ => (chi γ)⁻¹) :=
  ⟨hγ,fun _ => inv_nonneg.mpr (zero_le_one.trans (chi_ge_one hγ hs)),
    (G_row_summable hs a).mul_right _⟩

theorem RowData.fixed (hγ : 0 ≤ γ) (a b y : Site) :
    RowData γ a (fixedWeight γ b y) :=
  ⟨hγ,fixedWeight_nonneg hγ b y,(fixedWeight_row γ b y a).summable⟩

theorem RowData.tilt (hγ : 0 ≤ γ) (a b : Site) (l : Site →+ ℝ)
    (hs : Summable (tiltedMass γ l)) :
    RowData γ a (tiltWeight γ l b) :=
  ⟨hγ,tiltWeight_nonneg hγ l b,(tiltWeight_row hγ l hs b a).summable⟩

theorem Reduced.finite_pair (r : Reduced γ κ) (hγ : 0 ≤ γ)
    (S : Finset Site) (a y : Site) : finiteSpin κ (pair a y) S ≤ G γ (y-a) := by
  rw [← freeCorr_pair hγ]
  exact (correlation_mono_strengths (graph S) (fun _ => γ) (profile κ S) _
    (profile_nonneg r.nonneg S) (fun _ => r.upper _)).trans (finiteCorr_le S hγ _)

theorem Reduced.free_pair (r : Reduced γ κ) (hγ : 0 ≤ γ) (a y : Site) :
    freeSpin κ (pair a y) ≤ G γ (y-a) :=
  le_of_tendsto (finiteSpin_tendsto r.nonneg _)
    (Eventually.of_forall fun S => r.finite_pair hγ S a y)

theorem RowData.mask (t : RowData γ a h) (X : Set Site) (y : Site) :
    terminalWeight h X a y ≤ h y := by
  unfold terminalWeight
  split
  · exact t.nonneg y
  · exact le_rfl

theorem RowData.mass (t : RowData γ a h) (r : Reduced γ κ) (X : Set Site) :
    Summable (fun y => terminalWeight h X a y * freeSpin κ (pair a y)) := by
  apply Summable.of_nonneg_of_le (fun _ => mul_nonneg (terminalWeight_nonneg t.nonneg _ _ _)
    (freeSpin_nonneg r.nonneg _)) _ t.summable
  intro y
  rw [mul_comm]
  exact mul_le_mul (r.free_pair t.beta a y) (t.mask X y) (terminalWeight_nonneg t.nonneg _ _ _)
    (G_nonneg t.beta _)

theorem terminal_total (t : RowData γ a h) (r : Reduced γ κ) (X : Set Site) :
    terminal κ X a h Set.univ =
      ENNReal.ofReal (∑' y, terminalWeight h X a y * freeSpin κ (pair a y)) := by
  rw [terminal,Measure.sum_apply_of_countable,ENNReal.ofReal_tsum_of_nonneg
    (fun _ => mul_nonneg (terminalWeight_nonneg t.nonneg _ _ _) (freeSpin_nonneg r.nonneg _))
    (t.mass r X)]
  refine tsum_congr fun y => ?_
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply measurable_prodMk_left MeasurableSet.univ,
    Set.preimage_univ,current_total r.nonneg,ENNReal.ofReal_mul (terminalWeight_nonneg t.nonneg _ _ _)]

theorem terminal_finite (t : RowData γ a h) (r : Reduced γ κ) (X : Set Site) :
    IsFiniteMeasure (terminal κ X a h) :=
  ⟨by rw [terminal_total t r X]; exact ENNReal.ofReal_lt_top⟩

theorem terminal_integral (t : RowData γ a h) (r : Reduced γ κ) (X : Set Site)
    (f : EndpointSpace → ℝ) (hf : Measurable f) (hb : ∀ p, |f p| ≤ M) :
    ∫ p, f p ∂terminal κ X a h =
      ∑' y, terminalWeight h X a y * ∫ n, f (y,n) ∂current κ (pair a y) := by
  letI := terminal_finite t r X
  have hi : Integrable f (terminal κ X a h) := bounded_integrable hf hb
  rw [terminal] at hi ⊢
  rw [integral_sum_measure hi]
  refine tsum_congr fun y => ?_
  rw [integral_smul_measure,ENNReal.toReal_ofReal (terminalWeight_nonneg t.nonneg _ _ _),
    smul_eq_mul,integral_map measurable_prodMk_left.aemeasurable hf.aestronglyMeasurable]

theorem terminal_cylinder (t : RowData γ a h) (r : Reduced γ κ) (X : Set Site)
    (f : Site → Counts H → ℝ) (hb : ∀ y n, |f y n| ≤ M) :
    ∫ p, f p.1 (H.restrict (π := fun _ => ℕ) p.2) ∂terminal κ X a h =
      ∑' y, terminalWeight h X a y * tested κ H (pair a y) (f y) := by
  have hm : Measurable (fun p : EndpointSpace => f p.1 (H.restrict (π := fun _ => ℕ) p.2)) :=
    (measurable_of_countable (Function.uncurry f)).comp
      (measurable_fst.prodMk ((Finset.measurable_restrict H).comp measurable_snd))
  rw [terminal_integral t r X _ hm (fun _ => hb _ _)]
  exact tsum_congr fun y => congrArg (_ * ·) (integral_current r.nonneg _ _ (hb y))

theorem finite_row (t : RowData γ a h) (r : Reduced γ κ) (X : Set Site)
    (S : Finset Site) :
    terminalRow (graph S) (profile κ S) X a h ≤ ∑' y, G γ (y-a) * h y := by
  refine (Finset.sum_le_sum (s := terminalSites (graph S) a)
    (g := fun y => G γ (y-a) * h y) ?_).trans
      (t.summable.sum_le_tsum _ (fun _ _ => mul_nonneg (G_nonneg t.beta _) (t.nonneg _)))
  intro y _
  rw [mul_comm]
  exact mul_le_mul (r.finite_pair t.beta S a y) (t.mask X y) (terminalWeight_nonneg t.nonneg _ _ _)
    (G_nonneg t.beta _)

theorem finite_terminal_bound (t : RowData γ a h) (r : Reduced γ κ) (X : Set Site)
    (S : Finset Site) (f : Site → Counts (bonds S) → ℝ) (hb : ∀ y n, |f y n| ≤ M) :
    |terminalObserve (graph S) (profile κ S) X a h f| ≤ (∑' y, G γ (y-a) * h y) * M :=
  (terminalObserve_abs _ _ _ _ _ _ (profile_nonneg r.nonneg _) t.nonneg hb).trans
    (mul_le_mul_of_nonneg_right (finite_row t r X S) ((abs_nonneg _).trans (hb a 0)))

/-- Bounded cylinder tests can vary with volume and the endpoint.
This allows a second entire terminal integral in the test. -/
theorem terminal_limit (t : RowData γ a h) (r : Reduced γ κ) (X : Set Site)
    (f : Finset Site → Site → Counts H → ℝ) (g : Site → Counts H → ℝ)
    (hb : ∀ S y n, |f S y n| ≤ M)
    (ht : ∀ y n, Tendsto (fun S => f S y n) atTop (𝓝 (g y n))) :
    Tendsto (fun S => terminalObserve (graph S) (profile κ S) X a h
      (fun y n => f S y (readCounts H S n))) atTop
      (𝓝 (∫ p, g p.1 (H.restrict (π := fun _ => ℕ) p.2) ∂terminal κ X a h)) := by
  have hg (y n) : |g y n| ≤ M :=
    le_of_tendsto (ht y n).abs (Eventually.of_forall fun _ => hb _ y n)
  rw [terminal_cylinder t r X g hg]
  have hx : 0 ≤ M := (abs_nonneg _).trans (hb ∅ a 0)
  simp_rw [← (terminalObserve_hasSum _ _ _ _ _ _).tsum_eq]
  refine tendsto_tsum_of_dominated_convergence (t.summable.mul_right M)
    (fun y => (tested_tendsto r.nonneg (pair a y) (fun S => f S y) (g y)
      (fun S => hb S y) (ht y)).const_mul _) (Eventually.of_forall fun S y => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (terminalWeight_nonneg t.nonneg _ _ _),
    mul_comm (terminalWeight _ _ _ _),mul_right_comm]
  refine mul_le_mul ?_ (t.mask X y) (terminalWeight_nonneg t.nonneg _ _ _)
    (mul_nonneg (G_nonneg t.beta _) hx)
  exact (observe_abs_le _ _ _ (profile_nonneg r.nonneg S)
    (fun _ => hb S y _)).trans (mul_le_mul_of_nonneg_right (r.finite_pair t.beta S a y) hx)

end
end IsingLattice.Cylinder.Modified
