import Ising4D.formal.WeightedCurrent
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# From cylinders to joint total variation

First pass the estimate to bounded continuous tests by exhausting the
edges and setting the unseen counts to zero. For a bounded measurable
test, approximate in L¹ of the **sum** of the two measures and clip the
approximants at the original bound. Neither step changes the TV cost.
-/

namespace IsingLattice.Cylinder.Modified

noncomputable section

open MeasureTheory IsingCurrent Filter
open scoped Classical Topology

section Extension

variable {α : Type*} [TopologicalSpace α] [NormalSpace α] [MeasurableSpace α] [BorelSpace α]
variable {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {Z d : ℝ}

theorem clip_error {a b : ℝ} (ha : |a| ≤ Z) :
    |a - min Z (max (-Z) b)| ≤ |a - b| := by
  obtain ⟨hu,hv⟩ := abs_le.mp ha
  have h := hu.trans hv
  rcases le_total b (-Z) with h'|h'
  · rw [max_eq_left h',min_eq_right h,abs_of_nonneg (sub_nonneg.mpr hu),
      abs_of_nonneg (sub_nonneg.mpr (h'.trans hu))]
    exact sub_le_sub_left h' _
  rw [max_eq_right h']
  rcases le_total Z b with h''|h''
  · rw [min_eq_left h'',abs_of_nonpos (sub_nonpos.mpr hv),
      abs_of_nonpos (sub_nonpos.mpr (hv.trans h''))]
    exact neg_le_neg (sub_le_sub_left h'' _)
  · rw [min_eq_right h'']

theorem tv_measurable [(μ + ν).WeaklyRegular] (hZ : 0 ≤ Z)
    (hc : ∀ f : α → ℝ, Continuous f → (∀ x, |f x| ≤ Z) →
      |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ d)
    (f : α → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ Z) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ d := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hi : Integrable f (μ + ν) := bounded_integrable hf hb
  obtain ⟨g,hg,hig⟩ := hi.exists_boundedContinuous_integral_sub_le hε
  let k := fun x => min Z (max (-Z) (g x))
  have hk : Continuous k := continuous_const.min (continuous_const.max g.continuous)
  have hb' (x) : |k x| ≤ Z := abs_le.mpr
    ⟨le_min (neg_nonpos.mpr hZ |>.trans hZ) (le_max_left _ _), min_le_left _ _⟩
  have hj : Integrable k (μ + ν) := bounded_integrable hk.measurable hb'
  have he : (∫ x, |f x - k x| ∂(μ+ν)) ≤ ε := by
    refine le_trans (integral_mono (hi.sub hj).abs (hi.sub hig).norm (fun x => ?_)) hg
    exact (clip_error (b := g x) (hb x)).trans_eq (Real.norm_eq_abs _).symm
  rw [integral_add_measure (f := fun x => |f x - k x|) (hi.left_of_add_measure.sub hj.left_of_add_measure).abs
    (hi.right_of_add_measure.sub hj.right_of_add_measure).abs] at he
  have ha : |(∫ x, f x ∂μ) - ∫ x, k x ∂μ| ≤ ∫ x, |f x - k x| ∂μ := by
    rw [← integral_sub hi.left_of_add_measure hj.left_of_add_measure]
    exact abs_integral_le_integral_abs
  have hb'' : |(∫ x, f x ∂ν) - ∫ x, k x ∂ν| ≤ ∫ x, |f x - k x| ∂ν := by
    rw [← integral_sub hi.right_of_add_measure hj.right_of_add_measure]
    exact abs_integral_le_integral_abs
  obtain ⟨h₁,h₂⟩ := abs_le.mp ha
  obtain ⟨h₃,h₄⟩ := abs_le.mp hb''
  obtain ⟨h₅,h₆⟩ := abs_le.mp (hc k hk hb')
  exact abs_le.mpr ⟨by linarith only [h₁,h₄,h₅,he], by linarith only [h₂,h₃,h₆,he]⟩

end Extension

def extend (H : Finset Edge) (q : Counts H) : Counts Edge :=
  fun e => if he : e ∈ H then q ⟨e,he⟩ else 0

def read (H : Finset Edge) (p : EndpointSpace) : Site × Counts H :=
  (p.1,H.restrict (π := fun _ => ℕ) p.2)

def truncate (H : Finset Edge) (p : EndpointSpace) : EndpointSpace :=
  (p.1,extend H (read H p).2)

theorem read_measurable (H : Finset Edge) : Measurable (read H) :=
  measurable_fst.prodMk ((Finset.measurable_restrict H).comp measurable_snd)

theorem truncate_tendsto (p : EndpointSpace) :
    Tendsto (fun H => truncate H p) atTop (𝓝 p) := by
  apply tendsto_const_nhds.prodMk_nhds
  apply tendsto_pi_nhds.mpr
  intro e
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_ge_atTop ({e} : Finset Edge)] with H h
  have h' : e ∈ H := Finset.singleton_subset_iff.mp h
  simp [extend,h',read,Finset.restrict]

variable {μ ν : Measure EndpointSpace} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {Z d : ℝ}

theorem truncate_integral (μ : Measure EndpointSpace) [IsFiniteMeasure μ]
    {f : EndpointSpace → ℝ} (hf : Continuous f) (hb : ∀ p, |f p| ≤ Z) :
    Tendsto (fun H => ∫ p, f (truncate H p) ∂μ) atTop (𝓝 (∫ p, f p ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => Z)
    (Eventually.of_forall fun H => ?_) (Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => (Real.norm_eq_abs _).trans_le (hb _))
    (integrable_const _) (Eventually.of_forall fun p => (hf.tendsto p).comp (truncate_tendsto p))
  exact ((measurable_of_countable (fun q : Site × Counts H =>
    f (q.1,extend H q.2))).comp (read_measurable H)).aestronglyMeasurable

/-- Equality of costs for observations on finite sets of counts and
arbitrary measurable observations, retaining the exact endpoint. -/
theorem tv_of_cylinders (hZ : 0 ≤ Z)
    (hc : ∀ (H : Finset Edge) (f : Site × Counts H → ℝ), (∀ p, |f p| ≤ Z) →
      |(∫ p, f (read H p) ∂μ) - ∫ p, f (read H p) ∂ν| ≤ d)
    (f : EndpointSpace → ℝ) (hf : Measurable f) (hb : ∀ p, |f p| ≤ Z) :
    |(∫ p, f p ∂μ) - ∫ p, f p ∂ν| ≤ d := by
  refine tv_measurable hZ (fun g hg hv => ?_) f hf hb
  refine le_of_tendsto ((truncate_integral μ hg hv).sub
    (truncate_integral ν hg hv)).abs (Eventually.of_forall fun H => ?_)
  exact hc H (fun q => g (q.1,extend H q.2)) (fun _ => hv _)

end
end IsingLattice.Cylinder.Modified
