import Ising4D.formal.Contact
import Mathlib.Analysis.NormedSpace.FunctionSeries

/-!
# Continuous integrands for vertex interpolation

On a finite graph a fixed event in the labelled counts is independent of
the parameter. The series of its unnormalised masses on any nonnegative
path is dominated by the series at a fixed upper profile, including when
some bonds vanish. The diagonal tests and the depletion stay fixed.
-/

namespace IsingCurrent.Price
noncomputable section

open CurrentSwitch Finset ConnectedHit Detector
open scoped Classical

variable {E V : Type*} [Fintype E] [DecidableEq V]
variable (G : Bonds E V)

theorem mass_profile_le (J K : E → ℝ) (A : Bits V) (n : Counts E)
    (hJ : ∀ e, 0 ≤ J e) (hle : ∀ e, J e ≤ K e) :
    mass G J A n ≤ mass G K A n := by
  unfold mass
  split
  · refine prod_le_prod (fun e _ => div_nonneg (pow_nonneg (hJ e) _) (by positivity)) ?_
    exact fun e _ => div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (hJ e) (hle e) _) (by positivity)
  · exact le_rfl

theorem mass_continuousOn (J : ℝ → E → ℝ) (A : Bits V) (n : Counts E)
    {D : Set ℝ} (hc : ∀ e, ContinuousOn (fun u => J u e) D) :
    ContinuousOn (fun u => mass G (J u) A n) D := by
  by_cases h : G.boundary n = A
  · simp only [mass,if_pos h,weight]
    exact continuousOn_finset_prod _ fun e _ => ((hc e).pow _).div_const _
  simp only [mass,if_neg h]
  exact continuousOn_const

theorem Z_continuousOn (J : ℝ → E → ℝ) (K : E → ℝ) (A : Bits V)
    {D : Set ℝ} (hc : ∀ e, ContinuousOn (fun u => J u e) D)
    (hj : ∀ u ∈ D, ∀ e, 0 ≤ J u e) (hk : ∀ u ∈ D, ∀ e, J u e ≤ K e) :
    ContinuousOn (fun u => Z G (J u) A) D := by
  refine continuousOn_tsum (fun n => mass_continuousOn G J A n hc)
    (summable_mass G K A) (fun n u hu => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (mass_nonneg G _ A (hj u hu) n)]
  exact mass_profile_le G (J u) K A n (hj u hu) (hk u hu)

theorem event_continuousOn (J : ℝ → E → ℝ) (K : E → ℝ) (A B : Bits V)
    (P : Counts E → Prop) {D : Set ℝ} (hc : ∀ e, ContinuousOn (fun u => J u e) D)
    (hj : ∀ u ∈ D, ∀ e, 0 ≤ J u e) (hk : ∀ u ∈ D, ∀ e, J u e ≤ K e) :
    ContinuousOn (fun u => eventMass G (J u) A B P) D := by
  have hz := Z_continuousOn G J K 0 hc hj hk
  let m := onTotal P (fun _ _ => (1 : ℝ))
  have hm : Summable (pairTerm G K K A B m) :=
    summable_pairTerm G K A K B m (onTotal_one_bound P)
  have hn : ContinuousOn (fun u => pairRaw G (J u) (J u) A B m) D := by
    refine continuousOn_tsum (f := fun p u => pairTerm G (J u) (J u) A B m p)
      (fun p => ((mass_continuousOn G J A p.1 hc).mul
        (mass_continuousOn G J B p.2 hc)).mul continuousOn_const) hm ?_
    intro p u hu
    have hmk : 0 ≤ m p.1 p.2 := by unfold m onTotal; split <;> simp
    have h1 := mass_nonneg G _ A (hj u hu) p.1
    have h2 := mass_nonneg G _ B (hj u hu) p.2
    have h3 := mass_profile_le G (J u) K A p.1 (hj u hu) (hk u hu)
    have h4 := mass_profile_le G (J u) K B p.2 (hj u hu) (hk u hu)
    simp only [pairTerm]
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg h1 h2) hmk)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul h3 h4 h2 (h1.trans h3)) hmk
  exact hn.div (hz.mul hz) fun u hu =>
    (mul_pos (Z_pos G _ (hj u hu)) (Z_pos G _ (hj u hu))).ne'

variable [Fintype V] (β : ℝ) (p : V) (F : Set V)

omit [Fintype V] in
theorem incident_event_continuousOn (A B : Bits V) (P : Counts E → Prop) (hβ : 0 ≤ β) :
    ContinuousOn (fun u => eventMass G (eraseSites G F (incidentPath G β p u)) A B P)
      (Set.Icc 0 β) := by
  refine event_continuousOn G (fun u => eraseSites G F (incidentPath G β p u))
    (fun _ => β) A B P ?_ ?_ ?_
  · exact fun e u _ => (incidentPath_deriv G β p F u e).continuousAt.continuousWithinAt
  · exact fun u hu => eraseSites_nonneg G F _ (incidentPath_nonneg G β p hβ hu.1)
  · intro u hu e
    by_cases he : incident G F e
    · simpa [eraseSites,eraseBonds,replaceOn,he] using hβ
    simp only [eraseSites,eraseBonds,replaceOn,if_neg he,incidentPath]
    split
    · exact hu.2
    · exact le_rfl

theorem apart_continuousOn (a b : V) (h k : V → ℝ) (hβ : 0 ≤ β) :
    ContinuousOn (fun u => apart G (incidentPath G β p u) a b h k F) (Set.Icc 0 β) := by
  simp_rw [apart_mask]
  refine continuousOn_finset_sum _ fun x _ => continuousOn_finset_sum _ fun y _ =>
    continuousOn_const.mul ?_
  exact incident_event_continuousOn G β p F (pair a x) (pair b y)
    (fun N => ¬ Joined G N a b) hβ

theorem nearby_continuousOn (a b : V) (h k : V → ℝ) (r : V → ℕ) (d : ℕ) (hβ : 0 ≤ β) :
    ContinuousOn (fun u => nearby G F (incidentPath G β p u) a b h k r d)
      (Set.Icc 0 β) := by
  unfold nearby localJ average
  refine continuousOn_finset_sum _ fun x _ => continuousOn_finset_sum _ fun y _ =>
    continuousOn_const.mul ?_
  exact incident_event_continuousOn G β p F (pair a x) (pair b y)
    (fun N => ¬ Joins G N (above G r d) a b) hβ

theorem contact_continuousOn (h k : V → ℝ) (hβ : 0 ≤ β) :
    ContinuousOn (contact G β p F h k) (Set.Icc 0 β) := by
  unfold contact
  exact continuousOn_finset_sum _ fun _ _ => continuousOn_const.mul
    ((apart_continuousOn G β p F _ _ h k hβ).add (apart_continuousOn G β p F _ _ k h hβ))

theorem localContact_continuousOn (h k : V → ℝ) (r : V → ℕ) (d : ℕ) (hβ : 0 ≤ β) :
    ContinuousOn (localContact G β p F h k r d) (Set.Icc 0 β) := by
  unfold localContact
  exact continuousOn_finset_sum _ fun _ _ => continuousOn_const.mul
    ((nearby_continuousOn G β p F _ _ h k r d hβ).add
      (nearby_continuousOn G β p F _ _ k h r d hβ))

end
end IsingCurrent.Price
