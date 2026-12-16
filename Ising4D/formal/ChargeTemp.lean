import Ising4D.formal.ChargeHeld

/-!
# Comparing the two integrated local prices

The strength along each incident bond is s times the ambient
temperature parameter, with s between zero and one. The free
integrands have their own endpoint normalizations and their own
interval lengths. Both effects are retained in the comparison.
-/

namespace IsingLattice.Charges
noncomputable section

open Finset Filter MeasureTheory IsingCurrent Cylinder
open scoped Classical Topology

variable {β β' δ M N : ℝ} {h k : Site → ℝ}

theorem freeDensity_bound (hβ : 0 ≤ β) (hs : Summable (G β)) {u : ℝ} (hu : u ∈ Set.Icc 0 β)
    (F : Set Site) (d : ℕ) (hh : ∀ x, |h x| ≤ M) (hk : ∀ x, |k x| ≤ N) :
    ‖freeDensity β F d h k u‖ ≤ 16*(M*N*(chi β)^2) :=
  le_of_tendsto (density_tendsto hβ hs hu F d hh hk).norm
    (Eventually.of_forall (density_bound hβ hs hu F d hh hk))

set_option maxRecDepth 4096 in
theorem freeDensity_integrable (hβ : 0 ≤ β) (hs : Summable (G β)) (F : Set Site)
    (d : ℕ) (hh : ∀ x, |h x| ≤ M) (hk : ∀ x, |k x| ≤ N) :
    IntervalIntegrable (freeDensity β F d h k) volume 0 β := by
  obtain ⟨A,h0,hw⟩ := ((eventually_site 0).and (eventually_window (incidentEdges 0))).exists
  let T (n : ℕ) := A ∪ box n
  have ht : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun n => show box n ≤ T n from subset_union_right) tendsto_box
  have hi (n : ℕ) : IntervalIntegrable (density β F d h k (T n)) volume 0 β := by
    have hA : A ⊆ T n := subset_union_left
    rw [density_eq β F d h k (⟨0,hA h0⟩ : T n) rfl (hw.trans (window_mono hA))]
    exact Price.integrable_localContact _ _ _ _ _ _ _ _ hβ
  simp_rw [intervalIntegrable_iff_integrableOn_Icc_of_le hβ] at hi ⊢
  have hc : IntervalIntegrable (fun _ => 16*(M*N*(chi β)^2)) volume 0 β :=
    intervalIntegrable_const
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hβ] at hc
  refine Integrable.mono' hc ?_ ?_
  · apply aestronglyMeasurable_of_tendsto_ae atTop (f := fun n => density β F d h k (T n))
      (fun n => (hi n).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := β))] with u hu
    exact (density_tendsto hβ hs hu F d hh hk).comp ht
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := β))] with u hu
    exact freeDensity_bound hβ hs hu F d hh hk

def unitDensity (β : ℝ) (F : Set Site) (d : ℕ) (s : ℝ) : ℝ :=
  freeDensity β F d (star β) (star β) (β*s)

set_option maxRecDepth 4096 in
theorem unitDensity_integrable (hβ : 0 ≤ β) (hs : Summable (G β)) (F : Set Site) (d : ℕ) :
    IntervalIntegrable (unitDensity β F d) volume 0 1 := by
  by_cases he : β = 0
  · unfold unitDensity
    simp only [he,zero_mul]
    exact intervalIntegrable_const
  have hi := (freeDensity_integrable hβ hs F d (star_bound hβ hs) (star_bound hβ hs)).comp_mul_left β
  rwa [zero_div,div_self he] at hi

theorem unitDensity_bound (hβ : 0 ≤ β) (hs : Summable (G β)) (F : Set Site) (d : ℕ)
    {s : ℝ} (hu : s ∈ Set.Icc 0 1) : ‖unitDensity β F d s‖ ≤ 16 := by
  have hu' : β*s ∈ Set.Icc 0 β :=
    ⟨mul_nonneg hβ hu.1,mul_le_of_le_one_right hβ hu.2⟩
  refine (freeDensity_bound hβ hs hu' F d (star_bound hβ hs) (star_bound hβ hs)).trans_eq ?_
  have hχ := (chi_pos hβ hs).ne'
  field_simp
  ring

theorem U_unitDensity (β : ℝ) (F : Set Site) (d : ℕ) :
    U β d F = β * ∫ s in (0:ℝ)..1, unitDensity β F d s := by
  simpa only [smul_eq_mul,mul_zero,mul_one] using
    (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (freeDensity β F d (star β) (star β)) β).symm

set_option maxRecDepth 4096 in
theorem unitDensity_diff (F : Set Site) (d : ℕ) (s : ℝ)
    (he : ∀ a b : Site, l1 a ≤ 1 → l1 b ≤ 1 →
      |freeWindowPrice β (β*s) F d a b (star β) (star β) -
       freeWindowPrice β' (β'*s) F d a b (star β') (star β')| ≤ δ) :
    ‖unitDensity β F d s - unitDensity β' F d s‖ ≤ 16*δ := by
  unfold unitDensity freeDensity atOrigin
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have ht (e : Edge) (he' : e ∈ incidentEdges 0) :=
    he _ _ (incident_ends he').1 (incident_ends he').2
  refine (sum_le_sum (s := incidentEdges 0) (g := fun _ => δ+δ) ?_).trans_eq ?_
  · intro e he'
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add (by rw [Real.norm_eq_abs]; exact ht e he')
      (by rw [Real.norm_eq_abs]; exact ht e he'))
  · rw [sum_const,incident_card,nsmul_eq_mul]
    ring

theorem U_temp (hβ : 0 ≤ β) (hs : Summable (G β)) (hβ' : 0 ≤ β') (hs' : Summable (G β'))
    (F : Set Site) (d : ℕ)
    (he : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ a b : Site, l1 a ≤ 1 → l1 b ≤ 1 →
      |freeWindowPrice β (β*s) F d a b (star β) (star β) -
       freeWindowPrice β' (β'*s) F d a b (star β') (star β')| ≤ δ) :
    |U β d F - U β' d F| ≤ 16*β*δ + 16*|β-β'| := by
  let f := unitDensity β F d
  let g := unitDensity β' F d
  have h1 {s : ℝ} (h : s ∈ Set.uIoc 0 1) : s ∈ Set.Icc 0 1 :=
    Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le zero_le_one] at h)
  have hu : ‖(∫ s in (0:ℝ)..1, f s) - ∫ s in (0:ℝ)..1, g s‖ ≤ 16*δ := by
    rw [← intervalIntegral.integral_sub (unitDensity_integrable hβ hs F d)
      (unitDensity_integrable hβ' hs' F d)]
    have hd (s) (h : s ∈ Set.uIoc (0:ℝ) 1) : ‖f s - g s‖ ≤ 16*δ :=
      unitDensity_diff F d s (he s (h1 h))
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hd
  have hv : ‖∫ s in (0:ℝ)..1, g s‖ ≤ 16 := by
    have hd (s) (h : s ∈ Set.uIoc (0:ℝ) 1) := unitDensity_bound hβ' hs' F d (h1 h)
    simpa [g] using intervalIntegral.norm_integral_le_of_norm_le_const hd
  rw [U_unitDensity,U_unitDensity]
  generalize (∫ s in (0:ℝ)..1, unitDensity β F d s) = x at *
  generalize (∫ s in (0:ℝ)..1, unitDensity β' F d s) = y at *
  rw [show β*x-β'*y = β*(x-y)+(β-β')*y by ring]
  refine (abs_add _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hβ,show 16*β*δ = β*(16*δ) by ring,mul_comm 16 |β-β'|]
  exact add_le_add (mul_le_mul_of_nonneg_left hu hβ)
    (mul_le_mul_of_nonneg_left hv (abs_nonneg _))

end
end IsingLattice.Charges
