import Ising4D.formal.FullAt
import Ising4D.formal.GestFree

/-!
# Integrating one narrow step

All prices refer to the same fixed infinite Palm law, including in
the finite-volume inequalities. The one-sided sign permits dropping
the isolated-site square only after the old integral is identified.
-/

namespace IsingLattice.Narrow
noncomputable section
open IsingCurrent Charges Cylinder Depleted Finset Filter MeasureTheory Gest
open scoped Classical Topology

variable {γ θ η : ℝ} {S : Finset Site} {d r D R : ℕ}

set_option maxRecDepth 4096 in
theorem combine_ordered (W : PalmWeights (Finset Site)) (p : S) (hp : p.val = 0)
    (F H Z : S → S → Finset Site → ℝ) (hη : 0 ≤ η)
    (h : ∀ a b : S, l1 a.val ≤ 1 → l1 b.val ≤ 1 →
      project W S (F a b) - project W S (H a b) ≤ θ * project W S (Z a b) + η) :
    project W S (combine p F) - project W S (combine p H) ≤
      θ * project W S (combine p Z) + 16*η := by
  rw [project_combine,project_combine,project_combine,← sum_sub_distrib]
  have hb : (∑ e, Price.speed (spinGraph S) p e * (2*η)) ≤ 16*η := by
    rw [← sum_mul]
    exact (mul_le_mul_of_nonneg_right (speed_le p) (by positivity : 0 ≤ 2*η)).trans_eq (by ring)
  refine le_trans ?_ (add_le_add le_rfl hb)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  by_cases hh : incident (spinGraph S) {p} e
  · obtain ⟨ha,hb⟩ := incident_ends ((incident_in p hp e).mp hh)
    have ht := h ((spinGraph S).left e) ((spinGraph S).right e) ha hb
    simp only [Price.speed,if_pos hh,one_mul]
    linarith only [ht]
  · simp [Price.speed,hh]

def localDensity (γ : ℝ) (S : Finset Site) (d r : ℕ) (P : Finset Site) : ℝ → ℝ :=
  density γ (Gest.inner r P) d (Charges.star γ) (Charges.star γ) S

theorem localDensity_combined (γ : ℝ) (p : S) (hp : p.val = 0)
    (hw : incidentEdges 0 ⊆ window S) (u : ℝ) (d r : ℕ) :
    (fun P => localDensity γ S d r P u) = combine p (fun a b => early γ p u a b d r) := by
  funext P
  rw [localDensity,density_eq γ _ _ _ _ p hp hw]
  simp only [Price.localContact,← two_mul]
  rfl

def previous (γ : ℝ) (p : S) (r : ℕ) (u : ℝ) (a b : S) (P : Finset Site) : ℝ :=
  oldTerm γ p (pullback S (Gest.inner r P)) (pullback S (far r P)) u a b

theorem previous_project (W : PalmWeights (Finset Site)) (γ : ℝ) (p : S) (r : ℕ)
    (u : ℝ) (a b : S) : project W S (previous γ p r u a b) = W.avg (previous γ p r u a b) := by
  apply project_eq
  intro P
  have he : pullback S (far r (S ∩ P)) = pullback S (far r P) := by
    ext z
    simp [pullback,far,retain,mem_earlier,z.property]
  simp only [previous,Gest.inner_project,he]

def previousDensity (γ : ℝ) (p : S) (r : ℕ) (P : Finset Site) : ℝ → ℝ :=
  oldDensity γ p (pullback S (Gest.inner r P)) (pullback S (far r P))

theorem FullAt.densities {hγ : 0 ≤ γ} {hs : Summable (G γ)}
    (h : FullAt γ θ η hγ hs d r D R S) (p : S) (hp : p.val = 0)
    (hw : incidentEdges 0 ⊆ window S) (hη : 0 ≤ η) (u : ℝ) (hu : u ∈ Set.Icc 0 γ) :
    let W := palmWeights hγ hs 0
    project W S (fun P => localDensity γ S d r P u) -
      project W S (fun P => previousDensity γ p r P u) ≤
        θ * project W S (fun P => localDensity γ S D R P u) + 16*η := by
  intro W
  rw [localDensity_combined γ p hp hw u d r,localDensity_combined γ p hp hw u D R]
  refine combine_ordered W p hp (fun a b => early γ p u a b d r) (previous γ p r u)
    (fun a b => early γ p u a b D R) hη ?_
  intro a b ha hb
  rw [early_project,previous_project,early_project]
  exact h p hp a b ha hb u hu

theorem integral_ordered {f g h : ℝ → ℝ} (hγ : 0 ≤ γ)
    (hf : IntervalIntegrable f volume 0 γ) (hg : IntervalIntegrable g volume 0 γ)
    (hh : IntervalIntegrable h volume 0 γ)
    (he : ∀ u ∈ Set.Icc 0 γ, f u - g u ≤ θ * h u + η) :
    (∫ u in (0:ℝ)..γ, f u) - (∫ u in (0:ℝ)..γ, g u) ≤
      θ * (∫ u in (0:ℝ)..γ, h u) + γ * η := by
  have hc : IntervalIntegrable (fun _ : ℝ => η) volume 0 γ := intervalIntegrable_const
  have h₁ := intervalIntegral.integral_mono_on hγ (hf.sub hg) ((hh.const_mul θ).add hc) he
  rw [intervalIntegral.integral_sub hf hg,intervalIntegral.integral_add (hh.const_mul θ) hc,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,sub_zero,smul_eq_mul] at h₁
  exact h₁

theorem FullAt.integrated {hγ : 0 ≤ γ} {hs : Summable (G γ)}
    (h : FullAt γ θ η hγ hs d r D R S) (p : S) (hp : p.val = 0)
    (hw : incidentEdges 0 ⊆ window S) (hη : 0 ≤ η) :
    let W := palmWeights hγ hs 0
    W.avg (Gest.localCost γ S d r) - W.avg (oldCost γ S) ≤
      θ * W.avg (Gest.localCost γ S D R) + γ * (16*η) := by
  intro W
  have hf (m n P) : IntervalIntegrable (localDensity γ S m n P) volume 0 γ := by
    rw [localDensity,density_eq γ _ _ _ _ p hp hw]
    exact Price.integrable_localContact _ _ _ _ _ _ _ _ hγ
  have hg (P) : IntervalIntegrable (previousDensity γ p r P) volume 0 γ :=
    old_integrable hγ p _ _
  have he (P) : (∫ u in (0:ℝ)..γ, previousDensity γ p r P u) = oldCost γ S P := by
    apply old_eq P p hp _ _ _ hγ
    ext z
    simp only [pullback,Set.mem_setOf_eq,Gest.inner,far,retain,Set.mem_union,Set.mem_inter_iff,
      Set.mem_diff]
    tauto
  have hi := integral_ordered hγ (project_integrable W S (hf d r)) (project_integrable W S hg)
    (project_integrable W S (hf D R)) (h.densities p hp hw hη)
  rw [integral_project W S (hf d r),integral_project W S hg,integral_project W S (hf D R)] at hi
  simp_rw [he] at hi
  rw [← old_project W γ p hp,← local_project W γ p hp hw,← local_project W γ p hp hw]
  exact hi

theorem local_mean_limit (hγ : 0 ≤ γ) (hs : Summable (G γ)) (d r : ℕ) :
    Tendsto (fun S => (palmWeights hγ hs 0).avg (Gest.localCost γ S d r)) atTop
      (𝓝 (w γ d r)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [local_mean hγ hs d r (half_pos hε)] with S he
  rw [Real.dist_eq]
  exact he.trans_lt (half_lt_self hε)

theorem step_of_full (hγ : 0 ≤ γ) (hs : Summable (G γ)) (_hθ : 0 ≤ θ) (hη : 0 ≤ η)
    (h : ∀ᶠ S in atTop, FullAt γ θ η hγ hs d r D R S) :
    w γ d r - g γ ≤ θ * w γ D R + 16*γ*η := by
  have he : w γ d r - (g γ - (chi γ)⁻¹^2) ≤ θ * w γ D R + γ*(16*η) := by
    apply le_of_tendsto_of_tendsto ((local_mean_limit hγ hs d r).sub (old_limit hγ hs))
      (((local_mean_limit hγ hs D R).const_mul θ).add_const (γ*(16*η)))
    filter_upwards [h,eventually_site 0,eventually_window (incidentEdges 0)] with S hx hp hw
    exact hx.integrated (⟨0,hp⟩ : S) rfl hw hη
  linarith only [he,sq_nonneg (chi γ)⁻¹]

end
end IsingLattice.Narrow
