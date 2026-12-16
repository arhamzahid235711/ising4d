import Ising4D.formal.GestSum

/-!
# Integrating the cut estimate against the rooted Palm law

The contribution of an isolated marked site is retained explicitly.
The two earlier terminal masses in each cost still use the full
susceptibility at the actual temperature.
-/

namespace IsingLattice.Gest
noncomputable section
open IsingCurrent Charges Cylinder Depleted MeasureTheory Thermal Narrow
open scoped Classical

variable {S : Finset Site} {γ t C K : ℝ}

theorem integral_comparison {f g h : ℝ → ℝ} {A E : ℝ} (hγ : 0 ≤ γ)
    (hf : IntervalIntegrable f volume 0 γ) (hg : IntervalIntegrable g volume 0 γ)
    (hh : IntervalIntegrable h volume 0 γ)
    (he : ∀ u ∈ Set.Icc 0 γ, |f u - g u| ≤ A * h u + E) :
    |(∫ u in (0:ℝ)..γ, f u) - (∫ u in (0:ℝ)..γ, g u)| ≤
      A * (∫ u in (0:ℝ)..γ, h u) + γ * E := by
  have hc : IntervalIntegrable (fun _ : ℝ => E) volume 0 γ := intervalIntegrable_const
  have hz := (hh.const_mul A).add hc
  have h₁ := intervalIntegral.integral_mono_on hγ (hf.sub hg) hz
    (fun u hu => (abs_le.mp (he u hu)).2)
  have h₂ := intervalIntegral.integral_mono_on hγ (hg.sub hf) hz
    (fun u hu => (abs_le.mp ((abs_sub_comm (g u) (f u)).trans_le (he u hu))).2)
  rw [intervalIntegral.integral_sub hf hg,intervalIntegral.integral_add (hh.const_mul A) hc,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,sub_zero,smul_eq_mul] at h₁
  rw [intervalIntegral.integral_sub hg hf,intervalIntegral.integral_add (hh.const_mul A) hc,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,sub_zero,smul_eq_mul] at h₂
  exact abs_le.mpr ⟨neg_le.mp (by rwa [neg_sub]),h₁⟩

def oldCost (γ : ℝ) (S : Finset Site) (P : Finset Site) : ℝ :=
  testedCost γ (earlier 0 P) (Charges.star γ) S - (chi γ)⁻¹^2

def splitCost (t γ : ℝ) (p : S) (P : Finset Site) : ℝ :=
  ∫ u in (0:ℝ)..γ, splitDensity t γ p P u

def localCost (γ : ℝ) (S : Finset Site) (d r : ℕ) (P : Finset Site) : ℝ :=
  finiteLocalCost γ (inner r P) d (Charges.star γ) (Charges.star γ) S

theorem old_project (W : PalmWeights (Finset Site)) (γ : ℝ) (p : S) (hp : p.val = 0) :
    project W S (oldCost γ S) = W.avg (oldCost γ S) := by
  apply project_eq
  intro P
  have h : pullback S (earlier 0 (S ∩ P)) = pullback S (earlier 0 P) := by
    ext z
    simp [pullback,mem_earlier,z.property]
  simp only [oldCost,testedCost_in γ _ p hp,h]

theorem local_project (W : PalmWeights (Finset Site)) (γ : ℝ) (p : S) (hp : p.val = 0)
    (hw : incidentEdges 0 ⊆ window S) (d r : ℕ) :
    project W S (localCost γ S d r) = W.avg (localCost γ S d r) := by
  apply project_eq
  intro P
  simp only [localCost,finiteLocalCost_eq γ _ d _ _ p hp hw,inner_project]

theorem split_project (W : PalmWeights (Finset Site)) (t γ : ℝ) (p : S) (hp : p.val = 0) :
    project W S (splitCost t γ p) = W.avg (splitCost t γ p) := by
  apply project_eq
  intro P
  have hs (u : ℝ) : splitDensity t γ p (S ∩ P) u = splitDensity t γ p P u := by
    have h : ∀ Q, splitDensity t γ p Q u = combine p (during t γ p u) Q :=
      fun Q => congrFun (split_combine t γ p hp u) Q
    simp only [h,combine,during,strength,mask,kept_project]
  simp only [splitCost,hs]

theorem Priced.integrated (g : Priced K C t γ S) (p : S) (hp : p.val = 0)
    (hw : incidentEdges 0 ⊆ window S) :
    let W := Cylinder.palmWeights g.nonneg g.sum 0
    |W.avg (oldCost γ S) - W.avg (splitCost t γ p)| ≤
      3*(C*relative t) * W.avg (localCost γ S (radius 455 t) (radius 445 t)) +
        γ * (64*toll t) := by
  intro W
  have hf (P) : IntervalIntegrable (original t γ p P) volume 0 γ :=
    old_integrable g.nonneg p _ _
  have hg (P) : IntervalIntegrable (splitDensity t γ p P) volume 0 γ :=
    restrictedDensity_integrable g.nonneg p hp _ _ _ _
  have hh (P) : IntervalIntegrable (earlyDensity t γ S P) volume 0 γ := by
    rw [earlyDensity,density_eq γ _ _ _ _ p hp hw]
    exact Price.integrable_localContact _ _ _ _ _ _ _ _ g.nonneg
  have he (P) : (∫ u in (0:ℝ)..γ, original t γ p P u) = oldCost γ S P :=
    old_eq P p hp _ _ (kept_union S _ _ P) g.nonneg
  have hi := integral_comparison g.nonneg (project_integrable W S hf) (project_integrable W S hg)
    (project_integrable W S hh) (g.densities p hp hw)
  rw [integral_project W S hf,integral_project W S hg,integral_project W S hh] at hi
  simp_rw [he] at hi
  rw [← old_project W γ p hp,← split_project W t γ p hp,← local_project W γ p hp hw]
  exact hi

end
end IsingLattice.Gest
