import Ising4D.formal.GestEdge
import Ising4D.formal.GestIntegral

/-!
# Summing the fixed-parameter estimate at the marked site
-/

namespace IsingLattice.Gest
noncomputable section
open IsingCurrent Price Charges Cylinder Depleted Finset Thermal Narrow
open scoped Classical

variable {S : Finset Site} {γ t C K : ℝ}

def combine (p : S) (F : S → S → Finset Site → ℝ) (P : Finset Site) : ℝ :=
  ∑ e, speed (spinGraph S) p e * (2 * F ((spinGraph S).left e) ((spinGraph S).right e) P)

theorem project_combine (W : PalmWeights (Finset Site)) (p : S)
    (F : S → S → Finset Site → ℝ) :
    project W S (combine p F) =
      ∑ e, speed (spinGraph S) p e *
        (2 * project W S (F ((spinGraph S).left e) ((spinGraph S).right e))) := by
  rw [show combine p F = (fun P => ∑ e, speed (spinGraph S) p e *
      (2 * F ((spinGraph S).left e) ((spinGraph S).right e) P)) from rfl]
  rw [project_sum W S univ (fun e P => speed (spinGraph S) p e *
    (2 * F ((spinGraph S).left e) ((spinGraph S).right e) P))]
  simp only [project_mul]

set_option maxRecDepth 4096 in
theorem combine_bound (W : PalmWeights (Finset Site)) (p : S) (hp : p.val = 0)
    (F H Z : S → S → Finset Site → ℝ) (A E : ℝ) (he : 0 ≤ E)
    (h : ∀ a b : S, l1 a.val ≤ 1 → l1 b.val ≤ 1 →
      |project W S (F a b) - project W S (H a b)| ≤ A * project W S (Z a b) + E) :
    |project W S (combine p F) - project W S (combine p H)| ≤
      A * project W S (combine p Z) + 16*E := by
  rw [project_combine,project_combine,project_combine,← sum_sub_distrib]
  have hb : (∑ e, speed (spinGraph S) p e * (2*E)) ≤ 16*E := by
    rw [← sum_mul]
    exact (mul_le_mul_of_nonneg_right (speed_le p) (by positivity : 0 ≤ 2*E)).trans_eq (by ring)
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (add_le_add le_rfl hb))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  by_cases hh : incident (spinGraph S) {p} e
  · obtain ⟨ha,hb⟩ := incident_ends ((incident_in p hp e).mp hh)
    have ht := h ((spinGraph S).left e) ((spinGraph S).right e) ha hb
    simp only [Price.speed,if_pos hh,one_mul,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [ht]
  · simp [Price.speed,hh]

def original (t γ : ℝ) (p : S) (P : Finset Site) : ℝ → ℝ :=
  oldDensity γ p (pullback S (kept (radius 385 t) (radius 330 t) P))
    (pullback S (middle (radius 385 t) (radius 330 t) P))

def splitDensity (t γ : ℝ) (p : S) (P : Finset Site) (u : ℝ) : ℝ :=
  restrictedDensity γ p (inner (radius 385 t) P) (far (radius 330 t) P)
    u (radius 395 t) (wall t)

def earlyDensity (t γ : ℝ) (S : Finset Site) (P : Finset Site) : ℝ → ℝ :=
  density γ (inner (radius 445 t) P) (radius 455 t) (Charges.star γ) (Charges.star γ) S

theorem split_combine (t γ : ℝ) (p : S) (hp : p.val = 0) (u : ℝ) :
    (fun P => splitDensity t γ p P u) = combine p (during t γ p u) := by
  funext P
  rw [splitDensity,restrictedDensity_eq γ p hp]
  rfl

theorem early_combine (t γ : ℝ) (p : S) (hp : p.val = 0) (hw : incidentEdges 0 ⊆ window S)
    (u : ℝ) : (fun P => earlyDensity t γ S P u) =
      combine p (fun a b => early γ p u a b (radius 455 t) (radius 445 t)) := by
  funext P
  rw [earlyDensity,density_eq γ _ _ _ _ p hp hw]
  simp only [localContact,← two_mul]
  rfl

theorem Priced.densities (g : Priced K C t γ S) (p : S) (hp : p.val = 0)
    (hw : incidentEdges 0 ⊆ window S) (u : ℝ) (hu : u ∈ Set.Icc 0 γ) :
    let W := Cylinder.palmWeights g.nonneg g.sum 0
    |project W S (fun P => original t γ p P u) - project W S (fun P => splitDensity t γ p P u)| ≤
      3*(C*relative t) * project W S (fun P => earlyDensity t γ S P u) + 64*toll t := by
  intro W
  rw [split_combine t γ p hp u,early_combine t γ p hp hw u,show (64:ℝ)*toll t =
    16*(4*toll t) by ring]
  exact combine_bound W p hp (before t γ p u) (during t γ p u)
    (fun a b => early γ p u a b (radius 455 t) (radius 445 t)) _ _
      (mul_nonneg (by norm_num) g.valid.toll_pos.le) fun a b ha hb =>
        g.edge p hp a b ha hb u hu

end
end IsingLattice.Gest
