import Ising4D.formal.PalmAnnulus
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# One lower-tail step for the common-site count

Keep the true count test in the unconditioned joint law. An
annular transform at one fixed parameter already supplies the
needed small-count factor. The additive comparison error is never
divided by the probability of a previous small count.
-/

namespace IsingLattice.PalmEstimate

open IsingCurrent Finset
open scoped Classical
noncomputable section

variable {β a D u v s δ : ℝ} {L r U : ℕ}

def below (u x : ℝ) : ℝ := if x ≤ u then 1 else 0

def small (β : ℝ) (A : Finset Site) (u : ℝ) : ℝ :=
  mean β (fun P => below u (commonCount A P))

theorem below_bounds (u x : ℝ) : 0 ≤ below u x ∧ below u x ≤ 1 := by
  unfold below
  split <;> simp

theorem small_bounds (hβ : 0 ≤ β) (hG : Summable (G β)) (A : Finset Site) (u : ℝ) :
    0 ≤ small β A u ∧ small β A u ≤ 1 := by
  refine ⟨tsum_nonneg fun P => mul_nonneg (commonLaw_nonneg hβ 0 P)
    (below_bounds _ _).1, ?_⟩
  exact hasSum_le (fun P => mul_le_of_le_one_right (commonLaw_nonneg hβ 0 P)
    (below_bounds _ _).2) (integrable_unit hβ hG _ (fun P => below_bounds _ _)).hasSum
      (commonLaw_mass hβ hG 0)

theorem small_mono (hβ : 0 ≤ β) (hG : Summable (G β))
    {A B : Finset Site} (h : A ⊆ B) (u : ℝ) :
    small β B u ≤ small β A u := by
  have ht (X : Finset Site) :=
    (integrable_unit hβ hG (fun P => below u (commonCount X P))
      (fun _ => below_bounds _ _)).hasSum
  refine hasSum_le (fun P => mul_le_mul_of_nonneg_left ?_ (commonLaw_nonneg hβ 0 P)) (ht B) (ht A)
  by_cases hx : commonCount B P ≤ u
  · simp [below,hx,(commonCount_mono h P).trans hx]
  · rw [below,if_neg hx]
    exact (below_bounds _ _).1

theorem small_joint (hβ : 0 ≤ β) (hG : Summable (G β))
    (hl : L ≤ U) (hm : CountTV β L r U δ) (u : ℝ) :
    small β (box U) u ≤ small β (box L) u * small β (radialBand r U) u + δ := by
  let Z := radialBand r U
  let F (P : PalmPair) := below u (commonCount (box L) P) * below u (commonCount Z P)
  have hu (x : ℝ) (_ : 0 ≤ x) : |below u x| ≤ 1 :=
    (abs_of_nonneg (below_bounds _ _).1).trans_le (below_bounds _ _).2
  have hF (P : PalmPair) : 0 ≤ F P ∧ F P ≤ 1 := by
    have h := below_bounds u (commonCount (box L) P)
    have k := below_bounds u (commonCount Z P)
    exact ⟨mul_nonneg h.1 k.1,mul_le_one₀ h.2 k.1 k.2⟩
  have hd : small β (box U) u ≤ mean β F := by
    have ht := integrable_unit hβ hG (fun P => below u (commonCount (box U) P))
      (fun _ => below_bounds _ _)
    refine hasSum_le (fun P => mul_le_mul_of_nonneg_left ?_ (commonLaw_nonneg hβ 0 P))
      ht.hasSum (integrable_unit hβ hG F hF).hasSum
    by_cases hx : commonCount (box U) P ≤ u
    · have hk : commonCount Z P ≤ u := (commonCount_mono sdiff_subset P).trans hx
      simp [F,below,hx,hk,(commonCount_mono (box_mono hl) P).trans hx]
    · rw [below,if_neg hx]
      exact (hF P).1
  have hk : |mean β F - small β (box L) u * small β Z u| ≤ δ :=
    count_covariance hβ hG hm (below u) (below u) hu hu
  exact hd.trans (by linarith only [(abs_le.mp hk).2])

private theorem exp_neg_one_lower : (1:ℝ)/3 ≤ Real.exp (-1) := by
  have hx := Real.add_one_le_exp (-(1:ℝ)/6)
  have hp := pow_le_pow_left₀ (show 0 ≤ -(1:ℝ)/6+1 by norm_num) hx 6
  rw [← Real.exp_nat_mul] at hp
  norm_num at hp
  linarith

theorem small_markov (hβ : 0 ≤ β) (hG : Summable (G β)) (A : Finset Site)
    (hs : 0 ≤ s) (hu : s*u ≤ 1) :
    small β A u ≤ 3*transform β A s := by
  have h := integrable_unit hβ hG (fun P => below u (commonCount A P))
    (fun _ => below_bounds _ _)
  rw [transform,← mean_const_mul]
  refine hasSum_le (fun P => mul_le_mul_of_nonneg_left ?_ (commonLaw_nonneg hβ 0 P))
    h.hasSum ((integrable_unit hβ hG _ (expTest_bounds hs A)).const_mul _).hasSum
  unfold below
  split
  · rename_i hx
    have ht : Real.exp (-1) ≤ expTest A s P :=
      Real.exp_le_exp.mpr (neg_le_neg ((mul_le_mul_of_nonneg_left hx hs).trans hu))
    linarith only [ht,exp_neg_one_lower]
  · exact mul_nonneg (by norm_num) (expTest_bounds hs A P).1

theorem annulus_small_curve (hD : 0 < D) (hv : 0 ≤ v) (hg : 4*D*v ≤ 9) :
    annulusCurve v D ≤ 19/D^2 := by
  have h₁ := denom_pos zero_le_one hD.le
  have h₂ := denom_pos hv hD.le
  have ht : denom v D / denom 1 D * D ≤ 17/4 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ h₁]
    have hh : denom v D ≤ 17/8 := by unfold denom; linarith only [hg]
    unfold denom at hh ⊢
    linarith only [mul_le_mul_of_nonneg_right hh hD.le,hD]
  rw [annulusCurve,le_div_iff₀ (sq_pos_of_pos hD),← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) ht 2).trans (by norm_num)

/-- The clock v may use any actual inner and outer radii satisfying
the ratio inequality. The parameter D is dimensionless. -/
theorem annulus_small (hβ : 0 ≤ β) (hG : Summable (G β))
    (ha : 0 < a) (hD : 0 < D) (hu : D*u ≤ a) (hg : 4*D*clock β a r ≤ 9)
    (hm : |transform β (radialBand r U) (D/a) - annulusCurve (clock β a r) D| ≤ 1/D^2) :
    small β (radialBand r U) u ≤ 60/D^2 := by
  have ht : (D/a)*u ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_one ha]
    exact hu
  refine le_trans (small_markov hβ hG _ (div_nonneg hD.le ha.le) ht) ?_
  linarith only [(abs_le.mp hm).2,annulus_small_curve hD (clock_nonneg β ha r) hg,
    show 60/D^2 = 3*(19/D^2 + 1/D^2) by ring]

theorem annulus_small_of_mesh {n : ℕ} {R : ℕ → ℕ} {d : ℝ}
    (hβ : 0 ≤ β) (hG : Summable (G β)) (ha : 0 < a)
    (hd : 0 < d) (hda : d ≤ a) (hD : 0 < D) (hn : (n:ℝ)*d ≤ a)
    (hR : Monotone R) (ht : weightSum β (box (R (n+1))) = a)
    (hstart : weightSum β (box (R 1)) ≤ 3*d) (h : Mesh β a d R n)
    (hout : ∀ i < n, CountTV β (R i) (R (i+1)) (R (n+1)) (d/a)) (hr : r ≤ R (n+1))
    (hu : D*u ≤ a) (hg : 4*D*clock β a r ≤ 9)
    (he : 21100*(d/a)*(1+D)^4 ≤ 1/D^2) :
    small β (radialBand r (R (n+1))) u ≤ 60/D^2 :=
  annulus_small hβ hG ha hD hu hg
    ((mesh_annulus hβ hG ha hd hda hD.le hn hR ht hstart h hout hr).trans he)

end
end IsingLattice.PalmEstimate
