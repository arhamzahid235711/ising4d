import Ising4D.formal.GestFactor
import Ising4D.formal.GestDensity

/-!
# Integrating the two-arm annulus comparison

For equal terminal weights both orderings contribute the same term
on each incident edge. Each two-arm comparison costs at most 2δ.
There are at most eight edges and the integration interval has length β.
-/

namespace IsingLattice.Gest

noncomputable section

open IsingCurrent Price Detector Charges Cylinder Depleted Finset Filter MeasureTheory Thermal Narrow
open scoped Classical Topology

variable {S : Finset Site} {β u δ : ℝ}

set_option maxRecDepth 4096 in
theorem density_factor (p a' b' : S) (hp : p.val = 0) (hw : incidentEdges 0 ⊆ window S)
    (X W : Set Site) (d : ℕ) (C : Cut) (hδ : 0 ≤ δ)
    (h : ∀ a b : S, spinRadius S a ≤ 1 → spinRadius S b ≤ 1 →
      |Price.restricted (spinGraph S) (Modified.profile (varied β u (X ∪ W)) S) a b
           (masked S (X ∪ W) a (Charges.star β)) (masked S (X ∪ W) b (Charges.star β))
           (spinRadius S) d C -
        Price.localJ (spinGraph S) (Modified.profile (varied β u X) S) a b
           (masked S X a (Charges.star β)) (masked S X b (Charges.star β)) (spinRadius S) d *
            exterior S β W a' b' C| ≤ 2*δ) :
    |restrictedDensity β p X W u d C - density β X d (Charges.star β) (Charges.star β) S u *
      exterior S β W a' b' C| ≤ 32*δ := by
  rw [restrictedDensity,density_eq β X d _ _ p hp hw,localContact,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans
    (b := ∑ e, Price.speed (spinGraph S) p e * (2*(2*δ))) ?_ ?_)
  · apply sum_le_sum
    intro e _
    by_cases he : incident (spinGraph S) {p} e
    · obtain ⟨ha,hb⟩ := incident_ends ((incident_in p hp e).mp he)
      have hh := h ((spinGraph S).left e) ((spinGraph S).right e)
        ((maxRadius_le_l1 _).trans ha) ((maxRadius_le_l1 _).trans hb)
      simp only [Price.speed,if_pos he,one_mul,← two_mul,nearby,← varies_in β u X p hp]
      rw [mul_assoc,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left hh (by norm_num)
    · simp [Price.speed,he]
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (speed_le p) (by positivity : 0 ≤ 2*(2*δ))).trans_eq (by ring)

theorem deep_integral (P : ℕ) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s : ℝ, 0 < s → s ≤ t →
    ∀ᶠ S : Finset Site in atTop, ∀ {X W : Set Site} {p a' b' : S} {C : Cut} {d : ℕ},
      let β := betaC-s
      p.val = 0 → (∀ x ∈ X, maxRadius x ≤ radius 385 t) →
      (∀ x ∈ W, radius 330 t < maxRadius x) → d ≤ radius 395 t → radius 320 t ≤ C.m →
      spinRadius S a' ≤ radius 350 t → spinRadius S b' ≤ radius 350 t →
      |(∫ u in (0:ℝ)..β, restrictedDensity β p X W u d C) -
         finiteLocalCost β X d (Charges.star β) (Charges.star β) S * exterior S β W a' b' C| ≤
        32*β*(1/T t^P) := by
  filter_upwards [PalmEstimate.CutoffRange.eventually,deep_factor P,
      radius_bounds (a := 350) (by norm_num)] with t ht hf hr s hs hst
  have hβ := sub_nonneg.mpr (hst.trans ht.2.1.le)
  have hδ : 0 ≤ 1/T t^P := by have := ht.pos; positivity
  have h1 := (by decide : 1 ≤ 2).trans hr.1
  filter_upwards [hf s hs hst,eventually_window (incidentEdges 0)] with S hS hw X W p a b C d
  intro β hp hx ho hd hc ha hb
  have hI : IntervalIntegrable (density β X d (Charges.star β) (Charges.star β) S) volume 0 β := by
    rw [density_eq β X d _ _ p hp hw]
    exact integrable_localContact _ _ _ _ _ _ _ _ hβ
  rw [finiteLocalCost,← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_sub (restrictedDensity_integrable hβ p hp X W d C)
      (hI.mul_const (exterior S β W a b C)),← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 32*(1/T t^P))
    (fun u hu => ?_)).trans_eq ?_
  · rw [Set.uIoc_of_le hβ] at hu
    rw [Real.norm_eq_abs]
    refine density_factor p a b hp hw X W d C hδ ?_
    exact fun z y hz hy => hS (Set.Ioc_subset_Icc_self hu) hx ho hd hc
      (hz.trans h1) (hy.trans h1) ha hb
  rw [sub_zero,abs_of_nonneg hβ]
  ring

end
end IsingLattice.Gest
