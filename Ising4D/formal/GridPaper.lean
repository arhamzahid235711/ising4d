import Ising4D.formal.GridIncident
import Ising4D.formal.GridReal

/-!
# Transmission across an annulus in the original lattice model

The parameters are fixed before the temperature. The terminal rule
uses the undepleted two-point function at the same temperature. The
test can read the terminal label with the two count restrictions
jointly. The bound is absolute and includes zero-mass cases.
-/

namespace IsingLattice.Grid

noncomputable section

open MeasureTheory IsingCurrent Real Filter Cylinder Cylinder.Modified
open scoped Classical Topology

/-- Theorem gap in proofs/mixing.tex. The centre o may be arbitrary.
Take o = 0 to obtain the paper's convention. The TV norm uses Z = 1.
Only the test on the diagonal must be measurable since it determines
the entire test by splicing the two disjoint restrictions. -/
theorem paper_gap {d ε c₀ C₀ c₂ : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (hc : 0 < c₀) (hC : 0 ≤ C₀) (hc₂ : 0 < c₂) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧
    ∀ᶠ t in 𝓝[>] 0, ∀ (r N : ℝ) (o a b : Site) (h : Site → ℝ)
      (J L D : Edge → ℝ) (X Y : Set Site),
      2 ≤ r → r < N → N ≤ rho₂ t → d * (log N)^ε ≤ gap r N →
      (maxRadius (a-o):ℝ) ≤ r →
      (b = o ∨ c₂ * gap r N ≤ log (N / (1+(maxRadius (b-o):ℝ)))) →
      PaperRule (betaC-t) o N c₀ C₀ h →
      PaperChanges (betaC-t) o r N J L D X Y →
      ∀ (Z : ℝ) (f : Site → Counts Edge → Counts Edge → ℝ),
        Measurable (fun p : EndpointSpace => f p.1 p.2 p.2) →
        (∀ y, PairObserves (interior o r) (exterior o N) (f y)) →
        (∀ y u v, |f y u v| ≤ Z) →
        |(∫ p, f p.1 p.2 p.2 ∂terminal D (X ∪ Y) a h) -
          ∫ p, f p.2.1 p.1.2 p.2.2
            ∂(terminal J X a (fun _ => (chi (betaC-t))⁻¹)).prod (terminal L Y b h)| ≤
          Z * (C * exp (-(c*(gap r N)^((1:ℝ)/4)))) := by
  have hmin := lt_min zero_lt_one hc₂
  obtain ⟨C,h₁,hcomp⟩ := scale_price (inv_pos.mpr hd) hε hc hC hmin
  refine ⟨marginRate (min 1 c₂),C,marginRate_pos hmin,h₁,?_⟩
  filter_upwards [hcomp,self_mem_nhdsWithin,
    (eventually_le_nhds critical_point_bounds.1).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))]
    with t ht ht' hβ r N o a b h J L D X Y hr hN hρ hg ha hb hu hv Z f hf hw hz
  change 0 < t at ht'
  have hγ := sub_nonneg.mpr hβ
  have hs := summable_of_lt_betaC hγ (sub_lt_self _ ht')
  have hgap : (log N)^ε ≤ d⁻¹ * gap r N := (le_inv_mul_iff₀ hd).mpr hg
  have hmove : min 1 c₂ * gap r N ≤ log (N / (1+(maxRadius (b-o):ℝ))) := by
    rcases hb with rfl | hb
    · simp only [sub_self,maxRadius_zero,Nat.cast_zero,add_zero,div_one]
      refine (mul_le_of_le_one_left (gap_pos hr hN).le
        (min_le_left _ _)).trans ((min_le_right _ _).trans ?_)
      exact half_le_self (log_nonneg (by linarith))
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (gap_pos hr hN).le).trans hb
  have hw' := (hu.admissible hγ (hr.trans hN.le) hC le_rfl).row hγ hs
  exact (ht o h hr hN hρ hgap hmove hu).incident hs (hw' a) (hw' b) hv
    (by linarith) hN ha le_rfl f hf hw hz

end
end IsingLattice.Grid
