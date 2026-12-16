import Ising4D.formal.CriticalIsing

/-!
# Susceptibility from the finite spin law

Sum the row of the finite free spin covariance at the origin *before*
taking the volume limit. At zero field the one-point means vanish, so the
row uses the uncentred two-point functions. The extended-real identity
holds for every ferromagnetic inverse temperature. The real identity uses
the proved subcriticality criterion, and the spin row diverges at and
above the plus threshold.
-/

namespace IsingLattice
noncomputable section
open Finset Filter
open scoped Topology ENNReal

variable {β : ℝ}

/-- Free finite-volume spin susceptibility rooted at the origin.
The value on a set omitting the root is zero. -/
def spinRow (S : Finset Site) (β : ℝ) : ℝ := ∑ x ∈ S, spinPair S β 0 x

theorem spinPair_nonneg (S : Finset Site) (hβ : 0 ≤ β) (x y : Site) :
    0 ≤ spinPair S β x y := by
  by_cases h : x ∈ S ∧ y ∈ S
  · rw [spinPair_eq β h.1 h.2]
    exact finiteCorr_nonneg _ hβ _
  · rw [spinPair,dif_neg h]

theorem spinPair_mono (hβ : 0 ≤ β) (x y : Site) :
    Monotone (fun S => spinPair S β x y) := by
  intro S T h
  change spinPair S β x y ≤ spinPair T β x y
  by_cases hx : x ∈ S ∧ y ∈ S
  · rw [spinPair_eq β hx.1 hx.2,spinPair_eq β (h hx.1) (h hx.2)]
    exact finiteCorr_mono h hβ le_rfl _
  · rw [spinPair,dif_neg hx]
    exact spinPair_nonneg _ hβ _ _

theorem spinRow_nonneg (S : Finset Site) (hβ : 0 ≤ β) :
    0 ≤ spinRow S β := sum_nonneg fun x _ => spinPair_nonneg S hβ _ x

theorem spinRow_mono (hβ : 0 ≤ β) : Monotone (fun S => spinRow S β) := by
  intro S T h
  refine (sum_le_sum (s := S) (fun i _ => spinPair_mono hβ 0 i h)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg h fun _ _ _ => spinPair_nonneg T hβ _ _

theorem spinRow_sum (S : Finset Site) (hβ : 0 ≤ β) :
    ENNReal.ofReal (spinRow S β) = ∑ x ∈ S, ENNReal.ofReal (spinPair S β 0 x) :=
  ENNReal.ofReal_sum_of_nonneg fun _ _ => spinPair_nonneg S hβ _ _

/-- Every fixed partial sum of the limiting row is bounded by the
supremum of the finite spin rows. This justifies using the same domain
for all spins in a row, including when the answer is infinite. -/
theorem susceptibility_eq_spinRow (hβ : 0 ≤ β) :
    susceptibility β = ⨆ S : Finset Site, ENNReal.ofReal (spinRow S β) := by
  apply le_antisymm
  · rw [susceptibility,ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    have hlim := tendsto_finset_sum (f := fun x S => ENNReal.ofReal (spinPair S β 0 x))
      F (fun x _ => ENNReal.tendsto_ofReal (spinPair_tendsto hβ 0 x))
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop F] with S hS
    refine le_iSup_of_le S ?_
    rw [spinRow_sum S hβ]
    exact sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => bot_le
  · refine iSup_le fun S => ?_
    rw [spinRow_sum S hβ]
    apply le_trans _ (ENNReal.sum_le_tsum (f := fun x => ENNReal.ofReal (G β x)) S)
    apply sum_le_sum
    intro x _
    exact ENNReal.ofReal_le_ofReal (ge_of_tendsto (spinPair_tendsto hβ 0 x)
      ((eventually_ge_atTop S).mono fun _ h => spinPair_mono hβ 0 x h))

theorem spinRow_tendsto (hβ : 0 ≤ β) :
    Tendsto (fun S => ENNReal.ofReal (spinRow S β)) atTop (𝓝 (susceptibility β)) := by
  rw [susceptibility_eq_spinRow hβ]
  exact tendsto_atTop_iSup (fun _ _ h => ENNReal.ofReal_le_ofReal (spinRow_mono hβ h))

theorem spinRow_box_tendsto (hβ : 0 ≤ β) :
    Tendsto (fun r => ENNReal.ofReal (spinRow (box r) β)) atTop (𝓝 (susceptibility β)) :=
  (spinRow_tendsto hβ).comp tendsto_box

/-- The finite spin sum limit is real throughout the subcritical phase. -/
theorem spinRow_subcritical (hβ : 0 ≤ β) (hlt : β < betaC) :
    Tendsto (fun S => spinRow S β) atTop (𝓝 (chi β)) := by
  have hs := (free_summability hβ).mpr hlt
  have hlim := (ENNReal.tendsto_toReal ((susceptibility_finite hβ).mpr hlt)).comp
    (spinRow_tendsto hβ)
  simpa only [Function.comp_def,susceptibility_eq hβ hs,
    ENNReal.toReal_ofReal (spinRow_nonneg _ hβ),
    ENNReal.toReal_ofReal (zero_le_one.trans (chi_ge_one hβ hs))] using hlim

theorem spinRow_box_subcritical (hβ : 0 ≤ β) (hlt : β < betaC) :
    Tendsto (fun r => spinRow (box r) β) atTop (𝓝 (chi β)) :=
  (spinRow_subcritical hβ hlt).comp tendsto_box

/-- In the other phase the same real spin rows tend to positive infinity. -/
theorem spinRow_diverges (h : betaC ≤ β) :
    Tendsto (fun S => spinRow S β) atTop atTop := by
  have hβ := critical_point_bounds.1.le.trans h
  have ht : susceptibility β = ⊤ := by
    by_contra hn
    exact not_lt_of_ge h ((susceptibility_finite hβ).mp hn)
  have hl := spinRow_tendsto hβ
  rw [ht] at hl
  refine tendsto_atTop.mpr fun c => ?_
  filter_upwards [(tendsto_order.mp hl).1 (ENNReal.ofReal c) ENNReal.ofReal_lt_top] with S hS
  exact le_of_not_gt fun hb => not_lt_of_ge (ENNReal.ofReal_le_ofReal hb.le) hS

theorem spinRow_box_diverges (h : betaC ≤ β) :
    Tendsto (fun r => spinRow (box r) β) atTop atTop :=
  (spinRow_diverges h).comp tendsto_box

end
end IsingLattice
