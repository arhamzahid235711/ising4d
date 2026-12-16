import Ising4D.formal.PlusComparison
import Ising4D.formal.FreeLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Critical point from plus spins and the susceptibility target

The critical point is defined from the plus-boundary *spin* expectation.
The free correlation and its extended nonnegative sum were defined
independently. Real sums are used for the susceptibility only in the
summable phase. The final proposition is a specification, with no claim
here about the existence of a logarithmic amplitude.
-/

namespace IsingLattice
noncomputable section
open Filter
open scoped Topology

def spontaneous (β : ℝ) : ℝ := ⨅ S : Finset Site, plusMag S β

theorem plusMag_bdd {β : ℝ} (hβ : 0 ≤ β) :
    BddBelow (Set.range (fun S => plusMag S β)) :=
  ⟨0, by rintro _ ⟨S,rfl⟩; exact plusMag_nonneg S hβ⟩

theorem plusMag_tendsto {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun S => plusMag S β) atTop (𝓝 (spontaneous β)) :=
  tendsto_atTop_ciInf (plusMag_antitone hβ) (plusMag_bdd hβ)

theorem plusBox_tendsto {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun r => plusMag (box r) β) atTop (𝓝 (spontaneous β)) :=
  (plusMag_tendsto hβ).comp tendsto_box

theorem spontaneous_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ spontaneous β :=
  le_ciInf (fun S => plusMag_nonneg S hβ)

theorem spontaneous_le (S : Finset Site) {β : ℝ} (hβ : 0 ≤ β) :
    spontaneous β ≤ plusMag S β := ciInf_le (plusMag_bdd hβ) S

theorem spontaneous_mono {β γ : ℝ} (hβ : 0 ≤ β) (hbg : β ≤ γ) :
    spontaneous β ≤ spontaneous γ :=
  le_ciInf (fun S => (spontaneous_le S hβ).trans (plusMag_mono S hβ hbg))

def ordered : Set ℝ := {β | 0 ≤ β ∧ 0 < spontaneous β}

/-- Use the real infimum together with a proof that the ordered phase
is nonempty whenever a nondegenerate threshold is needed. -/
def betaC : ℝ := sInf ordered

theorem ordered_bdd : BddBelow ordered := ⟨0,fun _ h => h.1⟩

theorem betaC_le {β : ℝ} (hβ : 0 ≤ β) (hm : 0 < spontaneous β) : betaC ≤ β :=
  csInf_le ordered_bdd ⟨hβ,hm⟩

theorem spontaneous_zero_of_lt {β : ℝ} (hβ : 0 ≤ β) (hlt : β < betaC) :
    spontaneous β = 0 :=
  le_antisymm (le_of_not_gt fun h => not_le_of_gt hlt (betaC_le hβ h)) (spontaneous_nonneg hβ)

theorem spontaneous_pos_of_gt {β : ℝ} (hne : ordered.Nonempty) (hgt : betaC < β) :
    0 < spontaneous β := by
  obtain ⟨α,ha,hab⟩ := exists_lt_of_csInf_lt hne hgt
  exact ha.2.trans_le (spontaneous_mono ha.1 hab.le)

/-- The leading equivalent in the manuscript. The extra conjuncts state
the mathematical domain of the real susceptibility explicitly. -/
def MainLaw : Prop :=
  ordered.Nonempty ∧ 0 < betaC ∧
  (∀ β : ℝ, 0 ≤ β → β < betaC → Summable (G β)) ∧
  ∃ A : ℝ, 0 < A ∧
    Tendsto (fun t : ℝ => t * (Real.log (1/t)) ^ (-(1 : ℝ)/3) * chi (betaC - t))
      (𝓝[>] 0) (𝓝 A)

end
end IsingLattice
