import Ising4D.formal.EarlyLimit
import Ising4D.formal.NeutralRate

/-!
# Quantitative neutral errors for the two detectors

Both false positives and both middle annuli are estimated on the
graphs on which they occur. A crossing in a source complement uses
two zero-source currents with the same sites erased in both copies.
The middle-annulus bound retains both source factors until summation.
-/

namespace IsingLattice.FreeEndpoint

noncomputable section

open IsingCurrent Detector IsingCurrent.Endpoint Finset Filter
open scoped Classical

/-- A pair of cross sections and the three one-scale hypotheses.
These refer only to homogeneous spin envelopes. -/
structure Ready (β B : ℝ) (C : Cut) : Prop where
  inner : CrossingReady β B C.m
  middle : CrossingReady β B C.l
  outer : CrossingReady β B C.M
  firstGap : 32*C.m ≤ C.l
  nextGap : 32*C.l ≤ C.M
  firstSection : C.u = 2*C.l
  lastSection : C.v = C.M/2

theorem ready_eventually {β A B c : ℝ} (h : SharpEnvelope β A B c) :
    ∃ m₀ : ℕ, ∀ C : Cut, m₀ ≤ C.m → 32*C.m ≤ C.l → 32*C.l ≤ C.M →
      C.u = 2*C.l → C.v = C.M/2 → Ready β B C := by
  obtain ⟨m₀,hm⟩ := eventually_atTop.mp (eventually_crossingReady h)
  refine ⟨m₀,fun C h₀ h₁ h₂ hu hv =>
    ⟨hm _ h₀,hm _ (by omega),hm _ (by omega),h₁,h₂,hu,hv⟩⟩

def crossRate (B I : ℝ) (m M : ℕ) : ℝ :=
  neutralFactor B I * ((m : ℝ)^2 * crossingLog m * crossingLog M / (M : ℝ)^2)

def defectRate (B I : ℝ) (C D : Cut) : ℝ :=
  2*crossRate B I C.m C.l + crossRate B I C.l C.M + crossRate B I D.l D.M

variable {β B I : ℝ}

theorem crossRate_nonneg (hB : 0 ≤ B) (hI : 0 ≤ I) {m M : ℕ}
    (hm : CrossingReady β B m) (hM : CrossingReady β B M) : 0 ≤ crossRate B I m M := by
  have hl := zero_le_one.trans hm.log_one
  have hl' := zero_le_one.trans hM.log_one
  exact mul_nonneg (neutralFactor_nonneg hB hI) (by positivity)

theorem offCost_rate (hβ : 0 ≤ β) (hB : 0 ≤ B) (hI : 0 ≤ I)
    (hIR : InfraredMajorant β I) (C : Cut) (hC : Ready β B C)
    (S : Finset Site) (a : S) (K : Set S) :
    offCost (spinGraph S) (eraseSites (spinGraph S) K (fun _ => β)) (spinRadius S) C a ≤
      crossRate B I C.m C.l := by
  let j := eraseSites (spinGraph S) K (fun _ => β)
  have hj : ∀ e, 0 ≤ j e := eraseSites_nonneg _ _ _ (fun _ => hβ)
  have hu : ∀ e, j e ≤ β := by
    intro e
    unfold j eraseSites eraseBonds replaceOn
    split
    · exact hβ
    · exact le_rfl
  have h := neutral_rate hβ hB hI hIR C.m C.l hC.inner hC.middle hC.firstGap S
    j j hj hu hj hu (fun _ _ => rfl) a a a a
  rw [pair_self,correlation_zero _ _ hj,one_mul,one_mul] at h
  exact h

theorem middleCost_rate (hβ : 0 ≤ β) (hB : 0 ≤ B) (hI : 0 ≤ I)
    (hIR : InfraredMajorant β I) (C : Cut) (hC : Ready β B C)
    (S : Finset Site) (a b x y : S) :
    middleCost (spinGraph S) (spinRadius S) (fun _ => β) C a x b y ≤
      correlation (spinGraph S) (fun _ => β) (pair a x) *
      correlation (spinGraph S) (fun _ => β) (pair b y) * crossRate B I C.l C.M := by
  rw [middleCost,hC.firstSection,hC.lastSection]
  exact neutral_rate hβ hB hI hIR C.l C.M hC.middle hC.outer hC.nextGap S
    (fun _ => β) (fun _ => β) (fun _ => hβ) (fun _ => le_rfl)
    (fun _ => hβ) (fun _ => le_rfl) (fun _ _ => rfl) a x b y

theorem bad_rate (hβ : 0 ≤ β) (hs : Summable (G β)) (hB : 0 ≤ B) (hI : 0 ≤ I)
    (hIR : InfraredMajorant β I) (C D : Cut) (hC : Ready β B C) (hD : Ready β B D)
    (S : Finset Site) (a b : S) :
    massAt (spinGraph S) (fun _ => β) (chi β)⁻¹ a b
      (Bad (spinGraph S) (spinRadius S) C D a b) ≤
      defectRate B I C D +
      detourMass (spinGraph S) (spinRadius S) (fun _ => β) (chi β)⁻¹ a C D +
      detourMass (spinGraph S) (spinRadius S) (fun _ => β) (chi β)⁻¹ b C D := by
  have hg := hC.firstGap
  exact bad_cost _ _ _ _ a b (spinRadius_height S) C D (by omega) (fun _ => hβ)
    (inv_nonneg.mpr (chi_pos hβ hs).le) (row_bound hβ hs S a) (row_bound hβ hs S b)
    (crossRate_nonneg hB hI hC.inner hC.middle) (crossRate_nonneg hB hI hC.middle hC.outer)
    (crossRate_nonneg hB hI hD.middle hD.outer) (offCost_rate hβ hB hI hIR C hC S a)
    (offCost_rate hβ hB hI hIR C hC S b) (middleCost_rate hβ hB hI hIR C hC S a b)
    (middleCost_rate hβ hB hI hIR D hD S a b)

theorem later_rate (hβ : 0 ≤ β) (hs : Summable (G β)) (hB : 0 ≤ B) (hI : 0 ≤ I)
    (hIR : InfraredMajorant β I) (D : Cut) (hD : Ready β B D)
    (S : Finset Site) (c d : S) :
    massAt (spinGraph S) (fun _ => β) (chi β)⁻¹ c d (Exterior (spinGraph S) (spinRadius S) D)
      ≤ 1 - finiteApart β S c d (fun _ => 1) + 2 * crossRate B I D.m D.l := by
  have hg := hD.firstGap
  rw [finiteApart_in hβ S c d]
  exact exterior_cost _ _ _ (embedSites S) _ c d (spinRadius_height S) D (by omega)
    (fun _ => hβ) (full_mass_bound hβ hs S c d) (crossRate_nonneg hB hI hD.inner hD.middle)
    (offCost_rate hβ hB hI hIR D hD S c) (offCost_rate hβ hB hI hIR D hD S d)

end
end IsingLattice.FreeEndpoint
