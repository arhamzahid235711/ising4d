import Ising4D.formal.GridFit
import Ising4D.formal.PalmObserved
import Ising4D.formal.PalmArmGap

/-!
# The ordinary Palm law at a stretched exponential price

The cylinder theorem passes the finite comparison through the
free limit, with the actual two observations on one current.
Its threshold is uniform in every finite observation window.
-/

namespace IsingLattice.Grid

noncomputable section

open Real Filter PalmEstimate Cylinder
open scoped Classical Topology

variable {n₀ : ℕ} {b A ε K : ℝ}

theorem ordinary_exterior (hd : DP13 n₀ b) (h₀ : 1 ≤ n₀) (hb : 0 < b)
    (hA : 0 < A) (hε : 0 < ε) :
    ∃ J₀ : ℝ, ∀ {l M : ℕ} {t : ℝ}, 0 < t → t ≤ betaC/2 → Cutoff t M →
      ∀ (hβ : 0 ≤ betaC-t) (hs : Summable (G (betaC-t))),
        1 ≤ l → l < M → J₀ ≤ log M → (log M)^ε ≤ A*logGap l M →
          ∀ D : Finset Site, ExteriorTV hβ hs D l M (logPrice l M) := by
  obtain ⟨_,_,s⟩ := ceiling_of_dp hd h₀ hb
  obtain ⟨J₀,hJ⟩ := s.ordinary_gap hA hε
  refine ⟨J₀,?_⟩
  intro l M t ht ht' hm hβ hs hl hM hj hg
  exact ((hJ 0 ht ht' hm hl hM hj hg).palm hβ).exterior hβ hs

/-- The input ExpArm for the Palm moment and lower-tail estimates.
All constants are chosen before the temperature and the radius U. -/
theorem exp_arm (hd : DP13 n₀ b) (h₀ : 1 ≤ n₀) (hb : 0 < b)
    (hε : 0 < ε) (hK : 0 ≤ K) :
    ∃ B₀ : ℝ, ∀ {t : ℝ} {U : ℕ} {H B : ℝ}, 0 < t → t ≤ betaC/2 → Cutoff t U →
      1 ≤ H → B₀ ≤ B → ∀ (hβ : 0 ≤ betaC-t) (hs : Summable (G (betaC-t))),
        ExpArm hβ hs H B ε K decayRate U := by
  have hA := gapCost_pos hK
  obtain ⟨B₀,hJ⟩ := ordinary_exterior hd h₀ hb
    (show 0 < 5*gapCost K by positivity) hε
  refine ⟨B₀,?_⟩
  intro t U H B ht ht' hcut hH hB hβ hs l M hl hM hu hj hg
  apply Eventually.of_forall
  intro D F hF
  have hx := hJ ht ht' (hcut.restrict ht.le hu) hβ hs
    (show 1 ≤ l by omega) hM (hB.trans hj) hg D F hF
  exact hx.trans (le_mul_of_one_le_left (exp_pos _).le hH)

end
end IsingLattice.Grid
