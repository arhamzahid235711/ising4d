import Ising4D.formal.GestExterior
import Ising4D.formal.PinIncident

/-!
# Integrability of the joint detector under incident-bond interpolation

The exterior detector can see each colour separately. A majorant at
the homogeneous profile gives continuity even for this joint test,
including both endpoints of the interval and arbitrary erased bonds.
-/

namespace IsingLattice.Gest

noncomputable section

open IsingCurrent Price Detector ConnectedHit Charges Cylinder Depleted Finset MeasureTheory
open scoped Classical

variable {S : Finset Site} {β : ℝ}

def restrictedDensity (β : ℝ) (p : S) (X W : Set Site) (u : ℝ) (d : ℕ) (C : Cut) : ℝ :=
  ∑ e : bonds S, speed (spinGraph S) p e *
    (2 * Price.restricted (spinGraph S) (Modified.profile (varied β u (X ∪ W)) S)
      ((spinGraph S).left e) ((spinGraph S).right e)
      (masked S (X ∪ W) ((spinGraph S).left e) (Charges.star β))
      (masked S (X ∪ W) ((spinGraph S).right e) (Charges.star β)) (spinRadius S) d C)

theorem restrictedDensity_eq (β : ℝ) (p : S) (hp : p.val = 0)
    (X W : Set Site) (u : ℝ) (d : ℕ) (C : Cut) :
    restrictedDensity β p X W u d C =
      ∑ e : bonds S, speed (spinGraph S) p e *
        (2 * Price.restricted (spinGraph S)
          (eraseSites (spinGraph S) (pullback S (X ∪ W)) (incidentPath (spinGraph S) β p u))
          ((spinGraph S).left e) ((spinGraph S).right e)
          (terminalWeight (palmWeight S β) (pullback S (X ∪ W)) ((spinGraph S).left e))
          (terminalWeight (palmWeight S β) (pullback S (X ∪ W)) ((spinGraph S).right e))
          (spinRadius S) d C) := by
  rw [restrictedDensity,varies_in β u _ p hp]
  rfl

theorem incident_pair_continuousOn (hβ : 0 ≤ β) (p : S) (F : Set S)
    (a x b y : S) (P : Event (bonds S)) :
    ContinuousOn (fun u => pairEvent (spinGraph S) (incidentStrength β u p F) a x b y P)
      (Set.Icc 0 β) := by
  let G := spinGraph S
  let J := fun u => incidentStrength β u p F
  let K := fun _ : bonds S => β
  let A := pair a x
  let B := pair b y
  have hc (e) : ContinuousOn (fun u => J u e) (Set.Icc 0 β) :=
    fun u _ => (incidentPath_deriv G β p F u e).continuousAt.continuousWithinAt
  have hj : ∀ u ∈ Set.Icc 0 β, ∀ e, 0 ≤ J u e := fun _ hu =>
    incidentStrength_nonneg hβ hu.1 p F
  have hk : ∀ u ∈ Set.Icc 0 β, ∀ e, J u e ≤ K e := fun _ hu =>
    incidentStrength_le hβ hu.2 p F
  have hz := Z_continuousOn G J K 0 hc hj hk
  have hm := summable_pairTerm G K A K B (eventTest P) (eventTest_bound P)
  have hn : ContinuousOn (fun u => pairRaw G (J u) (J u) A B (eventTest P)) (Set.Icc 0 β) := by
    refine continuousOn_tsum (f := fun q u => pairTerm G (J u) (J u) A B (eventTest P) q)
      (fun q => ((mass_continuousOn G J A q.1 hc).mul
        (mass_continuousOn G J B q.2 hc)).mul continuousOn_const) hm ?_
    intro q u hu
    have hmk : 0 ≤ eventTest P q.1 q.2 := by unfold eventTest; split <;> simp
    have h1 := mass_nonneg G _ A (hj u hu) q.1
    have h2 := mass_nonneg G _ B (hj u hu) q.2
    have h3 := mass_profile_le G (J u) K A q.1 (hj u hu) (hk u hu)
    have h4 := mass_profile_le G (J u) K B q.2 (hj u hu) (hk u hu)
    simp only [pairTerm]
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg h1 h2) hmk)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul h3 h4 h2 (h1.trans h3)) hmk
  exact hn.div (hz.mul hz) fun u hu =>
    (mul_pos (Z_pos G _ (hj u hu)) (Z_pos G _ (hj u hu))).ne'

theorem restrictedDensity_integrable (hβ : 0 ≤ β) (p : S) (hp : p.val = 0)
    (X W : Set Site) (d : ℕ) (C : Cut) :
    IntervalIntegrable (fun u => restrictedDensity β p X W u d C) volume 0 β := by
  refine ContinuousOn.intervalIntegrable_of_Icc hβ ?_
  simp_rw [restrictedDensity_eq β p hp X W]
  refine continuousOn_finset_sum _ fun e _ => continuousOn_const.mul (continuousOn_const.mul ?_)
  unfold Price.restricted Price.tested average
  refine continuousOn_finset_sum _ fun x _ => continuousOn_finset_sum _ fun y _ =>
    continuousOn_const.mul ?_
  exact incident_pair_continuousOn hβ p _ _ x _ y _

theorem restrictedDensity_bound (hβ : 0 ≤ β) (hs : Summable (G β)) (p : S)
    (X W : Set Site) {u : ℝ} (hu : u ∈ Set.Icc 0 β) (d : ℕ) (C : Cut) :
    |restrictedDensity β p X W u d C| ≤ 16 := by
  have hj := Modified.profile_nonneg (varied_nonneg hβ hu.1 (X ∪ W)) S
  have hn := masked_star_nonneg (S:=S) hβ hs (X ∪ W)
  have h₀ := masked_star (S:=S) hβ hs hu (X ∪ W)
  have hb (a b : S) (P) :
      |Price.tested (spinGraph S) (Modified.profile (varied β u (X ∪ W)) S) a b
        (masked S (X ∪ W) a (Charges.star β)) (masked S (X ∪ W) b (Charges.star β)) P| ≤ 1 := by
    rw [abs_of_nonneg (Price.tested_nonneg _ _ _ _ _ _ hj (hn a) (hn b) _)]
    exact (Price.tested_bound _ _ _ _ _ _ hj (hn a) (hn b) _).trans
      (mul_le_one₀ (h₀ a) (Simultaneous.amount_nonneg _ _ _ _ _ hj (hn b)) (h₀ b))
  refine (abs_sum_le_sum_abs _ _).trans
    (le_trans (b := ∑ e, speed (spinGraph S) p e * (2 * 1)) ?_ ?_)
  · apply sum_le_sum
    intro e _
    rw [abs_mul,abs_mul,abs_of_nonneg (speed_nonneg p e),abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb _ _ _) (by norm_num))
      (speed_nonneg p e)
  rw [← sum_mul]
  linarith [speed_le p]

end
end IsingLattice.Gest
