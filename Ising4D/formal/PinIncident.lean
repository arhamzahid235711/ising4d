import Ising4D.formal.PinPath
import Ising4D.formal.MarkPrice

/-!
# Incident-bond cost at an arbitrary mark

A finite volume may contain fewer than eight incident edges. The two
endpoint assignments on each edge give the factor sixteen, even when
the depleted graph has no symmetry.
-/

namespace IsingLattice.Charges
noncomputable section
open IsingCurrent Price ConnectedHit Detector Cylinder CurrentSwitch Finset MeasureTheory
open scoped Classical FreeEndpoint

variable {S : Finset Site} {β u : ℝ}

theorem speed_nonneg (z : S) (e : bonds S) : 0 ≤ speed (spinGraph S) z e := by
  unfold speed
  split <;> simp

set_option maxRecDepth 4096 in
theorem speed_le (z : S) : (∑ e, speed (spinGraph S) z e) ≤ 8 := by
  let i := spinShiftInclusion S (-z.val)
  let p := i.vertices z
  have hz : p.val = 0 := add_neg_cancel _
  let E := univ.filter (incident (spinGraph S) {z})
  let t := i.edges.trans (label (S.map (shift (-z.val))))
  have he : E.map t ⊆ incidentEdges 0 := by
    intro e he
    obtain ⟨b,hb,rfl⟩ := mem_map.mp he
    apply (incident_in p hz (i.edges b)).mp
    rcases (mem_filter.mp hb).2 with h|h
    · left
      exact congrArg i.vertices (show (spinGraph S).left b = z from h)
    · right
      exact congrArg i.vertices (show (spinGraph S).right b = z from h)
  have h := card_le_card he
  rw [card_map,incident_card] at h
  simp only [speed,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast h

def incidentStrength (β u : ℝ) (z : S) (F : Set S) :=
  eraseSites (spinGraph S) F (incidentPath (spinGraph S) β z u)

theorem incidentStrength_nonneg (hβ : 0 ≤ β) (hu : 0 ≤ u) (z : S) (F : Set S) :
    ∀ e, 0 ≤ incidentStrength β u z F e :=
  eraseSites_nonneg _ _ _ (incidentPath_nonneg _ _ _ hβ hu)

theorem incidentStrength_le (hβ : 0 ≤ β) (hu : u ≤ β) (z : S) (F : Set S) :
    ∀ e, incidentStrength β u z F e ≤ β := by
  intro e
  simp only [incidentStrength,eraseSites,eraseBonds,replaceOn,incidentPath,Pi.zero_apply]
  split
  · exact hβ
  split
  · exact hu
  · exact le_rfl

theorem nearby_bounds (hβ : 0 ≤ β) (hs : Summable (G β)) (hu : u ∈ Set.Icc 0 β)
    (z : S) (F : Set S) (a b : S) (d : ℕ) :
    let L := nearby (spinGraph S) F (incidentPath (spinGraph S) β z u)
      a b (palmWeight S β) (palmWeight S β) (radiusAt S z.val) d
    0 ≤ L ∧ L ≤ 1 := by
  have hj := incidentStrength_nonneg hβ hu.1 z F
  have hub := incidentStrength_le hβ hu.2 z F
  have hp := weight_nonneg_palm (S := S) hβ hs
  have hn := terminalWeight_nonneg hp F
  have hm (v : S) := weight_cap_palm hβ hs _ hj hub v _ (mask_le hp F v)
  have hb := Simultaneous.amount_nonneg (spinGraph S) _ _ b ∅ hj (hn b)
  exact ⟨Price.localJ_nonneg _ _ _ _ _ _ _ _ hj (hn a) (hn b),
    (Price.localJ_le _ _ _ _ _ _ _ _ hj (hn a) (hn b)).trans
      ((mul_le_of_le_one_left hb (hm a)).trans (hm b))⟩

theorem localContact_bounds (hβ : 0 ≤ β) (hs : Summable (G β)) (hu : u ∈ Set.Icc 0 β)
    (z : S) (F : Set S) (d : ℕ) :
    let L := localContact (spinGraph S) β z F (palmWeight S β)
      (palmWeight S β) (radiusAt S z.val) d u
    0 ≤ L ∧ L ≤ 16 := by
  have hh := nearby_bounds hβ hs hu z F
  constructor
  · exact sum_nonneg (fun e _ => mul_nonneg (speed_nonneg z e)
      (add_nonneg (hh _ _ d).1 (hh _ _ d).1))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (speed_le z) (by norm_num : (0:ℝ) ≤ 1+1)).trans
    (by norm_num))
  rw [sum_mul]
  exact sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left
    (add_le_add (hh _ _ d).2 (hh _ _ d).2) (speed_nonneg z e))

theorem localMark_bounds (hβ : 0 ≤ β) (hs : Summable (G β))
    (z : S) (d r : ℕ) (P : Set S) :
    0 ≤ localMark β S z d r P ∧ localMark β S z d r P ≤ 16 * β := by
  let F := beforeMark S z r P
  have hi := integrable_localContact (spinGraph S) β z F (palmWeight S β)
    (palmWeight S β) (radiusAt S z.val) d hβ
  refine ⟨intervalIntegral.integral_nonneg hβ (fun u hu =>
    (localContact_bounds hβ hs hu z F d).1),?_⟩
  refine le_trans (intervalIntegral.integral_mono_on hβ hi
    (intervalIntegrable_const (c := (16:ℝ))) (fun u hu =>
      (localContact_bounds hβ hs hu z F d).2)) ?_
  simp [mul_comm]

theorem localMark_reads (β : ℝ) (z : S) (d r : ℕ) :
    ReadsNear (radiusAt S z.val) r (localMark β S z d r) := by
  intro P Q he
  have h : beforeMark S z r P = beforeMark S z r Q := by
    ext x
    by_cases hx : radiusAt S z.val x ≤ r
    · simp [beforeMark,Ordered.prior,hx,he x hx]
    simp [beforeMark,hx]
  rw [localMark,localMark,h]

end
end IsingLattice.Charges
