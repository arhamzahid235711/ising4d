import Ising4D.formal.PalmThermal

/-!
# Lower tail and inverse moments on the lattice at every radius

For observations beyond the finite cutoff only the inequality of
counts and the spin tail are used. No convergence of transforms is
invoked to infer uniform integrability.
-/

namespace IsingLattice.PalmEstimate

open Finset Filter Real
open scoped Classical Topology
noncomputable section

variable {β A C K a d ε : ℝ} {L r U n : ℕ}
open Thermal
variable {t : ℝ}

variable {p σ u : ℝ}

def fullSmall (β u : ℝ) : ℝ := mean β (fun P => below u (fullCount P))

theorem fullSmall_le (hβ : 0 ≤ β) (hs : Summable (G β)) (U : ℕ) (u : ℝ) :
    fullSmall β u ≤ small β (box U) u := by
  have ht (X : PalmPair → ℝ) :=
    (integrable_unit hβ hs (fun P => below u (X P)) (fun _ => below_bounds _ _)).hasSum
  refine hasSum_le (fun P => mul_le_mul_of_nonneg_left ?_ (commonLaw_nonneg hβ 0 P))
    (ht fullCount) (ht (commonCount (box U)))
  by_cases hx : fullCount P ≤ u
  · simp [below,hx,(commonCount_full P U).trans hx]
  · rw [below,if_neg hx]
    exact (below_bounds _ _).1

theorem lower_transfer (hβ : 0 ≤ β) (hs : Summable (G β)) (hK : 0 ≤ K) (hσ : 0 ≤ σ)
    (hB : infiniteBubble β ≤ 2*mass β U)
    (he : ∀ r : ℕ, r ≤ U → ∀ u : ℝ, 0 < u → small β (box r) u ≤ K*(u/mass β r)^σ) :
    (∀ R : ℕ, ∀ u : ℝ, 0 < u →
      small β (box R) u ≤ K*2^σ*(u/bubble (G β) R)^σ) ∧
    (∀ u : ℝ, 0 < u → fullSmall β u ≤ K*2^σ*(u/infiniteBubble β)^σ) := by
  have hp (r : ℕ) : 0 < mass β r := zero_lt_one.trans_le (clock_lower hβ hs r)
  have hb (r : ℕ) := zero_lt_one.trans_le (bubble_one _ (G_zero hβ) r)
  have hl (r : ℕ) : bubble (G β) r ≤ infiniteBubble β :=
    (G_sq_summable hβ hs).sum_le_tsum _ fun _ _ => sq_nonneg _
  constructor
  · intro R u hu
    let W := min R U
    have hw : bubble (G β) R ≤ 2*mass β W := by
      unfold W
      rcases le_total R U with hr|hr
      · rw [min_eq_left hr]
        exact (bubble_le_clock hβ hs R).trans
          (le_mul_of_one_le_left (hp R).le (by norm_num : (1:ℝ) ≤ 2))
      · rw [min_eq_right hr]
        exact (hl R).trans hB
    refine (small_mono hβ hs (box_mono (min_le_left R U)) u).trans ?_
    exact rescale_tail (observations hβ hs) (commonCount (box W)) (he W (min_le_right _ _))
      (hp W) (hb R) hK hσ (by norm_num : (0:ℝ) < 2) hw u hu
  · intro u hu
    apply (fullSmall_le hβ hs U u).trans
    exact rescale_tail (observations hβ hs) (commonCount (box U)) (he U le_rfl)
      (hp U) ((hb U).trans_le (hl U)) hK hσ (by norm_num : (0:ℝ) < 2) hB u hu

theorem lower_all (hσ : 0 ≤ σ) (hσ' : σ < 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] 0,
      (∀ R : ℕ, ∀ u : ℝ, 0 < u →
        small (betaC-t) (box R) u ≤ K*(u/bubble (G (betaC-t)) R)^σ) ∧
      (∀ u : ℝ, 0 < u → fullSmall (betaC-t) u ≤ K*(u/B t)^σ) := by
  have hε : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨M,hM⟩ := actual_inputs hε
  obtain ⟨K,hK,hU⟩ := power_tail irCost relativeCost M hε (by norm_num) hσ hσ'
  refine ⟨K*2^σ,by positivity,?_⟩
  filter_upwards [hM,reciprocal_inputs hε (by norm_num)] with t h ht
  exact lower_transfer h.1 h.2.1 hK hσ ht.2.2 (fun _ hr => hU (h.restrict hr))

theorem lower_tail (hσ : 0 ≤ σ) (hσ' : σ < 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ R : ℕ, ∀ u : ℝ, 0 < u →
      small (betaC-t) (box R) u ≤ K*(u/bubble (G (betaC-t)) R)^σ := by
  obtain ⟨K,hK,hU⟩ := lower_all hσ hσ'
  exact ⟨K,hK,hU.mono fun _ h => h.1⟩

theorem inverse_all (hp : 0 ≤ p) (hp' : p < 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] 0,
      (∀ R : ℕ, mean (betaC-t) (fun P =>
        (bubble (G (betaC-t)) R/commonCount (box R) P)^p) ≤ K) ∧
      mean (betaC-t) (fun P => (B t/fullCount P)^p) ≤ K := by
  obtain ⟨σ,hσ,hσ'⟩ := exists_between hp'
  obtain ⟨K,hK,hU⟩ := lower_all (hp.trans hσ.le) hσ'
  refine ⟨max 0 (momentBudget K p σ),le_max_left _ _,?_⟩
  filter_upwards [hU,CutoffRange.eventually] with t h hc
  obtain ⟨hβ,_,hs⟩ := hc.subcritical
  constructor
  · intro R
    exact (common_inverse hβ hs R (zero_lt_one.trans_le (bubble_one _ (G_zero hβ) R))
      hK hp hσ (h.1 R)).trans (le_max_right _ _)
  · have hb := zero_lt_one.trans_le (hc.clock_bounds.1.trans hc.clock_bounds.2.1)
    exact (inverse_moment (observations hβ hs) fullCount (fullCount_ge_one hβ)
      h.2 hb hK hp hσ).trans (le_max_right _ _)


end
end IsingLattice.PalmEstimate
