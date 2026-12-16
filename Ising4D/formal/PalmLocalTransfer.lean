import Ising4D.formal.PalmLocalBudget
import Ising4D.formal.PalmTensor
import Ising4D.formal.PalmDiscreteMoment

/-!
# Uniform small-value tail for local intersections of admissible currents

All four laws are actual probability measures on infinite edge
counts, rooted at the same site, with no deleted vertices.
The local test can use arbitrary pairs of these four independent
draws by assigning the four terminal weights in the desired order.
-/

namespace IsingLattice.Cylinder

open IsingCurrent CurrentSwitch Finset Filter MeasureTheory
open scoped Classical Topology ENNReal
noncomputable section

variable {β θ H K δ η ε σ : ℝ} {L R U M : ℕ} {o : Site}

open Real PalmEstimate Thermal Modified

variable {c₀ C₀ t : ℝ} {W j : ℕ} {a b c d : Site → ℝ}

/-- The paired laws in order (a,b), (c,d). -/
def terminalQuad (β : ℝ) (o : Site) (a b c d : Site → ℝ) : Measure FourCurrents :=
  quadMeasure (draw β o a) (draw β o b) (draw β o c) (draw β o d)

theorem terminalQuad_probability (hc₀ : 0 < c₀) (hβ : 0 ≤ β) (hg : Summable (G β))
    (ha : Grid.Admissible β o M c₀ C₀ a) (hb : Grid.Admissible β o M c₀ C₀ b)
    (hc : Grid.Admissible β o M c₀ C₀ c) (hd : Grid.Admissible β o M c₀ C₀ d) :
    IsProbabilityMeasure (terminalQuad β o a b c d) := by
  letI := ha.probability hβ hg hc₀
  letI := hb.probability hβ hg hc₀
  letI := hc.probability hβ hg hc₀
  letI := hd.probability hβ hg hc₀
  unfold terminalQuad quadMeasure
  infer_instance

theorem terminal_small_compare (hc₀ : 0 < c₀)
    (hβ : 0 ≤ β) (hg : Summable (G β)) (ht : β ≤ betaC)
    (ha : Grid.Admissible β o M c₀ C₀ a) (hb : Grid.Admissible β o M c₀ C₀ b)
    (hc : Grid.Admissible β o M c₀ C₀ c) (hd : Grid.Admissible β o M c₀ C₀ d)
    (hq : ∀ h, Grid.Admissible β o M c₀ C₀ h → Grid.Comparison β o h U U M η)
    (hp : PathScales betaC 2 irCost K L U) (hK : 0 ≤ K)
    (u : ℝ) (hL : L ≤ R) (hU : L ≤ U) :
    (terminalQuad β o a b c d).real (localLow o U R u) ≤
      small β (box L) u + (2*(K*pathProfile L U) + 4*η) := by
  letI := ha.probability hβ hg hc₀
  letI := hb.probability hβ hg hc₀
  letI := hc.probability hβ hg hc₀
  letI := hd.probability hβ hg hc₀
  have h (f : Site → ℝ) (hf : Grid.Admissible β o M c₀ C₀ f) :=
    arm_gap hc₀ hβ hg hf (hq f hf)
  refine (localLow_compare hβ hg (h _ ha) (h _ hb) (h _ hc) (h _ hd) R u).trans ?_
  rw [← add_assoc]
  exact add_le_add (localLow_star hp hK hβ hg ht o u hL hU) le_rfl

theorem localLow_empty {u : ℝ} (o : Site) (U R : ℕ) (hu : u < 1) :
    localLow o U R u = ∅ := by
  ext p
  constructor
  swap
  · intro hp; exact False.elim hp
  intro hp
  exact (not_le.mpr hu) ((show 1 ≤ (localCount o U R p:ℝ) by
    exact_mod_cast localCount_one o U R p).trans hp)

theorem terminal_small_budget {A : ℝ}
    (hc₀ : 0 < c₀) (hβ : 0 ≤ β) (hg : Summable (G β)) (ht : β ≤ betaC)
    (ha : Grid.Admissible β o M c₀ C₀ a) (hb : Grid.Admissible β o M c₀ C₀ b)
    (hc : Grid.Admissible β o M c₀ C₀ c) (hd : Grid.Admissible β o M c₀ C₀ d)
    (hq : ∀ h, Grid.Admissible β o M c₀ C₀ h →
      Grid.Comparison β o h U U M (Grid.logPrice U M))
    (hK : 0 ≤ K) (hp : ∀ L U, 0 < L → L ≤ U → PathScales betaC 2 irCost K L U)
    (hs : LocalScales δ W U M) (hσ : 0 ≤ σ) (hσ' : σ < 2)
    (hA : 0 ≤ A) (hl : ∀ L u, 0 < u → small β (box L) u ≤ A*(u/bubble (G β) L)^σ)
    (he : ∀ {L : ℕ}, 0 < L → L ≤ W →
      2*(K*pathProfile L U)+4*Grid.logPrice U M ≤ detectorCost K * (1/(log U)^2))
    (hR : 1 ≤ R) (hR' : R ≤ U) (hj : j = R ∨ (R = U ∧ j = M))
    (u : ℝ) (hu : 0 < u) :
    (terminalQuad β o a b c d).real (localLow o U R u) ≤
      localTailCost A K δ σ * (u/bubble (G β) j)^σ := by
  have h₁ (n : ℕ) := bubble_one _ (G_zero hβ) n
  by_cases hu' : u < 1
  · rw [localLow_empty o U R hu', measureReal_empty]
    have := zero_lt_one.trans_le (h₁ j)
    exact mul_nonneg (localTailCost_nonneg hA hK hs.pos σ) (by positivity)
  let L := min R W
  have hL : 0 < L := lt_min hR (lt_of_lt_of_le (by norm_num) hs.low)
  have hU : L ≤ U := (min_le_left _ _).trans hR'
  have hj' : bubble (G β) j ≤ localCost δ * bubble (G β) L := by
    rcases hj with rfl|⟨rfl,rfl⟩
    · exact hs.reduce hβ ht hR'
    · rw [show L = W from min_eq_right (by have := hs.mid; omega)]
      exact hs.bubble hβ ht
  refine (terminal_small_compare hc₀ hβ hg ht ha hb hc hd hq (hp L U hL hU)
    hK u (min_le_left _ _) hU).trans ?_
  refine (add_le_add (hl L u hu) le_rfl).trans ?_
  exact local_absorb hs.pos hσ hσ' hA hK (not_lt.mp hu')
    (by linarith only [hs.large]) (h₁ L) (h₁ j) hj'
    ((bubble_mono _ hU).trans (hs.absolute hβ ht hg)) (he hL (min_le_right _ _))

/-- Uniform in both cutoff and temperature, with independent thresholds.
The target radius j is R, and may be increased to M for R=U. -/
theorem terminal_local_tail (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀)
    (hd : 0 < δ) (hd' : δ < 1) (hσ : 0 ≤ σ) (hσ' : σ < 2) :
    ∃ K S : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s : ℝ, S ≤ s → ⌊s⌋₊ ≤ rho t →
      ∀ (o : Site) (a b c d : Site → ℝ),
      Grid.Admissible (betaC-t) o ⌊s⌋₊ c₀ C₀ a → Grid.Admissible (betaC-t) o ⌊s⌋₊ c₀ C₀ b →
      Grid.Admissible (betaC-t) o ⌊s⌋₊ c₀ C₀ c → Grid.Admissible (betaC-t) o ⌊s⌋₊ c₀ C₀ d →
      ∀ R j : ℕ, 1 ≤ R → R ≤ ⌊s^δ⌋₊ → (j = R ∨ (R = ⌊s^δ⌋₊ ∧ j = ⌊s⌋₊)) →
      ∀ u : ℝ, 0 < u →
        (terminalQuad (betaC-t) o a b c d).real (localLow o ⌊s^δ⌋₊ R u) ≤
          K * (u/bubble (G (betaC-t)) j)^σ := by
  obtain ⟨_,henv⟩ := sharp_envelope_lattice
  obtain ⟨K,hK,hp⟩ := uniform_pathScales henv irCost_pos.le Sliding.infrared
  obtain ⟨A,hA,hl⟩ := lower_tail hσ hσ'
  obtain ⟨b₀,hb⟩ := local_error
  obtain ⟨b₁,hb₁⟩ := Grid.admissible_gap (show (0:ℝ) < 1 by norm_num)
    (show (0:ℝ) < 1/2 by norm_num) hc₀ hC₀
  obtain ⟨S,hS⟩ := eventually_atTop.mp (local_scales hd hd' (max b₀ b₁))
  refine ⟨localTailCost A K δ σ,S,localTailCost_nonneg hA hK.le hd σ,?_⟩
  filter_upwards [CutoffRange.eventually,near_critical_interval,grid_cutoff,hl]
    with t ht h₁ h₂ h₃
  obtain ⟨hβ,hc,hg⟩ := ht.subcritical
  intro s hs hm o a b c d ha hb' hc' hd'' R j hR hR' hj u hu
  obtain ⟨W,hsc,hsc'⟩ := hS s hs
  obtain ⟨h₄,h₅⟩ := max_le_iff.mp hsc'
  have hq (h : Site → ℝ) := hb₁ o h ht.1 (by linarith only [h₁.1])
    (h₂.restrict ht.1.le hm) (hR.trans hR') hsc.high (h₅.trans hsc.log_mono)
    (by rw [one_mul]; exact hsc.gap)
  exact terminal_small_budget hc₀ hβ hg hc ha hb' hc' hd'' hq hK.le hp hsc hσ hσ' hA h₃
    (fun hl hw => hb hsc h₄ hK.le hl hw) hR hR' hj u hu

end
end IsingLattice.Cylinder
