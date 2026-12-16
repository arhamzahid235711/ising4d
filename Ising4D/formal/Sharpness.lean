import Ising4D.formal.Critical
import Ising4D.formal.GhostExit
import Ising4D.formal.SummablePlus
import Ising4D.formal.SusceptibilityLimit
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Sharpness for the free and plus laws on ℤ⁴

Following the finite-set criterion of Duminil-Copin and Tassion, the
derivative of a finite plus expectation is bounded below by an exit sum
from the complement of the ghost component. A nonsummable free state
forces every such sum to be at least one. Conversely summability forces
the plus magnetisation to vanish, and is open to the right.
-/

namespace IsingLattice
noncomputable section
open CurrentSwitch IsingCurrent Filter Finset
open scoped Classical Topology

variable {α β γ : ℝ} {S T : Finset Site}

def survivor (T : Finset Site) (K : Set (Option T)) : Finset Site :=
  T.filter (fun x => clip T x ∉ K)

theorem survivor_sub (T : Finset Site) (K : Set (Option T)) : survivor T K ⊆ T :=
  filter_subset _ _

theorem survivor_mem (K : Set (Option T)) (hg : none ∈ K) (x : Site) :
    x ∈ survivor T K ↔ clip T x ∉ K := by
  simp only [survivor,mem_filter]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  by_contra hx
  exact h ((clip_out hx).symm ▸ hg)

theorem exterior_survivor (K : Set (Option T)) (hg : none ∈ K) :
    exterior T (survivor T K) = K := by
  ext v
  cases v with
  | none => simp [hg]
  | some x =>
    rw [some_mem_exterior,survivor_mem K hg,clip_in x.property]
    simp

theorem exitWeight_eq (hst : S ⊆ T) (h0 : (0 : Site) ∈ S) (β : ℝ) (u v : Site) :
    exitWeight S β u v =
      if clip T v ∈ exterior T S then
        remaining (wired T) (fun _ => β) (exterior T S) (clip T 0) (clip T u)
      else 0 := by
  rw [exitWeight, if_congr (clip_mem_exterior hst v) rfl rfl]
  by_cases hu : u ∈ S
  · simp [hu,wired_remaining T S hst β 0 u h0 hu]
  · have h := (clip_mem_exterior hst u).mpr hu
    simp [hu,remaining_of_deleted (wired T) (fun _ => β) (exterior T S) (clip T 0)
      (clip T u) (Or.inr h)]

theorem ghostBoundary_eq (hst : S ⊆ T) (h0 : (0 : Site) ∈ S) (β : ℝ) :
    ghostBoundary (wired T) (fun _ => β) (clip T 0) (exterior T S) = exitTotal S β := by
  have he : exitTotal S β = ∑ e ∈ plusBonds T,
      (exitWeight S β e.1 e.2 + exitWeight S β e.2 e.1) := by
    apply sum_subset (plusBonds_mono hst)
    intro e hT hS
    have hh : ¬(e.1 ∈ S ∨ e.2 ∈ S) := fun h =>
      hS (mem_plusBonds.mpr ⟨(mem_plusBonds.mp hT).1,h⟩)
    simp [exitWeight,(not_or.mp hh).1,(not_or.mp hh).2]
  rw [he,← sum_coe_sort (plusBonds T)]
  unfold ghostBoundary
  refine sum_congr rfl fun e _ => ?_
  rw [exitWeight_eq hst h0,exitWeight_eq hst h0]
  rfl

theorem ghostBoundary_lower (hβ : 0 ≤ β) (hns : ¬ Summable (G β))
    (T : Finset Site) (K : Set (Option T)) (hg : none ∈ K) (hx : clip T 0 ∉ K) :
    1 ≤ ghostBoundary (wired T) (fun _ => β) (clip T 0) K := by
  have h0 := (survivor_mem K hg 0).mpr hx
  have he := ghostBoundary_eq (survivor_sub T K) h0 β
  rw [exterior_survivor K hg] at he
  rw [he]
  exact exit_criterion hβ hns _ h0

theorem plusMag_hasDerivAt (T : Finset Site) (hβ : 0 ≤ β) :
    HasDerivAt (plusMag T)
      (∑ e, (disconnection (wired T) (fun _ => β) ((wired T).left e) (clip T 0)
          ((wired T).right e) none +
        disconnection (wired T) (fun _ => β) ((wired T).left e) none
          ((wired T).right e) (clip T 0))) β := by
  rw [show plusMag T = ghostMag T from funext (plusMag_eq T)]
  simpa only [ghostMag, one_mul, mul_one] using
    twoPoint_hasDerivAt (wired T) (fun _ => 1) (clip T 0) none β hβ (fun _ => zero_le_one)

theorem plusMag_deriv_lower (T : Finset Site) (hβ : 0 ≤ β) (hns : ¬ Summable (G β)) :
    1 - plusMag T β ^ 2 ≤ deriv (plusMag T) β := by
  rw [(plusMag_hasDerivAt T hβ).deriv, plusMag_eq]
  simpa only [one_mul] using ghost_lower (wired T) (fun _ => β) (clip T 0) none
    (fun _ => hβ) (ghostBoundary_lower hβ hns T)

theorem plusMag_lower (T : Finset Site) (hα : 0 ≤ α) (hab : α < β)
    (hns : ¬ Summable (G α)) :
    (β - α) / (1 + (β - α)) ≤ plusMag T β := by
  have hd (t : ℝ) (ht : α ≤ t) := plusMag_hasDerivAt T (hα.trans ht)
  obtain ⟨c,hc,hder⟩ := exists_deriv_eq_slope (plusMag T) hab
    (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ht.1.le).differentiableAt.differentiableWithinAt)
  have hc' := hα.trans hc.1.le
  have hl := plusMag_deriv_lower T hc' (fun hs => hns (summable_G_mono hα hc.1.le hs))
  have hm := plusMag_mono T hc' hc.2.le
  have h1 := mul_le_of_le_one_right (plusMag_nonneg T hc') (plusMag_le_one T c)
  have hp := sub_pos.mpr hab
  have he : 1 - plusMag T β ≤ (plusMag T β - plusMag T α) / (β - α) := by
    rw [← hder]
    exact le_trans (sub_le_sub_left (by rw [sq]; exact h1.trans hm) _) hl
  rw [div_le_iff₀ (by linarith only [hp] : 0 < 1 + (β - α))]
  linarith only [(le_div_iff₀ hp).mp he,plusMag_nonneg T hα]

theorem spontaneous_lower (hα : 0 ≤ α) (hab : α < β) (hns : ¬ Summable (G α)) :
    (β - α) / (1 + (β - α)) ≤ spontaneous β :=
  le_ciInf (fun T => plusMag_lower T hα hab hns)

theorem ordered_of_not_summable (hα : 0 ≤ α) (hab : α < β) (hns : ¬ Summable (G α)) :
    β ∈ ordered :=
  ⟨hα.trans hab.le,lt_of_lt_of_le (by have := sub_pos.mpr hab; positivity)
    (spontaneous_lower hα hab hns)⟩

theorem spontaneous_zero_of_summable (hβ : 0 ≤ β) (hs : Summable (G β)) :
    spontaneous β = 0 :=
  tendsto_nhds_unique (plusMag_tendsto hβ) (plusMag_tendsto_zero hβ hs)

theorem summable_of_lt_betaC (hβ : 0 ≤ β) (hb : β < betaC) : Summable (G β) := by
  by_contra hns
  obtain ⟨γ,hbg,hgc⟩ := exists_between hb
  exact hgc.not_le (csInf_le ordered_bdd (ordered_of_not_summable hβ hbg hns))

theorem le_betaC_of_summable (hne : ordered.Nonempty)
    (hs : Summable (G β)) : β ≤ betaC := by
  refine le_csInf hne ?_
  intro α ha
  by_contra! hab
  exact ha.2.ne' (spontaneous_zero_of_summable ha.1 (summable_G_mono ha.1 hab.le hs))

theorem lt_betaC_of_summable (hne : ordered.Nonempty) (hβ : 0 ≤ β)
    (hs : Summable (G β)) : β < betaC := by
  obtain ⟨γ,hbg,hg⟩ := exists_larger_summable hβ hs
  exact hbg.trans_le (le_betaC_of_summable hne hg)

theorem summable_iff_lt_betaC (hne : ordered.Nonempty) (hβ : 0 ≤ β) :
    Summable (G β) ↔ β < betaC :=
  ⟨lt_betaC_of_summable hne hβ,summable_of_lt_betaC hβ⟩

theorem betaC_pos (hne : ordered.Nonempty) : 0 < betaC :=
  lt_betaC_of_summable hne le_rfl G_zero_summable

theorem nonsummable_betaC (hne : ordered.Nonempty) : ¬ Summable (G betaC) :=
  fun hs => (lt_betaC_of_summable hne (betaC_pos hne).le hs).false

theorem critical_chi_limit (hne : ordered.Nonempty) :
    Tendsto chi (𝓝[<] betaC) atTop :=
  chi_tendsto_atTop (betaC_pos hne) (fun _ h => summable_of_lt_betaC h.1 h.2)
    (nonsummable_betaC hne)

theorem critical_thermal_limit (hne : ordered.Nonempty) :
    Tendsto (fun t => (chi (betaC-t))⁻¹) (𝓝[>] 0) (𝓝 0) :=
  thermal_tendsto_zero (betaC_pos hne) (fun _ h => summable_of_lt_betaC h.1 h.2)
    (nonsummable_betaC hne)

end
end IsingLattice
