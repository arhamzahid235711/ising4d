import Ising4D.formal.FrozenContact
import Ising4D.formal.TemperatureScale

/-!
# Uniform temperature transfer for q_R and w

The observation radii are chosen at the larger deficit t. The proof
is uniform for every 0 < s ≤ t. No law at an infinite terminal is used.
All three radii for the fixed pin, the temperature collar and the
detector are integer parts of explicit exponential scales.
-/

namespace IsingLattice.Temperature
noncomputable section
open Real Filter PalmEstimate Thermal Narrow
open scoped Classical Topology

variable {a b K P t s : ℝ}

theorem narrow_star (ha : 0 < a) (hP : 0 ≤ P) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s : ℝ, 0 < s → s ≤ t →
      Agreement (betaC-t) (betaC-s) (radius a t) (1/(T t)^P) := by
  have hp : 0 ≤ P+1 := by linarith
  have hq : 0 ≤ P+1+1 := by linarith
  have ha₁ : 0 < a/3 := by linarith
  have ha₂ : a/3 < 2*a/3 := by linarith
  have ha₃ : 0 < 2*a/3 := by linarith
  have ha₄ : 2*a/3 < a := by linarith
  obtain ⟨J₀,hJ⟩ := star_agreement (show 0 < 6/a by positivity)
    (show (0:ℝ)<1/100 by norm_num) hq
  filter_upwards [CutoffRange.eventually,grid_cutoff,near_critical_interval,
    radius_bounds ha,radius_bounds ha₁,radius_bounds ha₃,
    radius_lt ha₃ ha₄,radius_lt ha₁ ha₂,(radius_log_top ha₃).eventually_ge_atTop J₀,
    radius_gap_le ha₃ ha₄,radius_gap_le ha₁ ha₂,
    grid_rate ha₃ ha₄ (P+1),radius_rate ha₁ hp,absorb 10 P]
    with t ht hc hi hm hM hY h₁ h₂ hJY hg hg' hη hδ hε s hs hst
  have htβ : t ≤ betaC/2 := by linarith only [hi.1]
  have hcut := hc.restrict ht.1.le hY.2.2.2.2.2
  have hnear : t*(radius (a/3) t : ℝ)^2 ≤ 1 := by
    rw [mul_comm]
    have hb := pow_le_pow_left₀ (by positivity) (Nat.cast_le (α := ℝ) |>.mpr hM.2.2.2.2.2) 2
    exact (mul_le_mul_of_nonneg_right hb ht.1.le).trans
      (ht.near.trans (one_div_le_one_div_of_le zero_lt_one
        (by linarith only [ht.2.2.1]) |>.trans_eq (by norm_num)))
  rw [show 2/(a-2*a/3) = 6/a by ring] at hg
  rw [show 2/(2*a/3-a/3) = 6/a by ring] at hg'
  apply (hJ hs hst htβ hcut hnear (by have := hm.1; omega) h₁ h₂ hJY hg hg').weaken
  linarith only [hη,hδ,hε]

theorem pair_parameters (h : CutoffRange t) (hs : 0 < s) (hst : s ≤ t) :
    0 ≤ betaC-s ∧ Summable (G (betaC-s)) ∧ betaC-s ≤ betaC ∧
      |(betaC-t)-(betaC-s)| ≤ t := by
  have h₀ := sub_nonneg.mpr (hst.trans h.2.1.le)
  refine ⟨h₀,summable_of_lt_betaC h₀ (sub_lt_self _ hs),sub_le_self _ hs.le,?_⟩
  rw [abs_le]
  constructor <;> linarith only [hs,hst]

theorem q_matching (ha : 0 < a) (hP : 0 ≤ P) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s : ℝ, 0 < s → s ≤ t →
    ∀ d : ℕ, d ≤ radius a t → ∀ e : Site, l1 e ≤ 1 →
      |qR (betaC-t) e d - qR (betaC-s) e d| ≤ 1/(T t)^P := by
  filter_upwards [CutoffRange.eventually,radius_bounds ha,narrow_star ha
    (show 0 ≤ P+1 by linarith),absorb 2 P] with t ht hr hx hε s hs hst d hd e he
  obtain ⟨hβ,_,ht'⟩ := ht.subcritical
  obtain ⟨hγ,hs',_,_⟩ := pair_parameters ht hs hst
  have q := (hx s hs hst).pair hβ ht' hγ hs'
  exact (q.q hβ ht' hγ hs' (by have := hr.1; omega) hd e he).trans hε

theorem w_matching (ha : 0 < a) (hP : 0 ≤ P) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s : ℝ, 0 < s → s ≤ t →
    ∀ d : ℕ, d ≤ radius a t →
      |Charges.w (betaC-t) d (radius a t) - Charges.w (betaC-s) d (radius a t)|
        ≤ 1/(T t)^P := by
  obtain ⟨_,hA⟩ := dp_lattice.envelope_of_ir dpStart_pos dpConstant_pos Sliding.infrared
  obtain ⟨K,hK,hsc⟩ := uniform_pathScales hA irCost_pos.le Sliding.infrared
  have hb := half_pos ha
  have hba := half_lt_self ha
  filter_upwards [CutoffRange.eventually,radius_bounds ha,radius_lt hb hba,
    narrow_star hb (show 0 ≤ P+1 by linarith),path_rate hb hba hK.le (P+1),
    deficit_rate (P+1),absorb (128*betaC+16) P]
    with t ht hr hrl hx hv hd' hε s hs hst d hd
  obtain ⟨hβ,hβ',ht'⟩ := ht.subcritical
  obtain ⟨hγ,hs',hγ',hdef⟩ := pair_parameters ht hs hst
  have h := (hx s hs hst).w hβ ht' hγ hs' (hd.trans hrl.le) hrl le_rfl
    (hsc _ _ (by have := hr.1; omega) hrl.le) hrl.le hK.le hβ' hγ'
  have hp := ht.pos
  have hx₁ := mul_le_mul_of_nonneg_right hβ' (show 0 ≤ 1/(T t)^(P+1) by positivity)
  have hx₂ := mul_le_mul_of_nonneg_right hγ' (show 0 ≤ 1/(T t)^(P+1) by positivity)
  have hx₃ := mul_le_mul_of_nonneg_left hv hγ
  exact h.trans (by linarith only [hx₁,hx₂,hx₃,hdef,hd',hε])

end
end IsingLattice.Temperature
