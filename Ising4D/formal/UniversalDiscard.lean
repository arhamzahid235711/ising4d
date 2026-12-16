import Ising4D.formal.UniversalRegion

/-!
# Universal rejection cost for the displaced visit estimate

The two incoming terms share the same cut. Either assignment of the
second terminal uses the same bounds. All inequalities are on finite
subsets of the outer region, before any normalisation or limit.
-/

namespace IsingLattice

noncomputable section

open Filter Real Finset Charges Charges.Shifted Narrow PalmEstimate Thermal Thermal.Physical
open scoped Classical Topology

namespace Charges.Shifted
variable {t s : ℝ} {x y a c : Site} {f : Site → ℝ}

theorem Stage.total (h : Stage t s x y a) (pinned : Bool)
    (l : Leg t s 0 c f) (hc : c = 0 ∨ c = x)
    (hf : ∀ v, f v ≤ T t^10 * basic (betaC-s) 0 x v) (V : Finset Site)
    (hV : ∀ v ∈ V, radius 385 t < maxRadius v)
    (he : shellTotal t ≤ 1/T t^11) :
    (∑ v ∈ V, if universalKeep t s x y a pinned v then 0
      else f v * endLeg (betaC-s) pinned y a v) ≤ 3/T t^11 := by
  have ht := h.scale.pos
  have hi := irCost_pos
  calc
    _ ≤ ∑ v ∈ V,
        ((if Shifted.relaxed t s x y a pinned v then 0 else f v * endLeg (betaC-s) pinned y a v) +
        (if v ∈ shell t then shellRate t else 0) +
        1/T t^20 * rejection t s 0 x a (endPole pinned y a) v) := by
      refine sum_le_sum fun v hv => ?_
      have hn := mul_nonneg (l.nonneg v) ((h.last pinned).nonneg v)
      have hr : 0 ≤ shellRate t := by unfold shellRate; positivity
      have hu := mul_nonneg (show 0 ≤ 1/T t^20 by positivity)
        (rejection_nonneg h.scale 0 x a (endPole pinned y a) v)
      have h₁ : 0 ≤ (if Shifted.relaxed t s x y a pinned v then 0
          else f v * endLeg (betaC-s) pinned y a v) := by split <;> first | exact le_rfl | exact hn
      have h₂ : 0 ≤ (if v ∈ shell t then shellRate t else 0) := by split <;> positivity
      split
      · exact add_nonneg (add_nonneg h₁ h₂) hu
      next hk =>
        by_cases h₃ : Shifted.relaxed t s x y a pinned v
        · rcases h₃ with h₃|h₃|h₃
          · have hh : v ∈ shell t := mem_sdiff.mpr
              ⟨maxRadius_le.mp h₃,mt maxRadius_le.mpr (not_le.mpr (hV v hv))⟩
            rw [if_pos hh]
            exact ((h.shell_bound pinned l hc hh).trans (le_add_of_nonneg_left h₁)).trans
              (le_add_of_nonneg_right hu)
          · exact (h.near pinned (hf v) (hV v hv) h₃).trans
              (le_add_of_nonneg_left (add_nonneg h₁ h₂))
          exact (hk h₃).elim
        rw [if_neg h₃]
        exact (le_add_of_nonneg_right h₂).trans (le_add_of_nonneg_right hu)
    _ ≤ 1/T t^11 + 1/T t^11 + 1/T t^20 * T t^3 := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum]
      exact add_le_add (add_le_add (h.relaxed pinned l hc V hV) ((h.shell_sum V).trans he))
        (mul_le_mul_of_nonneg_left (rejection_sum h.scale V _ _ _ _) (by positivity))
    _ ≤ _ := by
      have hz : 1/T t^20*T t^3 ≤ 1/T t^11 := by
        rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
        exact pow_le_pow_right₀ h.scale.time.one (by decide)
      exact (add_le_add le_rfl hz).trans_eq (by ring)

end Charges.Shifted

namespace Thermal.Physical

theorem universal_discard :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s → ∀ x y a : Site,
      eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) x →
      eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) y →
      radius 350 t ≤ maxRadius (x-y) → l1 a ≤ 1 → ∀ pinned : Bool, ∀ V : Finset Site,
      (∀ v ∈ V, radius 385 t < maxRadius v) →
      (∑ v ∈ V, if universalKeep t s x y a pinned v then 0
        else G (betaC-s) v * G (betaC-s) (v-a) *
          (1 + G (betaC-s) (v-x) / G (betaC-s) x) *
          (if pinned then G (betaC-s) (v-y) / G (betaC-s) y else 1)) ≤ 1/T t^9 := by
  filter_upwards [stage,shell_rapid 11] with t h₀ he s hs x y a hx hy hxy ha pinned V hV
  have h := h₀ s hs x y a hx hy hxy ha
  have ht := h.scale.pos
  have hβ := h.scale.cut.subcritical.1
  have hh := (le_div_iff₀ (pow_pos ht 11)).mpr he.2
  have ha₀ : l1 0 ≤ 1 := by simp [l1]
  have hf (v : Site) : G (betaC-s) (v-0) ≤ T t^10 * basic (betaC-s) 0 x v :=
    (le_add_of_nonneg_right (G_nonneg hβ _)).trans
      (le_mul_of_one_le_left (basic_nonneg hβ _ _ _) (one_le_pow₀ h.scale.time.one))
  have ho := h.total pinned (ordinary h.scale ha₀) (Or.inl rfl) hf V hV hh
  have hd := displaced h.scale ha₀ hx
  have hp := h.total pinned hd (Or.inr rfl) hd.major V hV hh
  have hl : 3/T t^11 + 3/T t^11 ≤ 1/T t^9 := by
    rw [← add_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have hu : 3+3 ≤ T t^2 := (by norm_num : (3:ℝ)+3 ≤ 100).trans
      (h.scale.large.trans (le_self_pow₀ h.scale.time.one (by decide)))
    exact (mul_le_mul_of_nonneg_right hu (pow_nonneg ht.le _)).trans_eq (by ring)
  refine (le_of_eq ?_).trans ((add_le_add ho hp).trans hl)
  rw [← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  simp only [weighted,endLeg,sub_zero]
  split_ifs <;> ring

end Thermal.Physical
end
end IsingLattice
