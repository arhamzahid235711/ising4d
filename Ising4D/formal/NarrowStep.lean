import Ising4D.formal.NarrowBubble
import Ising4D.formal.NarrowDiscard

/-!
# One actual last-window step

Offsets are measured from a fixed a. Test the target window at
offset 0, use 1 and 2 for the two path comparisons, and retain both
legs above offset 3 in radius. The common pin comparison uses offsets
7 and 5. The earlier mark test uses 9 and 14, with inverse visits
inside 15. The earlier survival is read at offset 20.
-/

namespace IsingLattice.Narrow

noncomputable section

open Filter Real Thermal PalmEstimate Grid
open scoped Topology

variable {a b c d f K U : ℝ}

theorem gap_scale (ha : 0 < a) (hab : a < b) :
    ∀ᶠ t in 𝓝[>] 0, GapScale betaC 2 irCost (radius b t) (radius a t) := by
  obtain ⟨_,h⟩ := sharp_envelope_lattice
  obtain ⟨m,hm⟩ := uniform_gapScale h Sliding.infrared irCost_pos.le
  filter_upwards [(radius_top (ha.trans hab)).eventually_ge_atTop m,radius_order ha hab 32]
    with t ht hgap
  exact hm _ _ ht hgap

theorem path_scales :
    ∃ K : ℝ, 0 < K ∧ ∀ n N : ℕ, 0 < n → n ≤ N → PathScales betaC 2 irCost K n N := by
  obtain ⟨_,h⟩ := sharp_envelope_lattice
  exact uniform_pathScales h irCost_pos.le Sliding.infrared

theorem Rapid.route (ha : 0 < a) (hab : a < b) (hbc : b < c) (hK : 0 ≤ K) :
    Rapid (fun t => routeError K (radius c t) (radius b t) (radius a t)) :=
  (Poly.const hK).mul_rapid ((Rapid.path (ha.trans hab) hbc).add (Rapid.path ha hab))

theorem step_slack (ha : 0 < a) (hK : 0 ≤ K) :
    ∀ᶠ t in 𝓝[>] 0, qSlack (betaC-t) 2 irCost K
      (logPrice (radius (a+7) t) (radius (a+5) t)) (threshold t)
      (radius (a+9) t) (radius (a+6) t) (radius (a+14) t) (radius (a+10) t)
      (radius (a+2) t) (radius (a+15) t) (radius (a+2) t) (radius (a+1) t)
      (radius a t) (radius (a+3) t) (farRadius t) (binCount t) ≤ relative t / B t := by
  have he := Rapid.mesh (show 0 < a+5 by linarith) (show a+5 < a+7 by linarith)
  have hp := Rapid.price (show 0 < a+2 by linarith) (show a+2 < a+6 by linarith)
    (show a+6 < a+9 by linarith) (show 0 < a+10 by linarith)
    (show a+10 < a+14 by linarith) he
  have hs := Rapid.strip (show 0 < a+2 by linarith) (show 0 < a+3 by linarith)
    (show 0 < a+10 by linarith) (by linarith)
  have hi := (Poly.const zero_le_two).mul_rapid ((Poly.const hK).mul_rapid
    (Rapid.path (show 0 < a+14 by linarith) (show a+14 < a+15 by linarith)))
  have hr := Rapid.route ha (show a < a+1 by linarith) (show a+1 < a+2 by linarith) hK
  have hb := (((Poly.bubble.mul_rapid (hi.add hp)).add hs).add hr).budget omitCost
  filter_upwards [hb,omission (a+2) (a+3) (a+10)] with t h ho
  unfold qSlack
  refine le_trans ?_ h
  exact (add_le_add (add_le_add le_rfl ho) le_rfl).trans_eq (by unfold B; ring)

theorem step (ha : 0 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ t in 𝓝[>] 0,
      QStep (betaC-t) (radius (a+20) t) (radius a t) (C*relative t) := by
  obtain ⟨K,hK,hpath⟩ := path_scales
  obtain ⟨U,hU,hrec⟩ := reciprocal_near
  let C := max 1 (2*U*shellCost (a+3))
  refine ⟨C,le_max_left _ _,?_⟩
  filter_upwards [CutoffRange.eventually,hrec,step_slack ha hK.le,
    shell_lead (show 0 < a+3 by linarith) (show 0 < a+15 by linarith) hU,
    pins (show 0 < a+5 by linarith) (show a+5 < a+7 by linarith),
    gap_scale (show 0 < a+6 by linarith) (show a+6 < a+9 by linarith),
    gap_scale (show 0 < a+10 by linarith) (show a+10 < a+14 by linarith),
    radius_order ha (show a < a+1 by linarith) 2,
    radius_order (show 0 < a+1 by linarith) (show a+1 < a+2 by linarith) 2,
    radius_order (show 0 < a+2 by linarith) (show a+2 < a+3 by linarith) 2,
    radius_order (show 0 < a+3 by linarith) (show a+3 < a+5 by linarith) 2,
    radius_order (show 0 < a+5 by linarith) (show a+5 < a+6 by linarith) 2,
    radius_order (show 0 < a+6 by linarith) (show a+6 < a+7 by linarith) 2,
    radius_order (show 0 < a+7 by linarith) (show a+7 < a+9 by linarith) 2,
    radius_order (show 0 < a+9 by linarith) (show a+9 < a+10 by linarith) 2,
    radius_order (show 0 < a+10 by linarith) (show a+10 < a+14 by linarith) 2,
    radius_order (show 0 < a+14 by linarith) (show a+14 < a+15 by linarith) 2,
    radius_order (show 0 < a+15 by linarith) (show a+15 < a+20 by linarith) 2,
    radius_bounds (show 0 < a+20 by linarith)]
    with t ht hU' hs hl hpin hnear hfar h₀ h₁ h₂ h₃ h₅ h₆ h₇ h₉ h₁₀ h₁₄ h₁₅ h₂₀
  have ht₀ := ht.pos
  have hw : 0 ≤ relative t := by unfold relative width; positivity
  obtain ⟨hγ,hc,hG⟩ := ht.subcritical
  obtain ⟨hA,hi⟩ := bin_cover ht
  have hd := h₂₀.1
  have hprice : 0 ≤ logPrice (radius (a+7) t) (radius (a+5) t) := (Real.exp_pos _).le
  have g : MarkScale betaC (betaC-t) 2 irCost (radius (a+9) t) (radius (a+6) t)
      (radius (a+14) t) (radius (a+10) t) (radius (a+2) t) :=
    ⟨hnear,hfar,hγ,hc,by omega,by omega⟩
  have ha₁ := hpath (radius (a+15) t) (radius (a+14) t) (by omega) (by omega)
  have ha₂ := hpath (radius (a+2) t) (radius (a+1) t) (by omega) (by omega)
  have ha₃ := hpath (radius (a+1) t) (radius a t) (by omega) (by omega)
  have hb := zero_le_one.trans (ht.clock_bounds.1.trans ht.clock_bounds.2.1)
  exact g.qstep ha₁ ha₂ ha₃ hK.le hG (Sliding.infrared_at hγ hc)
    hprice (threshold_pos ht₀) hpin
    (by omega) (by omega) (by omega) (by omega) (by omega) le_rfl
    (by omega) (by omega) (by omega) (p := radius (a+3) t) (by omega)
    (by omega) (by omega) (by omega) hA hi (hU' _)
    (hl.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw))
    (hs.trans (div_le_div_of_nonneg_right (le_mul_of_one_le_left hw (le_max_left _ _)) hb))

end
end IsingLattice.Narrow
