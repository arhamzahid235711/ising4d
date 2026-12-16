import Ising4D.formal.PinBudget

/-!
# The four-pin upper comparison at the thermal offsets

All roots, displacements and outer cutoffs are allowed at the fixed
temperature. Only legs retained by the explicit cutoff enter the
comparison. The displacement of a terminal has no effect on the
volume error after the finite-set limit.
-/

namespace IsingLattice.Narrow
noncomputable section
open Filter Real Thermal PalmEstimate Charges Grid
open scoped Topology

variable {a b c d l : ℝ}

/-- A freely chosen inverse power can be spent on the upper price. -/
theorem upper_at_radii (hl : 0 < l) (hla : l < a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (n : ℕ) :
    ∀ᶠ t in 𝓝[>] 0, ∀ v w : Site, ∀ N : ℕ,
      UniformLabels (betaC-t) (threshold t) (1/T t^n) v w
        (radius l t) N (radius d t) (radius c t) := by
  have ha := hl.trans hla
  have hb := ha.trans hab
  have hc := hb.trans hbc
  obtain ⟨K,hK,hpath⟩ := path_scales
  filter_upwards [CutoffRange.eventually,gap_scale hc hcd,pins ha hab,
    Rapid.pin_price ha hab hbc hcd hK.le n,
    radius_order hl hla 1,radius_order hl (hla.trans hab) 4,radius_order hb hbc 2,
    radius_bounds hc,(eventually_lt_nhds (half_pos critical_point_bounds.1)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))] with t ht hg hp hu hm hR hr hd ht' v w N
  obtain ⟨hβ,hbg,hs⟩ := ht.subcritical
  have hm' := hd.1
  have hb' : betaC/2 ≤ betaC-t := by linarith
  have hi : InfraredMajorant (betaC-t) irCost := Sliding.infrared.lower hβ hbg
  have he : 0 ≤ logPrice (radius b t) (radius a t) := (Real.exp_pos _).le
  have hh := ht.pos
  exact uniform_labels hg (half_pos critical_point_bounds.1) hb' hbg hs hi he
    (threshold_pos ht.pos) (hpath _ _ (by omega) (by omega)) (by omega)
    hR (by omega) hp ((le_div_iff₀ (by positivity)).mpr hu.2) v w N

theorem endpoint_upper :
    ∀ᶠ t in 𝓝[>] 0, ∀ v w : Site,
      UniformLabels (betaC-t) (threshold t) (1/T t^3) v w
        (radius 360 t) (farRadius t) (radius 395 t) (radius 385 t) :=
  (upper_at_radii (l := 360) (a := 365) (b := 375) (c := 385) (d := 395)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 3).mono
      (fun t h v w => h v w (farRadius t))

end
end IsingLattice.Narrow
