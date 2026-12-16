import Ising4D.formal.GestScale
import Ising4D.formal.ChargeMix

/-!
# The rooted component split at two physical windows

For any fixed 0 < a < b the entire rooted component outside R_a and
its part inside R_b may be tested jointly. The bound holds at any
smaller deficit s. The intermediate truncation is removed after the
temperatures and all five observation radii have been fixed.
-/

namespace IsingLattice.Gest
noncomputable section
open Finset Filter Real Cylinder PalmEstimate Thermal Narrow
open scoped Classical Topology

variable {a b c d e : ℝ}

theorem split_at (ha : 0 < a) (hac : a < c) (hcd : c < d) (hde : d < e) (heb : e < b)
    (P : ℝ) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s : ℝ, 0 < s → s ≤ t →
      ∀ (hγ : 0 ≤ betaC-s) (hs : Summable (G (betaC-s))) (E : Finset Site),
      (∀ z ∈ E, radius a t ≤ maxRadius z) →
      (palmWeights hγ hs 0).Split (fun Q => box (radius b t) ∩ Q)
        (fun Q => E ∩ Q) (1/(T t)^P) := by
  have hc := ha.trans hac
  have hd := hc.trans hcd
  have he := hd.trans hde
  have hb := he.trans heb
  have hA : 0 < 2/(e-d) := div_pos (by norm_num) (sub_pos.mpr hde)
  obtain ⟨J₀,hJ⟩ := Grid.ordinary_exterior dp_lattice dpStart_pos dpConstant_pos hA
    (show (0:ℝ) < 1/100 by norm_num)
  obtain ⟨_,hw⟩ := dp_lattice.envelope_of_ir dpStart_pos dpConstant_pos Sliding.infrared
  obtain ⟨K,hK,hP⟩ := uniform_pathScales hw Grid.criticalIR_pos.le Sliding.infrared
  obtain ⟨_,m₀,hg⟩ := Grid.lattice_ceiling
  filter_upwards [CutoffRange.eventually,near_critical_interval,grid_cutoff,
    radius_bounds hb,radius_bounds he,radius_bounds hd,
    (radius_log_top hd).eventually_ge_atTop J₀,(radius_top hc).eventually_ge_atTop m₀,
    radius_order ha hac 32,Temperature.radius_lt hc hcd,Temperature.radius_lt hd hde,
    Temperature.radius_lt he heb,Temperature.radius_gap_le hd hde,
    Temperature.grid_rate hd hde (P+1),Temperature.path_rate he heb hK.le (P+1),
    gap_price ha hac (P+1),Temperature.absorb 14 P]
    with t ht hβ hcut h₁ h₂ h₃ hj hm h₄ h₅ h₆ h₇ hd' hx hy hz hε s hs' hst hγ hs E hE
  have hp := ht.pos
  have hq : 0 < 1/(T t)^(P+1) := by positivity
  have hcut' := Temperature.cutoff_antitone (hcut.restrict ht.1.le h₃.2.2.2.2.2) hst
  have hsβ : s ≤ betaC/2 := by linarith only [hβ.1,hst]
  have hw := hJ hs' hsβ hcut' hγ hs (by have := h₂.1; omega) h₆ hj hd'
  have he' := hP _ _ (show 0 < radius b t by have := h₁.1; omega) h₇.le
  have hI := PathScales_miss he' h₇.le hγ hs (sub_le_self _ hs'.le)
  have hG := hg.ready _ _ hm h₄
  have hO := GapScale_extra hG hγ hs (sub_le_self _ hs'.le) hE
  have hinner := transfer_inner hγ hs hq.le (hI.trans (ENNReal.ofReal_le_ofReal hy))
  have houter := transfer_outer hγ hs hq.le hq
    (hO.trans (ENNReal.ofReal_le_ofReal (hz _ le_rfl)))
  have h := Charges.price_split hγ hs (radius b t) (radius e t) (radius c t) E
    (Eventually.of_forall fun D => ExteriorTV.detectors hγ hs (hw D) h₅) hinner houter
  intro f hf
  exact (h f hf).trans (by linarith only [hx,hε])

theorem price_split (ha : 0 < a) (hab : a < b) (P : ℝ) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s : ℝ, 0 < s → s ≤ t →
      ∀ (hγ : 0 ≤ betaC-s) (hs : Summable (G (betaC-s))) (E : Finset Site),
      (∀ z ∈ E, radius a t ≤ maxRadius z) →
      (palmWeights hγ hs 0).Split (fun Q => box (radius b t) ∩ Q)
        (fun Q => E ∩ Q) (1/(T t)^P) :=
  split_at (c := (3*a+b)/4) (d := (a+b)/2) (e := (a+3*b)/4) ha
    (by linarith) (by linarith) (by linarith) (by linarith) P

theorem avg_pointwise {α ι : Type*} {l : Filter ι}
    (W : PalmWeights α) (F : ι → α → ℝ) (H : α → ℝ)
    (hf : ∀ i x, |F i x| ≤ 1) (hh : ∀ x, Tendsto (fun i => F i x) l (𝓝 (H x))) :
    Tendsto (fun i => W.avg (F i)) l (𝓝 (W.avg H)) := by
  apply tendsto_tsum_of_dominated_convergence (f := fun i x => W.w x * F i x)
    W.total.summable (fun x => (hh x).const_mul _)
  apply Eventually.of_forall
  intro i x
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (W.nonneg x)]
  exact mul_le_of_le_one_right (W.nonneg x) (hf i x)

theorem whole_outside (W : PalmWeights (Finset Site)) (r R : ℕ) (δ : ℝ)
    (h : ∀ E : Finset Site, (∀ z ∈ E, R ≤ maxRadius z) →
      W.Split (fun Q => box r ∩ Q) (fun Q => E ∩ Q) δ) :
    W.Split (fun Q => box r ∩ Q) (fun Q => Q \ box R) δ := by
  intro F hF
  let f := fun (S P Q : Finset Site) => F (box r ∩ P) ((S \ box R) ∩ Q)
  let g := fun (P Q : Finset Site) => F (box r ∩ P) (Q \ box R)
  have hu (P Q : Finset Site) : Tendsto (fun S => f S P Q) atTop (𝓝 (g P Q)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop Q] with S hS
    have he : (S \ box R) ∩ Q = Q \ box R := by
      ext z
      simp only [mem_inter,mem_sdiff]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hS h.1,h.2⟩,h.1⟩⟩
    simp only [f,g,he]
  have h₁ := avg_pointwise W (fun S P => f S P P) (fun P => g P P)
    (fun _ _ => hF _ _) (fun P => hu P P)
  have h₂ := avg_pointwise W (fun S P => W.avg (f S P)) (fun P => W.avg (g P))
    (fun _ _ => W.avg_abs fun _ => hF _ _)
    (fun P => avg_pointwise W (fun S => f S P) (g P) (fun _ _ => hF _ _) (hu P))
  apply le_of_tendsto (h₁.sub h₂).abs
  exact Eventually.of_forall fun S => h (S \ box R) (fun _ hz =>
    (lt_of_not_ge fun hx => (mem_sdiff.mp hz).2 (maxRadius_le.mp hx)).le) F hF

theorem palm_split (ha : 0 < a) (hab : a < b) (P : ℝ) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s : ℝ, 0 < s → s ≤ t →
      ∀ (hγ : 0 ≤ betaC-s) (hs : Summable (G (betaC-s))),
      (palmWeights hγ hs 0).Split (fun Q => box (radius b t) ∩ Q)
        (fun Q => Q \ box (radius a t)) (1/(T t)^P) := by
  filter_upwards [price_split ha hab P] with t h s hs' hst hγ hs
  exact whole_outside _ _ _ _ (h s hs' hst hγ hs)

end
end IsingLattice.Gest
