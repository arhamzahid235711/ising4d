import Ising4D.formal.GestQCut
import Ising4D.formal.GestFactor

/-!
# Exterior response from the thermal window

The local q comparison and the restricted detector comparison have
the same χ denominators. Only the final scalar estimate divides
by the strictly positive q at the warmer temperature. The exterior
test remains in finite volume at arbitrary shifted interior roots.
-/

namespace IsingLattice.Gest
noncomputable section
open IsingCurrent Price Detector Charges Cylinder Depleted
open Real Filter Thermal Narrow PalmEstimate
open scoped Classical Topology

variable {S : Finset Site} {γ t s : ℝ}

theorem bare_profile (S : Finset Site) (γ : ℝ) :
    Modified.profile (varied γ γ ∅) S = fun _ => γ := by
  rw [varied,eraseSites_empty,incidentPath_top]
  rfl

theorem bare_mask (γ : ℝ) (a : S) :
    masked S ∅ a (Charges.star γ) = palmWeight S γ := by
  funext x
  simp [Charges.masked,terminalWeight,pullback,Charges.star,palmWeight]

theorem ratio_bound {q₀ q₁ v x y A E ε : ℝ} (hp : 0 < q₀)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (h₁ : |q₁-v| ≤ A*(E*q₀)) (h₂ : |x-q₀| ≤ A*(E*q₀))
    (h₃ : |v-x*y| ≤ 2*ε) (he : ε ≤ E*q₀) :
    |q₁/q₀-y| ≤ (2*A+2)*E := by
  have h₄ : |x*y-q₀*y| ≤ A*(E*q₀) := by
    rw [← sub_mul,abs_mul,abs_of_nonneg hy]
    exact (mul_le_of_le_one_right (abs_nonneg _) hy').trans h₂
  rw [abs_le] at h₁ h₃ h₄
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith only [h₁.1,h₁.2,h₃.1,h₃.2,h₄.1,h₄.2,he]

theorem q_exterior_of_factor
    (h : ∀ᶠ t in 𝓝[>] 0, ∀ s : ℝ, 0 < s → s ≤ t → ∀ᶠ S : Finset Site in atTop,
      ∀ a b a' b' : S, spinRadius S a ≤ radius 350 t → spinRadius S b ≤ radius 350 t →
      spinRadius S a' ≤ radius 350 t → spinRadius S b' ≤ radius 350 t →
      let γ := betaC-s
      let d := radius 395 t
      let f := palmWeight S γ
      |Price.restricted (spinGraph S) (fun _ => γ) a b f f (spinRadius S) d (wall t) -
        Price.localJ (spinGraph S) (fun _ => γ) a b f f (spinRadius S) d *
        exterior S γ ∅ a' b' (wall t)| ≤ 2*(1/(T t)^3)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s : ℝ, 0 < s → s ≤ t →
      ∀ᶠ S : Finset Site in atTop, ∀ a' b' : S, maxRadius a'.val ≤ radius 350 t →
      maxRadius b'.val ≤ radius 350 t →
      |q (betaC-s)/q (betaC-t) - exterior S (betaC-s) ∅ a' b' (wall t)| ≤ K*relative t := by
  obtain ⟨A,hA,hq⟩ := q_window
  refine ⟨2*A+2,by positivity,?_⟩
  filter_upwards [h,hq,q_absorb,CutoffRange.eventually,
    (radius_top (a := 350) (by norm_num)).eventually_ge_atTop 1]
    with t ht hq' hε hc hl s hs hst
  let e := step 0
  have he : l1 e = 1 := (l1_one _).mpr ⟨0,Or.inl rfl⟩
  have hp := q_pos hc.subcritical.1 hc.subcritical.2.2
  obtain ⟨hγ,hsum,_,_⟩ := Temperature.pair_parameters hc hs hst
  filter_upwards [ht s hs hst,hq' s hs hst e he,eventually_site 0,eventually_site e]
    with S hf hu hz he' a' b' ha' hb'
  let a : S := ⟨0,hz⟩
  let b : S := ⟨e,he'⟩
  have ha : spinRadius S a ≤ radius 350 t := by simp [a,spinRadius]
  have hb : spinRadius S b ≤ radius 350 t := (maxRadius_le_l1 e).trans (he.le.trans hl)
  obtain ⟨h₁,h₂⟩ := hu a b rfl rfl
  obtain ⟨hy,hy'⟩ := exterior_bounds hγ hsum ∅ a' b' (wall t)
  exact ratio_bound hp hy hy' h₁ h₂ (hf a b a' b' ha hb ha' hb') hε


theorem q_exterior :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s : ℝ, 0 < s → s ≤ t →
      ∀ᶠ S : Finset Site in atTop, ∀ a' b' : S, maxRadius a'.val ≤ radius 350 t →
      maxRadius b'.val ≤ radius 350 t →
      |q (betaC-s)/q (betaC-t) - exterior S (betaC-s) ∅ a' b' (wall t)| ≤ K*relative t := by
  apply q_exterior_of_factor
  filter_upwards [deep_factor 3,wall_eq,CutoffRange.eventually] with t hf hw ht s hs hst
  have hγ := sub_nonneg.mpr (hst.trans ht.2.1.le)
  filter_upwards [hf s hs hst] with S hh a b a' b' ha hb ha' hb'
  have hv := hh (u := betaC-s) (X := ∅) (W := ∅) (C := wall t)
    ⟨hγ,le_rfl⟩ (by simp) (by simp) le_rfl hw.1.ge ha hb ha' hb'
  simp only [Set.union_empty,bare_profile,bare_mask] at hv
  exact hv

end
end IsingLattice.Gest
