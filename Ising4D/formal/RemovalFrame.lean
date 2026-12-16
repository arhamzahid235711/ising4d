import Ising4D.formal.RemovalSite
import Ising4D.formal.PinSample

/-!
# Uniform pin inputs for every displaced site on the removal side

Choose the two temperature parameters first. A single volume
threshold then covers the original pole and both orientations of
every retained displaced leg, before any component is sampled.
-/

namespace IsingLattice.Charges.Removal

noncomputable section
open Filter Finset Real Narrow PalmEstimate Thermal Thermal.Physical Shifted Grid
open scoped Classical Topology

variable {S : Finset Site} {t s K : ℝ} {z x y a v : S} {pinned : Bool}

def firstError (t : ℝ) :=
  firstBound 2 irCost (pinGap t) (radius 428 t) (radius 426 t)
    (shortRadius 20 t) (shortRadius 10 t) (radius 400 t) + pinGap t

theorem rapid : Rapid firstError := by
  have he := pin_gap_rapid
  have h₁ := Rapid.gap (by norm_num : (0:ℝ)<426) (by norm_num : (426:ℝ)<428)
  have h₂ := Rapid.short_gap (by norm_num : (2:ℝ)≤10) (by norm_num : (10:ℝ)<20)
  have hx := (Poly.const (show (0:ℝ) ≤ 2 by norm_num)).mul_rapid
    (Rapid.exchange (by norm_num : (0:ℝ)<400) (by norm_num : (400:ℝ)<426)
      (by norm_num : (426:ℝ)<428))
  exact (((he.add he).add (h₁.add h₂)).add (hx.add (he.add h₂))).add he

structure Frame (t s K : ℝ) (z y : S) : Prop where
  scale : Scale t s
  centre : z.val = 0
  pin : eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) y.val
  site : ExtensionFrame betaC (betaC-s) 2 irCost K (radius 428 t) (radius 426 t)
    (shortRadius 20 t) (shortRadius 10 t) (radius 400 t) (radius 400 t) (radius 398 t)
    (radius 395 t) (radius 430 t) (radius 425 t) (radius 385 t)
    (radius 420 t) (radius 410 t) (radius 390 t)
  root : RootBound (betaC-s) (rootCost (betaC/2))
  cover : radius 400 t ≤ radius 385 t
  large : 1 ≤ radius 390 t
  rows : ∃ H η, η ≤ 1 ∧ UniformTerminal (betaC-s) 0 (radius 390 t)
    (fixedWeight (betaC-s) 0 y.val) H η
  start : PinAt S (betaC-s) z.val y.val (radius 420 t) (radius 410 t) (pinGap t)
  forward : ∀ a v : S, l1 a.val ≤ 1 →
    eligible (betaC-s) (1/T t^80) (radius 405 t) (farRadius s^2) (v.val-a.val) →
    LegAt S (betaC-s) a v (radius 420 t) (radius 410 t) (shortRadius 20 t) (pinGap t)
  reverse : ∀ v : S, v.val ∈ box (farRadius s^2) →
    eligible (betaC-s) (1/T t^80) (radius 405 t) (farRadius s^2) (v.val-y.val) →
    ReverseAt S (betaC-s) y v (shortRadius 20 t) (pinGap t)

theorem Frame.error (h : Frame t s K z y) : 0 ≤ firstError t :=
  have hp : 0 ≤ pinGap t := (Real.exp_pos _).le
  add_nonneg (h.site.scale.first_nonneg hp) hp

theorem frame :
    ∃ K : ℝ, ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s → ∀ᶠ S : Finset Site in atTop,
      ∀ z y : S, z.val = 0 →
        eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) y.val → Frame t s K z y := by
  obtain ⟨K,_,hK⟩ := pin_frame
  refine ⟨K,?_⟩
  filter_upwards [hK,Shifted.scale,pin_near,
      pin_window 410 420 (by norm_num) (by norm_num),
      short_order_radius (by norm_num : (5:ℝ)≤20) (by norm_num : (0:ℝ)<420) 1,
      radius_order (by norm_num : (0:ℝ)<410) (by norm_num : (410:ℝ)<420) 1,
      radius_order (by norm_num : (0:ℝ)<405) (by norm_num : (405:ℝ)<410) 2,
      Temperature.radius_lt (by norm_num : (0:ℝ)<360) (by norm_num : (360:ℝ)<405),
      Temperature.radius_lt (by norm_num : (0:ℝ)<385) (by norm_num : (385:ℝ)<400),
      radius_bounds (by norm_num : (0:ℝ)<390),
      (eventually_lt_nhds (half_pos critical_point_bounds.1)).filter_mono
        (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))]
    with t hg hh hn hp hm ha hb hc hd he hf s hs
  have h := hh s hs
  have ht := h.pos
  obtain ⟨hγ,_,hg'⟩ := h.cut.subcritical
  have h₀ : RootBound (betaC-s) (rootCost (betaC/2)) := root_bound
    (half_pos critical_point_bounds.1) (by linarith only [hf,hs.2.1])
  let V := box 1 ∪ box (farRadius s)
  let F := box (farRadius s^2+1)
  have hl := pin_legs (hp s hs) hγ hg' (by positivity : 0 < 1/T t^80)
    (m:=shortRadius 20 t) (p:=radius 405 t) (by omega) (by omega) V F (farRadius s^2)
  filter_upwards [hl] with S hL z y hz hy
  have hv := (mem_sdiff.mp hy.1).1
  have hn' : y.val ∈ box (farRadius s^2) :=
    maxRadius_le.mp ((maxRadius_le.mpr hv).trans
      (le_self_pow₀ ((by decide : 1 ≤ 100).trans h.remote) (by decide)))
  have hxy : eligible (betaC-s) (1/T t^80) (radius 405 t) (farRadius s^2)
      (y.val-z.val) := by
    rw [hz,sub_zero]
    refine ⟨mem_sdiff.mpr ⟨hn',fun hu => (mem_sdiff.mp hy.1).2
      (maxRadius_le.mp ((maxRadius_le.mpr hu).trans hc.le))⟩,?_⟩
    exact (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ h.time.one (by decide : 8 ≤ 80))).trans (h.adequacy.trans hy.2)
  have hz' : z.val ∈ V := mem_union_left _ (maxRadius_le.mp (by simp [hz]))
  have hy' : y.val ∈ F := maxRadius_le.mp ((maxRadius_le.mpr hn').trans (Nat.le_succ _))
  refine ⟨h,hz,hy,hg s hs,h₀,hd.le,(by decide : 1 ≤ 2).trans he.1,hn s hs _ hy,
    (hL z y hz' hy' hxy).forward,?_,?_⟩
  · intro a v ha' hv'
    exact hL a v (mem_union_left _ (maxRadius_le.mp ((maxRadius_le_l1 _).trans ha')))
      (pin_sample_box ha' hv') hv'
  intro v hv' hw
  exact (hL y v (mem_union_right _ hv)
    (maxRadius_le.mp ((maxRadius_le.mpr hv').trans (Nat.le_succ _))) hw).reverse

end
end IsingLattice.Charges.Removal
