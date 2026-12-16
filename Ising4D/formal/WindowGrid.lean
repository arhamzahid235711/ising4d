import Ising4D.formal.RatioCosts
import Ising4D.formal.NarrowGrid

/-!
# Realising the three endpoint comparisons on fixed thermal windows

All products use one common finite-volume threshold after fixing t.
The exterior reference is rooted at zero in all three. Ratios and
the terminal cutoff are established before the applications.
-/

namespace IsingLattice.FreeEndpoint

noncomputable section

open IsingCurrent Detector Filter Real Thermal Narrow PalmEstimate Grid
open scoped Classical Topology

variable {a b c d β δ t : ℝ} {m M : ℕ}

theorem one_product (hβ : 0 ≤ β)
    (q : Comparison β 0 (fun _ => (chi β)⁻¹) m m M δ) :
    ∀ᶠ S : Finset Site in atTop, ∀ x z : S, maxRadius x.val ≤ m → z.val = 0 →
      OneProduct (spinGraph S) (spinRadius S) (fun _ => β) (chi β)⁻¹ x z m M δ := by
  filter_upwards [q] with S hS x z hx hz U F hu hf bu bf
  have hh : TwoEnds S 0 m M β (fun _ => β) (fun _ => β) (fun _ => β) ∅ ∅ :=
    ⟨⟨fun _ => hβ,le_rfl,le_rfl,le_rfl,le_rfl,fun _ _ => rfl,fun _ _ => rfl,
        Set.empty_subset _,Set.empty_subset _⟩,fun _ _ => rfl,fun _ _ => rfl⟩
  have hi (e) (he : inside (spinGraph S) (spinRadius S) m e) : insideCut S 0 m e := by
    simpa only [insideCut,radiusAt,sub_zero] using not_lt.mp (not_or.mp he).1
  have ho (e) (he : outside (spinGraph S) (spinRadius S) M e) : outsideCut S 0 M e := by
    simpa only [outsideCut,radiusAt,sub_zero] using not_lt.mp (not_or.mp he).1
  have hp : PairObserves (insideCut S 0 m) (outsideCut S 0 M)
      (fun r l => U r * F l) :=
    fun r l r' l' hr hl => congrArg₂ (· * ·)
      (hu r r' (fun e he => hr _ (hi e he))) (hf l l' (fun e he => hl _ (ho e he)))
  have hq := hS _ _ _ _ _ hh x z (by simpa [radiusAt] using hx) (by simp [radiusAt,hz])
    1 (fun _ r l => U r * F l) (fun _ => hp) zero_le_one (fun _ r l => by
      rw [abs_mul]
      exact mul_le_one₀ (bu _) (abs_nonneg _) (bf _))
  simp only [Set.empty_union,one_mul,terminalObserve_const_mul] at hq
  have he (w : ℝ) : terminalObserve (spinGraph S) (fun _ => β) ∅ x
      (fun _ => (chi β)⁻¹) (fun _ r => U r * w) =
      terminalObserve (spinGraph S) (fun _ => β) ∅ x (fun _ => (chi β)⁻¹)
        (fun _ => U) * w := by
    rw [mul_comm _ w,← terminalObserve_const_mul]
    simp only [mul_comm w]
  rw [he] at hq
  simpa only [singleDraw_terminal] using hq

theorem products_at (hβ : 0 ≤ β) (W : Windows)
    (h₁ : Comparison β 0 (fun _ => (chi β)⁻¹) W.n W.n W.N₁ δ)
    (h₂ : Comparison β 0 (fun _ => (chi β)⁻¹) W.C.R W.C.R W.N₂ δ)
    (h₃ : Comparison β 0 (fun _ => (chi β)⁻¹) W.D.R W.D.R W.N₃ δ)
    (x : Site) (hx : maxRadius x ≤ W.n) : ProductsAt β δ W x := by
  filter_upwards [one_product hβ h₁,one_product hβ h₂,one_product hβ h₃]
    with S hu hv hw a z ha hz
  rw [← ha] at hx
  exact ⟨hu a z hx hz,hv a z (hx.trans W.early) hz,
    hw a z (hx.trans (W.early.trans W.nested)) hz⟩

theorem clock_lower (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] 0, T t ≤ (radius a t:ℝ) := by
  filter_upwards [CutoffRange.eventually,radius_bounds ha,width_small 1,
    log_small 4 (show (0:ℝ) < 1/100 by norm_num)] with t ht hr hw hl
  have hp : 0 < (radius a t:ℝ) := by
    exact_mod_cast (by have := hr.1; omega : 0 < radius a t)
  apply (log_le_log_iff ht.pos hp).mp
  change 4*log (T t) ≤ width t at hl
  linarith only [hr.2.2.2.1,hw,hl]

theorem outer_log (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] 0, log ((radius a t:ℝ)+2) ≤ T t := by
  filter_upwards [CutoffRange.eventually,radius_bounds ha] with t ht hr
  have hp : (2:ℝ) ≤ radius a t := by exact_mod_cast hr.1
  have hu := log_le_log (by positivity : 0 < (radius a t:ℝ)+2)
    (show (radius a t:ℝ)+2 ≤ (radius a t:ℝ)*2 by linarith only [hp])
  rw [log_mul (by linarith only [hp] : (radius a t:ℝ) ≠ 0) (by norm_num)] at hu
  linarith only [hu,hr.2.2.2.2.1,ht.2.2.1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem outer_near (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] 0, (radius a t:ℝ)^2 * T t^40 ≤ chi (betaC-t) := by
  have h := half_pos ha
  filter_upwards [CutoffRange.eventually,grid_cutoff,radius_bounds h,
    radius_power h (half_lt_self ha) 20,
    (eventually_le_nhds (half_pos critical_point_bounds.1)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))]
    with t ht hc hr hp hβ
  have hu := pow_le_pow_left₀ (by positivity) hp 2
  rw [mul_pow,← pow_mul] at hu
  exact hu.trans ((hc.restrict ht.1.le hr.2.2.2.2.2).row ht.1 hβ)

theorem detector_cut (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ∀ᶠ t in 𝓝[>] 0, ∃ C : Cut, C.m = radius d t ∧ C.R = radius a t ∧ CutRatios (T t) C := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  filter_upwards [radius_power ha hab 50,radius_power hb hbc 50,
    radius_power hc hcd 50,T_atTop.eventually_ge_atTop 32,outer_log ha,
    Temperature.radius_lt hc hcd] with t h₃ h₂ h₁ ht hu hl
  have hm := ratio_gap ht h₂
  have hr := ratio_gap ht h₃
  let C : Cut := ⟨radius d t,radius c t,2*radius c t,radius b t/2,
    radius b t,radius a t,hl,by omega,by omega,by omega,by omega⟩
  exact ⟨C,rfl,rfl,h₁,h₂,h₃,rfl,rfl,hu⟩

/-- Fixed offsets supply the three comparisons in RatioCuts with a
common exterior reference and the prescribed inverse-power budget. -/
theorem eventually_windows :
    ∀ᶠ t in 𝓝[>] 0, ∃ W : Windows, WindowRatios t W ∧
      radius 400 t ≤ W.s ∧ radius 350 t ≤ W.n ∧
        ∀ x, maxRadius x ≤ W.n → ProductsAt (betaC-t) (1/T t^36) W x := by
  filter_upwards [CutoffRange.eventually,
    detector_cut (a := 290) (b := 300) (c := 310) (d := 320)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    detector_cut (a := 240) (b := 250) (c := 260) (d := 270)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    Temperature.radius_lt (a := 340) (b := 400) (by norm_num) (by norm_num),
    Temperature.radius_lt (a := 340) (b := 350) (by norm_num) (by norm_num),
    Temperature.radius_lt (a := 330) (b := 340) (by norm_num) (by norm_num),
    Temperature.radius_lt (a := 320) (b := 330) (by norm_num) (by norm_num),
    Temperature.radius_lt (a := 280) (b := 290) (by norm_num) (by norm_num),
    Temperature.radius_lt (a := 270) (b := 280) (by norm_num) (by norm_num),
    Temperature.radius_lt (a := 230) (b := 240) (by norm_num) (by norm_num),
    radius_bounds (a := 340) (by norm_num),clock_lower (a := 320) (by norm_num),
    outer_near (a := 230) (by norm_num),
    deep_comparison (a := 330) (b := 340) (by norm_num) (by norm_num) 36,
    deep_comparison (a := 280) (b := 290) (by norm_num) (by norm_num) 36,
    deep_comparison (a := 230) (b := 240) (by norm_num) (by norm_num) 36]
      with t ht hC hD hsn hu hn hf h₂ hm h₃ hp hl he q₁ q₂ q₃
  obtain ⟨C,hcm,hcr,hc⟩ := hC
  obtain ⟨D,hdm,hdr,hd⟩ := hD
  rw [← hcm] at hf hl
  rw [← hdm] at hm
  rw [← hcr] at h₂ q₂
  rw [← hdr] at h₃ q₃
  let W : Windows := ⟨C,D,radius 400 t,radius 340 t,radius 330 t,radius 280 t,radius 230 t,
    hsn.le,hn.le,hf,h₂.le,hm,h₃.le⟩
  exact ⟨W,⟨(by decide : 1 ≤ 2).trans hp.1,hl,he,hc,hd⟩,le_rfl,hu.le,
    products_at (sub_nonneg.mpr ht.2.1.le) W (q₁ _ ht.1 le_rfl 0) (q₂ _ ht.1 le_rfl 0)
      (q₃ _ ht.1 le_rfl 0)⟩

end
end IsingLattice.FreeEndpoint
