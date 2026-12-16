import Ising4D.formal.GestScale
import Ising4D.formal.NarrowShift

/-!
# The actual disconnection at the two cuts

Use the undepleted model. Retain the difference between the two
finite local probabilities so that it can be bounded by q_short
at the warmer scale. The exhaustion is always taken after the two
deficits, the detector and the test have been fixed.
-/

namespace IsingLattice.Gest
noncomputable section
open IsingCurrent Price Detector ConnectedHit FreeEndpoint Finset
open Filter Real Thermal Narrow PalmEstimate
open scoped Classical Topology

variable {S : Finset Site} {θ γ B I K : ℝ} {C : Cut} {l D d L r R : ℕ}
variable {a b : S}

/-- Thin annular correction at a homogeneous parameter. -/
theorem Scales.q_cut (g : Scales θ B I K C l D d L r R)
    (hγ : 0 ≤ γ) (hs : Summable (G γ)) (ht : γ ≤ θ) (hK : 0 ≤ K)
    (ha : a.val = 0) (hb : spinRadius S b ≤ l) :
    let H := spinGraph S
    let h := palmWeight S γ
    let cut := Price.restricted H (fun _ => γ) a b h h (spinRadius S) d C
    let qS := finiteApart γ S 0 b.val (fun _ => 1)
    qS ≤ cut + upperError B I C d r R ∧
    cut ≤ qS + (finiteLocalQ γ b.val (box d) S - finiteLocalQ γ b.val (box C.R) S) +
      lowerError B I K C l D d := by
  dsimp only
  have hq := apart_price hγ S a b
  rw [ha] at hq
  rw [hq,localQ_price γ S d a b ha,localQ_price γ S C.R a b ha]
  let j := fun _ : bonds S => γ
  let h := palmWeight S γ
  have hw := PalmRule.full S hγ hs
  have hj : ∀ e, 0 ≤ j e := fun _ => hγ
  have hle : ∀ e, j e ≤ γ := fun _ => le_rfl
  refine ⟨g.cut_upper hγ hs ht hj hle hw hw a b ∅ (by simp),?_⟩
  obtain ⟨hl,hD,hd,_⟩ := g.order
  have hm := (hl.trans hD).trans hd
  have hM := C.ml.le.trans (C.lu.trans (C.uv.trans C.vM))
  have hR := hd.trans (hM.trans C.MR)
  have hδ := crossRate_nonneg g.inner.tail_nonneg g.inner.ir_nonneg
    g.detector.middle g.detector.outer
  have hv : spinRadius S a ≤ l := by simp [spinRadius,ha]
  apply (restricted_lower (spinGraph S) j a b h h (spinRadius S) d C
    (spinRadius_height S) (hv.trans hm) (hb.trans hm) hR hj hw.nonneg hw.nonneg
    (middle_rate g hj (fun _ => ht) a b)).trans
  apply add_le_add le_rfl
  have h₁ := mul_le_of_le_one_left hδ (two_cap hγ hs hj hle hw hw a b)
  have h₂ := (mul_le_of_le_one_right
    (oneFailure_nonneg (spinGraph S) j a h (spinRadius S) C.M C.R hj hw.nonneg)
    (weight_cap_palm hγ hs j hj hle b h hw.le)).trans
      (one_failure g hγ hs ht hj hle hw ((hv.trans hm).trans hM))
  have h₃ := (mul_le_of_le_one_left
    (oneFailure_nonneg (spinGraph S) j b h (spinRadius S) C.M C.R hj hw.nonneg)
    (weight_cap_palm hγ hs j hj hle a h hw.le)).trans
      (one_failure g hγ hs ht hj hle hw ((hb.trans hm).trans hM))
  have h₄ : 0 ≤ routeError K l D d := by unfold routeError pathProfile; positivity
  rw [lowerError]
  linarith only [h₁,h₂,h₃,h₄]

theorem close_limit {α : Type*} {l : Filter α} {f : α → ℝ} {x ε : ℝ}
    (h : Tendsto f l (𝓝 x)) (he : 0 < ε) :
    ∀ᶠ i in l, |f i - x| ≤ ε := by
  filter_upwards [h.eventually (Metric.ball_mem_nhds _ he)] with i hi
  simpa only [Metric.mem_ball,Real.dist_eq] using hi.le

theorem cut_arithmetic {Q q₀ U D d f x z δ ε A B : ℝ}
    (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hB : 0 ≤ B) (he : ε ≤ δ)
    (hu : |U-Q| ≤ ε) (hd : |D-d| ≤ ε) (hf : |f-x| ≤ ε)
    (h₁ : U ≤ z+ε) (h₂ : z ≤ U+(D-f)+ε)
    (hh : d-x ≤ A*δ) (hl : q₀-δ ≤ d) (hr : d ≤ q₀+B*δ) :
    |Q-z| ≤ (A+B+4)*δ ∧ |D-q₀| ≤ (A+B+4)*δ := by
  rw [abs_le] at hu hd hf
  rw [abs_le,abs_le]
  have ha := mul_nonneg hA hδ
  have hb := mul_nonneg hB hδ
  constructor <;> constructor <;>
    linarith only [hδ,ha,hb,he,hu.1,hu.2,hd.1,hd.2,hf.1,hf.2,h₁,h₂,hh,hl,hr]

theorem q_window :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s : ℝ, 0 < s → s ≤ t →
    ∀ e : Site, l1 e = 1 → ∀ᶠ S : Finset Site in atTop,
      ∀ a b : S, a.val = 0 → b.val = e →
      let γ := betaC-s
      let d := radius 395 t
      let h := palmWeight S γ
      let cut := Price.restricted (spinGraph S) (fun _ => γ) a b h h (spinRadius S) d (wall t)
      let cost := A * (relative t * q (betaC-t))
      |q γ - cut| ≤ cost ∧
      |Price.localJ (spinGraph S) (fun _ => γ) a b h h (spinRadius S) d - q (betaC-t)| ≤ cost := by
  obtain ⟨A,hA,ha⟩ := q_short (a := 395) (b := 305) (by norm_num) (by norm_num)
  obtain ⟨B,hB,hb⟩ := local_q_shift (a := 395) (b := 305) (by norm_num) (by norm_num)
  obtain ⟨K,hK,hk⟩ := physical
  refine ⟨A+B+4,by positivity,?_⟩
  filter_upwards [ha,hb,hk,wall_eq,q_absorb,CutoffRange.eventually,
    physical_upper ((3:ℕ):ℝ),physical_lower hK.le ((3:ℕ):ℝ),
    (radius_top (a := 405) (by norm_num)).eventually_ge_atTop 1]
    with t hshort hshift hscale hw hq ht h₁ h₂ h₀ s hs hst e he
  let γ := betaC-s
  let d := radius 395 t
  let R := (wall t).R
  have hp := ht.pos
  have hε : 0 < 1/(T t)^3 := by positivity
  obtain ⟨hγ,hsum,hub,_⟩ := Temperature.pair_parameters ht hs hst
  have hA' := finiteApart_tendsto hγ 0 e _ (Endpoint.majorant_one (G_nonneg hγ) hsum _)
  rw [sub_zero,limitApart_one hγ hsum e he] at hA'
  have hD := finiteLocalQ_tendsto hγ hsum e (box d)
  have hR := finiteLocalQ_tendsto hγ hsum e (box R)
  have hd : d ≤ R := hscale.order.2.2.1.trans ((wall t).ml.le.trans
    ((wall t).lu.trans ((wall t).uv.trans ((wall t).vM.trans (wall t).MR))))
  have hR' : R ≤ radius 305 t := hw.2.2.2.1.le
  have hx := (hshort s hs hst d R le_rfl hd hR' e he).2
  rw [← relative_eq ht.pos,mul_assoc] at hx
  obtain ⟨hy,hz⟩ := hshift s hs hst d le_rfl (hd.trans hR') e he
  rw [sub_mul,one_mul] at hy
  rw [add_mul,one_mul,mul_assoc] at hz
  rw [rpow_natCast] at h₁ h₂
  filter_upwards [close_limit hA' hε,close_limit hD hε,close_limit hR hε]
    with S hu hd' hr a b ha' hb'
  have hb₀ : spinRadius S b ≤ radius 405 t := by
    rw [spinRadius,hb']
    exact (maxRadius_le_l1 e).trans (he.le.trans h₀)
  obtain ⟨hc,hc'⟩ := Scales.q_cut hscale hγ hsum hub hK.le ha' hb₀
  rw [hb'] at hc hc'
  dsimp only
  rw [← localQ_price _ _ _ a b ha',hb']
  exact cut_arithmetic (hε.le.trans hq) hA.le hB.le hq hu hd' hr
    (hc.trans (add_le_add le_rfl h₁)) (hc'.trans (add_le_add le_rfl h₂)) hx hy hz

end
end IsingLattice.Gest
