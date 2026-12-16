import Ising4D.formal.SpectralTriple
import Ising4D.formal.EndpointTail

/-!
# Truncating the singular test in the bubble derivative

The two positive excesses above the cutoff share one product-law bound.
The comparison itself is required at a single test bounded by one,
with one division by the disconnection probability for the tail.
-/

namespace IsingLattice.Spectral
noncomputable section
open Filter Finset Endpoint Thermal
open scoped Topology

variable {β I L η : ℝ} {K : Kernel}

def clip (β L : ℝ) (v : Site) := min (singular β v) L / L

theorem clip_bound (hβ : 0 ≤ β) (hs : Summable (G β)) (hL : 0 < L) (v : Site) :
    |clip β L v| ≤ 1 := by
  rw [clip,abs_of_nonneg (div_nonneg (le_min (singular_nonneg hβ hs v) hL.le) hL.le)]
  exact (div_le_one hL).mpr (min_le_right _ _)

theorem singular_tail (hβ : 0 ≤ β) (hs : Summable (G β)) (hL : 0 < L) (v : Site) :
    0 ≤ singular β v - L * clip β L v ∧
    singular β v - L * clip β L v ≤ singularPower β v / L ^ ((3:ℝ)/4) := by
  rw [clip,mul_div_cancel₀ _ hL.ne']
  have hn := singular_nonneg hβ hs v
  have hp := Real.rpow_pos_of_pos hL ((3:ℝ)/4)
  refine ⟨sub_nonneg.mpr (min_le_left _ _),?_⟩
  rw [le_div_iff₀ hp,singularPower]
  rcases le_total L (singular β v) with h|h
  · rw [min_eq_right h]
    apply (mul_le_mul (sub_le_self _ hL.le)
      (Real.rpow_le_rpow hL.le h (by norm_num : (0:ℝ) ≤ 3/4)) hp.le hn).trans_eq
    rw [show (7:ℝ)/4 = 1+3/4 by norm_num,Real.rpow_add' hn (by norm_num),Real.rpow_one]
  · rw [min_eq_left h,sub_self,zero_mul]
    exact Real.rpow_nonneg hn _

theorem avg_scale (β : ℝ) (K : Kernel) (F : Site → ℝ) (c : ℝ) :
    avg β K (fun v => c * F v) = c * avg β K F := by
  simp only [avg,directions,testMass,tested,mul_assoc,tsum_mul_left]
  rw [←mul_div_assoc,mul_sum]
  simp only [mul_add]

theorem avg_sub (β : ℝ) (K : Kernel) (F H : Site → ℝ)
    (hF : ∀ e, Summable (tested K F e)) (hH : ∀ e, Summable (tested K H e)) :
    avg β K (fun v => F v - H v) = avg β K F - avg β K H := by
  have he (e : Site) : testMass K (fun v => F v-H v) e =
      testMass K F e - testMass K H e := by
    unfold testMass
    rw [← (hF e).tsum_sub (hH e)]
    simp only [tested,sub_mul]
  simp only [avg,directions,he]
  rw [←sub_div,←sum_sub_distrib]
  exact congrArg (· / (8*chi β^2)) (sum_congr rfl fun _ _ => by ring)

theorem avg_tail (hβ : 0 ≤ β) (hs : Summable (G β)) (hL : 0 < L)
    (hn : ∀ a x b y, 0 ≤ K a x b y)
    (hu : ∀ a x b y, K a x b y ≤ majorant (G β) a x b y) :
    0 ≤ avg β K (singular β) - L * avg β K (clip β L) ∧
    avg β K (singular β) - L * avg β K (clip β L) ≤
      unrestrictedEndpoint β (singularPower β) / L ^ ((3:ℝ)/4) := by
  let F := singular β
  let H := fun v => L * clip β L v
  let P := fun v => (L ^ ((3:ℝ)/4))⁻¹ * singularPower β v
  have hF := tested_summable hn hu (majorant_bounded (G_nonneg hβ) hs (singular_bound hβ hs))
  have hH : ∀ e, Summable (tested K H e) := by
    apply tested_summable hn hu
    apply majorant_bounded (C := L) (G_nonneg hβ) hs
    intro v
    unfold H
    rw [abs_mul,abs_of_pos hL]
    exact mul_le_of_le_one_right hL.le (clip_bound hβ hs hL v)
  have hP : ∀ e, Summable (tested (majorant (G β)) P e) := by
    apply majorant_bounded (C := (L ^ ((3:ℝ)/4))⁻¹ * chi β ^ ((7:ℝ)/4)) (G_nonneg hβ) hs
    intro v
    unfold P
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (L ^ ((3:ℝ)/4))⁻¹)]
    exact mul_le_mul_of_nonneg_left (singularPower_bound hβ hs v) (by positivity)
  have ht (v) : 0 ≤ F v-H v ∧ F v-H v ≤ P v := by
    unfold P
    rw [←div_eq_inv_mul]
    exact singular_tail hβ hs hL v
  have h1 (e) : 0 ≤ testMass K (fun v => F v-H v) e :=
    tsum_nonneg fun _ => mul_nonneg (ht _).1 (hn _ _ _ _)
  have h2 (e) : testMass K (fun v => F v-H v) e ≤ testMass (majorant (G β)) P e := by
    have hsum : Summable (tested K (fun v => F v-H v) e) := by
      exact ((hF e).sub (hH e)).congr fun _ => (sub_mul _ _ _).symm
    exact hsum.tsum_le_tsum (fun _ => mul_le_mul (ht _).2 (hu _ _ _ _) (hn _ _ _ _)
      ((ht _).1.trans (ht _).2)) (hP e)
  rw [←avg_scale,← avg_sub β K F H hF hH]
  have h3 : 0 ≤ directions (testMass K (fun v => F v-H v)) :=
    sum_nonneg fun _ _ => add_nonneg (h1 _) (h1 _)
  refine ⟨div_nonneg h3 (endpoint_den_pos hβ hs).le,?_⟩
  refine (div_le_div_of_nonneg_right (directions_mono h2) (endpoint_den_pos hβ hs).le).trans_eq ?_
  change avg β (majorant (G β)) P = _
  unfold P
  rw [avg_scale,←div_eq_inv_mul]
  rfl

theorem singular_gap (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hL : 0 < L)
    (he : |conditionedEndpoint β (clip β L) - unrestrictedEndpoint β (clip β L)| ≤ η) :
    |conditionedEndpoint β (singular β) - unrestrictedEndpoint β (singular β)| ≤
      L * η + 3 * (powerBudget I)^2 / L^((3:ℝ)/4) / q β := by
  have hq := q_pos hβ hs
  let H := 3 * (powerBudget I)^2 / L^((3:ℝ)/4)
  have hu : unrestrictedEndpoint β (singularPower β) / L^((3:ℝ)/4) ≤ H :=
    div_le_div_of_nonneg_right (singular_power_avg hβ hs hir) (by positivity)
  have h1 := avg_tail hβ hs hL (J_nonneg hβ) (J_majorant hβ le_rfl)
  have h2 := avg_tail hβ hs hL (majorant_nonneg (G_nonneg hβ)) (fun _ _ _ _ => le_rfl)
  have h3 : 0 ≤ conditionedEndpoint β (singular β) - L * conditionedEndpoint β (clip β L) ∧
      conditionedEndpoint β (singular β) - L * conditionedEndpoint β (clip β L) ≤ H / q β := by
    rw [conditionedEndpoint,conditionedEndpoint,←mul_div_assoc,←sub_div]
    exact ⟨div_nonneg h1.1 hq.le,div_le_div_of_nonneg_right (h1.2.trans hu) hq.le⟩
  have h4 : H ≤ H / q β := (le_div_iff₀ hq).mpr
    (mul_le_of_le_one_right ((h2.1.trans h2.2).trans hu) (q_le_one hβ hs))
  have h5 : 0 ≤ unrestrictedEndpoint β (singular β) - L * unrestrictedEndpoint β (clip β L) ∧
      unrestrictedEndpoint β (singular β) - L * unrestrictedEndpoint β (clip β L) ≤ H / q β :=
    ⟨h2.1,(h2.2.trans hu).trans h4⟩
  have hr := mul_le_mul_of_nonneg_left (abs_le.mp he).2 hL.le
  have hl := mul_le_mul_of_nonneg_left (abs_le.mp he).1 hL.le
  change _ ≤ L * η + H / q β
  exact abs_le.mpr ⟨by linarith only [h3.1,h5.2,hl],by linarith only [h3.2,h5.1,hr]⟩

def bubbleSlope (β : ℝ) := 2 * conditionedEndpoint β (singular β)
def productSlope (β : ℝ) := 2 * unrestrictedEndpoint β (singular β)

theorem bubble_log_derivative (hβ : 0 < β) (hs : Summable (G β)) :
    chi β * (deriv infiniteBubble β / deriv chi β) = bubbleSlope β := by
  obtain ⟨γ,hbg,hg⟩ := exists_larger_summable hβ.le hs
  rw [infiniteBubble_log_response hβ hbg hg,bubbleSlope,conditionedEndpoint,conditionedEndpoint]
  change 2 * chi β * (avg β (J β) (G β) / q β) =
    2 * (avg β (J β) (fun v => chi β * G β v) / q β)
  rw [avg_scale]
  ring

theorem B_hasDerivAt {t : ℝ} (ht : 0 < t) (hc : t < betaC) :
    HasDerivAt B (-speed t * bubbleSlope (betaC-t)) t := by
  have hb := sub_pos.mpr hc
  have hs := summable_of_lt_betaC hb.le (sub_lt_self _ ht)
  obtain ⟨γ,hbg,hg⟩ := exists_larger_summable hb.le hs
  have hq := q_pos hb.le hs
  have hd := (infiniteBubble_hasDerivAt hb hbg hg).comp t ((hasDerivAt_id' t).const_sub betaC)
  apply hd.congr_deriv
  rw [speed,bubbleSlope,conditionedEndpoint]
  change _ = _ * (2 * (avg _ _ (fun v => chi (betaC-t) * G (betaC-t) v) / _))
  rw [avg_scale]
  change _ = _ * (2 * (chi (betaC-t) * endpointAvg (betaC-t) (G (betaC-t)) / _))
  field_simp
  ring

def ceiling (t : ℝ) := (T t) ^ ((5:ℝ)/3)

/-- The signed comparison used in the bubble argument. The exponent
23/12 is weaker than 2 · 99/100 from the two cuts. -/
def BubbleClip (E : ℝ) : Prop :=
  ∀ᶠ t in 𝓝[>] 0, |conditionedEndpoint (betaC-t) (clip (betaC-t) (ceiling t)) -
    unrestrictedEndpoint (betaC-t) (clip (betaC-t) (ceiling t))| ≤
      E * T t ^ (-(23:ℝ)/12)

theorem clip_rate_bound {t E H U : ℝ} (ht : 0 < T t) (hH : 0 ≤ H) (hq : 0 < q β)
    (hu : 1 ≤ U * T t * q β) :
    ceiling t * (E * T t ^ (-(23:ℝ)/12)) + H / (ceiling t)^((3:ℝ)/4) / q β ≤
      (E + H*U) * T t ^ (-((1:ℝ)/4)) := by
  calc
    _ ≤ ceiling t * (E * T t ^ (-(23:ℝ)/12)) + H / (ceiling t)^((3:ℝ)/4) * (U*T t) := by
      rw [div_eq_mul_inv _ (q β)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((inv_le_iff_one_le_mul₀ hq).mpr hu) (by unfold ceiling; positivity))
    _ = _ := by
      rw [ceiling,mul_left_comm (T t ^ ((5:ℝ)/3)),←Real.rpow_add ht,
        show (5:ℝ)/3 + -(23:ℝ)/12 = -(1/4) by norm_num,
        ←Real.rpow_mul ht.le,show (5:ℝ)/3 * (3/4) = 1/4 + 1 by norm_num,
        Real.rpow_add ht,Real.rpow_one,Real.rpow_neg ht.le]
      have hp := Real.rpow_pos_of_pos ht ((1:ℝ)/4)
      field_simp
      ring

theorem slope_error (hir : InfraredMajorant betaC I) {E : ℝ} (he : 0 ≤ E)
    (hclip : BubbleClip E) :
    Rate (fun t => bubbleSlope (betaC-t) - productSlope (betaC-t)) 0 (1/4) := by
  let U := 48 * bubbleBudget I
  let H := 3 * (powerBudget I)^2
  have hh : 0 ≤ H := by positivity
  have hi := coarse_budget hir
  have hu : 0 ≤ U := by positivity
  refine ⟨2 * (E + H * U), by positivity,?_⟩
  filter_upwards [hclip,eventual_logSize_lower ordered_nonempty,coarse_upper hir] with t h ht hb
  obtain ⟨ht,hc,hT,_⟩ := ht
  have hβ := sub_pos.mpr hc
  have hs := summable_of_lt_betaC hβ.le (sub_lt_self _ ht)
  have hq := q_pos hβ.le hs
  have hq' : 1 ≤ U * T t * q (betaC-t) := by
    unfold U
    linarith only [hb.2.2,mul_le_mul_of_nonneg_right hb.2.1 hq.le]
  have hT0 := zero_lt_one.trans_le hT
  have hL : 0 < ceiling t := Real.rpow_pos_of_pos hT0 _
  have hm := singular_gap hβ.le hs (hir.lower hβ.le (sub_le_self _ ht.le)) hL h
  rw [sub_zero,bubbleSlope,productSlope,←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (hm.trans (clip_rate_bound hT0 hh hq hq')) (by norm_num)

end
end IsingLattice.Spectral
