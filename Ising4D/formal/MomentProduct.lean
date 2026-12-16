import Ising4D.formal.MomentBootstrap

/-!
# A high-moment upper comparison for the product law

The high-moment comparison is one-sided. Its additive error may be any
fixed multiple of h⁸. A deterministic split below bounds the independent
endpoint sixteenth moment by 2.7 m₁₆ plus a fixed multiple of h⁸, without
assuming comparable scales for any other high moments.
-/

namespace IsingLattice.Endpoint
noncomputable section
open Filter Finset Thermal
open scoped Topology

variable {β K : ℝ}

def productConst : ℝ := (8 * (10^8)^2 + 8)^8

theorem productConst_nonneg : 0 ≤ productConst := by unfold productConst; positivity

theorem ordered_power16 {a b h : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (hh : 1/4 ≤ h) :
    (a+b+1)^16 ≤ (5/4) * a^16 + (1/(10*h)) * (a^16 * b^2) + productConst * h^8 := by
  have ha := hb.trans hba
  have hp : 0 < h := by linarith only [hh]
  have hp1 : 0 ≤ (5/4) * a^16 := by positivity
  have hp2 : 0 ≤ (1/(10*h)) * (a^16 * b^2) := by positivity
  have hp3 : 0 ≤ productConst * h^8 := mul_nonneg productConst_nonneg (by positivity)
  by_cases hs : a^2 ≤ (10^8)^2 * h
  · refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg hp1 hp2))
    have h1 : (a+b+1)^2 ≤ (8 * (10^8)^2+8) * h := by
      apply (pow_le_pow_left₀ (by positivity) (show a+b+1 ≤ 2*a+1 by linarith) 2).trans
      nlinarith only [hs,hh,sq_nonneg (2*a-1)]
    have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 8
    rw [←pow_mul, mul_pow] at h2
    exact h2
  have ha' : 256 ≤ a := by
    by_contra! hk
    have hk' := pow_le_pow_left₀ ha hk.le 2
    linarith only [hk',hh,hs]
  refine le_trans ?_ (le_add_of_nonneg_right hp3)
  by_cases hsmall : b ≤ a / 256
  · refine le_trans ?_ (le_add_of_nonneg_right hp2)
    have h1 : a+b+1 ≤ 129/128*a := by linarith only [ha',hsmall]
    have h2 := pow_le_pow_left₀ (by positivity) h1 16
    rw [mul_pow] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  · refine le_trans ?_ (le_add_of_nonneg_left hp1)
    have hbig : 3^16 * (10*h) ≤ b^2 := by
      have h1 := pow_le_pow_left₀ (by positivity) (not_le.mp hsmall).le 2
      linarith only [h1,hs,hh]
    have h1 : a+b+1 ≤ 3*a := by linarith only [ha',hba]
    have h2 := pow_le_pow_left₀ (by positivity) h1 16
    rw [mul_pow] at h2
    refine h2.trans ?_
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < 10*h),
      mul_comm ((3:ℝ)^16),mul_assoc]
    exact mul_le_mul_of_nonneg_left hbig (by positivity)

theorem paired_power16 (x y z h : ℝ) (hz : |z| ≤ 1) (hh : 1/4 ≤ h) :
    (x-y-z)^16 ≤ (5/4)*(x^16+y^16) + (1/(10*h))*(x^16*y^2 + x^2*y^16) +
      productConst*h^8 := by
  have hp : 0 < h := by linarith only [hh]
  have h1 : |x-y-z| ≤ |x| + |y| + 1 := by
    linarith only [abs_sub (x-y) z,abs_sub x y,hz]
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 16
  rw [←abs_pow,abs_of_nonneg (show 0 ≤ (x-y-z)^16 by positivity)] at h2
  refine h2.trans ?_
  rcases le_total |x| |y| with he|he
  · rw [add_comm |x|]
    have hu := ordered_power16 (abs_nonneg _) he hh
    rw [←abs_pow,abs_of_nonneg (by positivity : 0 ≤ y^16), sq_abs, mul_comm (y^16)] at hu
    refine hu.trans (add_le_add (add_le_add ?_ ?_) le_rfl)
    all_goals
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact le_add_of_nonneg_left (by positivity)
  · have hu := ordered_power16 (abs_nonneg _) he hh
    rw [←abs_pow,abs_of_nonneg (by positivity : 0 ≤ x^16), sq_abs] at hu
    refine hu.trans (add_le_add (add_le_add ?_ ?_) le_rfl)
    all_goals
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact le_add_of_nonneg_right (by positivity)

theorem prod_mass {F H : Site → ℝ} (hF : Summable F) (hH : Summable H)
    (hnF : ∀ x, 0 ≤ F x) (hnH : ∀ x, 0 ≤ H x) :
    HasSum (fun p : Site × Site => F p.1 * H p.2) ((∑' x, F x) * (∑' y, H y)) := by
  have h := hF.mul_of_nonneg hH hnF hnH
  rw [hF.tsum_mul_tsum hH h]
  exact h.hasSum

theorem shifted_product16 (i : Fin 4) (hβ : 0 < β) (hs : Summable (G β))
    (e : Site) (he : |(e i : ℝ)| ≤ 1) :
    testMass (majorant (G β)) (coordinatePower i 16) e ≤
      (5/4) * (axialMoment i 16 β * chi β + chi β * axialMoment i 16 β) +
      (1 / (10*height i β)) * (axialMoment i 16 β * axialMoment i 2 β +
        axialMoment i 2 β * axialMoment i 16 β) +
      productConst * height i β ^ 8 * (chi β * chi β) := by
  let H := fun x => coordinatePower i 16 x * G β x
  let A := fun x => coordinatePower i 2 x * G β x
  have g := G_nonneg hβ.le
  have hn (x : Site) : 0 ≤ H x := mul_nonneg (by unfold coordinatePower; positivity) (g _)
  have ha (x : Site) : 0 ≤ A x := mul_nonneg (by unfold coordinatePower; positivity) (g _)
  have h16 : Summable H := axialMoment_summable hβ.le hs i 16
  have h2 : Summable A := axialMoment_summable hβ.le hs i 2
  have hmain := ((prod_mass h16 hs hn g).add (prod_mass hs h16 g hn)).mul_left (5/4)
  have hmix := ((prod_mass h16 h2 hn ha).add (prod_mass h2 h16 ha hn)).mul_left (1/(10*height i β))
  have herr := (prod_mass hs hs g g).mul_left (productConst * height i β ^ 8)
  have hh : 1/4 ≤ height i β := le_add_of_nonneg_left (m2_pos hβ hs i).le
  let r := Equiv.prodCongr (Equiv.refl Site) (Equiv.addRight e)
  have hsum := r.summable_iff.mpr
    (endpoint_polynomial_summable hβ.le hs zero_le_one (coordinatePower_bound i 16) e)
  rw [testMass, ← r.tsum_eq]
  refine hasSum_le ?_ hsum.hasSum ((hmain.add hmix).add herr)
  rintro ⟨x,y⟩
  have h := mul_le_mul_of_nonneg_right (paired_power16 (x i) (y i) (e i) (height i β) he hh)
    (mul_nonneg (g x) (g y))
  change coordinatePower i 16 (x-(y+e)) * (G β (x-0) * G β (y+e-e)) ≤
    (5/4) * (H x * G β y + G β x * H y) +
    (1/(10*height i β)) * (H x * A y + A x * H y) +
    productConst * height i β ^ 8 * (G β x * G β y)
  simp only [sub_zero, add_sub_cancel_right, H, A, coordinatePower, Pi.sub_apply, Pi.add_apply,
    Int.cast_sub, Int.cast_add, ← sub_sub]
  exact h.trans_eq (by ring)

theorem product16 (i : Fin 4) (hβ : 0 < β) (hs : Summable (G β)) :
    unrestrictedEndpoint β (coordinatePower i 16) ≤
      (27/10) * m16 i β + productConst * height i β ^ 8 := by
  have hc := chi_pos hβ.le hs
  have hh := height_pos i hβ hs
  have h (j : Fin 4) : |(step j i : ℝ)| ≤ 1 := by unfold step; split <;> simp
  have h' (j : Fin 4) : |((-step j) i : ℝ)| ≤ 1 := by simpa using h j
  let M := (5/4) * (axialMoment i 16 β * chi β + chi β * axialMoment i 16 β) +
    (1 / (10*height i β)) * (axialMoment i 16 β * axialMoment i 2 β +
      axialMoment i 2 β * axialMoment i 16 β) +
    productConst * height i β ^ 8 * (chi β * chi β)
  have hsum : directions (testMass (majorant (G β)) (coordinatePower i 16)) ≤ 8*M := by
    rw [← directions_const]
    exact sum_le_sum fun j _ => add_le_add
      (shifted_product16 i hβ hs _ (h j)) (shifted_product16 i hβ hs _ (h' j))
  have hm : 0 ≤ m16 i β :=
    div_nonneg (tsum_nonneg fun _ => mul_nonneg
      (by unfold coordinatePower; positivity) (G_nonneg hβ.le _)) hc.le
  have hfrac : m2 i β / height i β ≤ 1 :=
    (div_le_one hh).mpr (le_add_of_nonneg_right (by norm_num))
  calc
    _ ≤ (5/2) * m16 i β + (1/5) * m16 i β * (m2 i β / height i β) +
        productConst * height i β ^ 8 := by
      rw [unrestrictedEndpoint,div_le_iff₀ (endpoint_den_pos hβ.le hs)]
      refine hsum.trans_eq ?_
      unfold M m16 m2
      field_simp
      ring
    _ ≤ _ := by
      linarith only [mul_le_of_le_one_right hm hfrac]

/-- An unbounded test of one sign. A fixed additive error is affordable
in units of h⁸ even before one knows that m₁₆ is bounded in those units. -/
def OneSided16 (i : Fin 4) (C : ℝ) : Prop :=
  ∀ᶠ t in 𝓝[>] 0, end16 i (betaC-t) ≤
    (10/9) * unrestrictedEndpoint (betaC-t) (coordinatePower i 16) + C * height i (betaC-t)^8

def trapConstant (C : ℝ) := (10/9) * productConst + C + 1

theorem trapConstant_pos {C : ℝ} (hC : 0 ≤ C) : 0 < trapConstant C := by
  have hp := productConst_nonneg
  unfold trapConstant
  positivity

theorem upper_at_threshold_of_moment (i : Fin 4) {C : ℝ} (hu : OneSided16 i C) :
    UpperAtThreshold i (trapConstant C) := by
  filter_upwards [eventual_logSize_lower ordered_nonempty,hu] with t ht h hlarge
  obtain ⟨ht,hc,_⟩ := ht
  have hb := sub_pos.mpr hc
  have hs := summable_of_lt_betaC hb.le (sub_lt_self _ ht)
  have h0 := pow_nonneg (height_pos i hb hs).le 8
  unfold trapConstant at hlarge
  linarith only [hlarge, h, h0, product16 i hb hs]

/-- A single bounded signed test and one upper comparison for the
sixteenth power suffice along with the bubble upper bound. -/
theorem spatialD_of_moment_tests (i : Fin 4) {A C E : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hB : ∀ᶠ t in 𝓝[>] 0, B t ≤ A * T t)
    (hu : OneSided16 i C) (he : ClippedEstimate i E) :
    ∃ D, 0 < D ∧ Rate (fun t => spatialD i (betaC-t)) D (1/2) :=
  spatialD_of_upper i hA (trapConstant_pos hC) hE hB
    (upper_at_threshold_of_moment i hu) he

end
end IsingLattice.Endpoint
