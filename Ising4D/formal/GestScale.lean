import Ising4D.formal.GestCut
import Ising4D.formal.TemperatureScale

/-!
# One physical detector and its two price errors

All radii are fixed at t. They are not recomputed at the smaller
deficit s. The outer removal radius has a one-edge margin because
a hole deletes every incident bond.
-/

namespace IsingLattice.Gest
noncomputable section
open IsingCurrent Detector FreeEndpoint Real Filter Thermal Narrow
open scoped Classical Topology

/-- The default wall is used only where the integer scales have not
separated. Every application uses the eventual wall_eq. -/
def wall (t : ℝ) : Cut :=
  if h : radius 320 t < radius 315 t ∧ 4*radius 315 t ≤ radius 310 t ∧
      radius 310 t ≤ radius 305 t then
    ⟨radius 320 t,radius 315 t,2*radius 315 t,radius 310 t/2,radius 310 t,
      radius 305 t,h.1,by omega,by omega,by omega,h.2.2⟩
  else ⟨0,1,1,1,1,1,by decide,le_rfl,le_rfl,le_rfl,le_rfl⟩

theorem wall_eq :
    ∀ᶠ t in 𝓝[>] 0, (wall t).m = radius 320 t ∧ (wall t).l = radius 315 t ∧
      (wall t).M = radius 310 t ∧ (wall t).R = radius 305 t ∧
      (wall t).u = 2*(wall t).l ∧ (wall t).v = (wall t).M/2 := by
  filter_upwards [Temperature.radius_lt (a := 315) (b := 320) (by norm_num) (by norm_num),
    radius_order (a := 310) (b := 315) (by norm_num) (by norm_num) 4,
    Temperature.radius_lt (a := 305) (b := 310) (by norm_num) (by norm_num)]
    with t h₁ h₂ h₃
  rw [wall,dif_pos ⟨h₁,h₂,h₃.le⟩]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def Physical (K t : ℝ) : Prop :=
  Scales betaC 2 Grid.criticalIR K (wall t) (radius 405 t) (radius 400 t)
    (radius 395 t) (radius 300 t) (radius 385 t) (radius 330 t)

theorem physical :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝[>] 0, Physical K t := by
  obtain ⟨_,hA⟩ := dp_lattice.envelope_of_ir dpStart_pos dpConstant_pos Sliding.infrared
  obtain ⟨K,hK,hP⟩ := uniform_pathScales hA Grid.criticalIR_pos.le Sliding.infrared
  obtain ⟨n₀,hN⟩ := ready_eventually hA
  obtain ⟨_,m₀,hg⟩ := Grid.lattice_ceiling
  refine ⟨K,hK,?_⟩
  filter_upwards [wall_eq,
    (radius_top (a := 320) (by norm_num)).eventually_ge_atTop n₀,
    (radius_top (a := 395) (by norm_num)).eventually_ge_atTop m₀,
    (radius_top (a := 330) (by norm_num)).eventually_ge_atTop m₀,
    (radius_top (a := 405) (by norm_num)).eventually_ge_atTop 1,
    radius_order (a := 315) (b := 320) (by norm_num) (by norm_num) 32,
    radius_order (a := 310) (b := 315) (by norm_num) (by norm_num) 32,
    radius_order (a := 385) (b := 395) (by norm_num) (by norm_num) 32,
    radius_order (a := 320) (b := 330) (by norm_num) (by norm_num) 64,
    Temperature.radius_lt (a := 400) (b := 405) (by norm_num) (by norm_num),
    Temperature.radius_lt (a := 395) (b := 400) (by norm_num) (by norm_num),
    Temperature.radius_lt (a := 320) (b := 395) (by norm_num) (by norm_num),
    Temperature.radius_lt (a := 300) (b := 305) (by norm_num) (by norm_num)]
    with t hw h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂
  obtain ⟨hm,hl,hM,hR,hu,hv⟩ := hw
  have h₀ := hg.start
  have hd := hN (wall t) (by omega) (by omega) (by omega) hu hv
  exact ⟨hd,hg.ready _ _ h₂ h₇,hg.ready _ _ (by omega) (by omega),
    hP _ _ h₄ h₉.le,hP _ _ (by omega) h₁₀.le,
    hP _ _ hd.outer.pos (wall t).MR,h₉.le,h₁₀.le,by omega,by omega⟩

variable {m n M : ℕ} {a b B I K : ℝ}

theorem gap_profile (hB : 0 ≤ B) (hI : 0 ≤ I) (hm : m ≤ n) (hn : n ≤ M) (hM : 0 < M) :
    gapError B I m M ≤ neutralFactor B I * pathProfile n M := by
  have hx : (0:ℝ) < M := by exact_mod_cast hM
  have hv := crossingLog_pos M
  have hk : 0 ≤ (n:ℝ)/M := by positivity
  have hy : (n:ℝ)/M ≤ 1 := (div_le_one hx).mpr (Nat.cast_le.mpr hn)
  have ht : ((m:ℝ)/M)^2 ≤ √((n:ℝ)/M) := by
    have hw := Real.sq_sqrt hk
    have hs : (n:ℝ)/M ≤ √((n:ℝ)/M) := by
      rw [← hw] at hy
      have hp := sqrt_nonneg ((n:ℝ)/M)
      nlinarith only [hw,hy,hp]
    exact (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr hm) hx.le) 2).trans ((sq_le hk hy).trans hs)
  apply mul_le_mul_of_nonneg_left _ (neutralFactor_nonneg hB hI)
  rw [pathProfile]
  have hi := mul_le_mul_of_nonneg_right (crossingLog_mono (hm.trans hn)) hv.le
  refine le_trans ?_ (mul_le_mul (hi.trans_eq (sq _).symm) ht (sq_nonneg _) (sq_nonneg _))
  rw [div_pow]
  exact le_of_eq (by ring)

theorem gap_price (ha : 0 < a) (hab : a < b) (P : ℝ) :
    ∀ᶠ t in 𝓝[>] 0, ∀ m : ℕ, m ≤ radius b t →
      gapError 2 Grid.criticalIR m (radius a t) ≤ 1/(T t)^P := by
  have hI := Grid.criticalIR_pos.le
  have hB : (0:ℝ) ≤ 2 := by norm_num
  filter_upwards [Temperature.path_rate ha hab (neutralFactor_nonneg hB hI) P,
    Temperature.radius_lt ha hab] with t ht ho m hm
  exact (gap_profile hB hI hm ho.le (by omega)).trans ht

theorem physical_upper (P : ℝ) :
    ∀ᶠ t in 𝓝[>] 0, upperError 2 Grid.criticalIR (wall t)
      (radius 395 t) (radius 385 t) (radius 330 t) ≤ 1/(T t)^P := by
  filter_upwards [wall_eq,
    gap_price (a := 315) (b := 320) (by norm_num) (by norm_num) (P+1),
    gap_price (a := 385) (b := 395) (by norm_num) (by norm_num) (P+1),
    gap_price (a := 320) (b := 329) (by norm_num) (by norm_num) (P+1),
    Temperature.radius_lt (a := 329) (b := 330) (by norm_num) (by norm_num),
    Temperature.absorb 6 P] with t hw h₁ h₂ h₃ h₄ he
  rw [upperError,hw.1,hw.2.1]
  unfold crossRate
  change 2 * gapError _ _ _ _ + _ ≤ _
  linarith only [h₁ _ le_rfl,h₂ _ le_rfl,h₃ _ h₄,he]

theorem physical_lower (hK : 0 ≤ K) (P : ℝ) :
    ∀ᶠ t in 𝓝[>] 0, lowerError 2 Grid.criticalIR K (wall t)
      (radius 405 t) (radius 400 t) (radius 395 t) ≤ 1/(T t)^P := by
  filter_upwards [wall_eq,
    gap_price (a := 310) (b := 315) (by norm_num) (by norm_num) (P+1),
    Temperature.path_rate (a := 400) (b := 405) (by norm_num) (by norm_num) hK (P+1),
    Temperature.path_rate (a := 395) (b := 400) (by norm_num) (by norm_num) hK (P+1),
    Temperature.path_rate (a := 305) (b := 310) (by norm_num) (by norm_num) hK (P+1),
    Temperature.absorb 5 P] with t hw h₁ h₂ h₃ h₄ he
  rw [lowerError,routeError,mul_add,hw.2.1,hw.2.2.1,hw.2.2.2.1]
  unfold crossRate
  change _ + gapError _ _ _ _ + _ ≤ _
  linarith only [h₁ _ le_rfl,h₂,h₃,h₄,he]

end
end IsingLattice.Gest
