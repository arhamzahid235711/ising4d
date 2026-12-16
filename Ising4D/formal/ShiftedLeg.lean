import Ising4D.formal.ShiftedPole

/-!
# Comparing a displaced leg with a sum of two spin functions

The denominator G(x) is absorbed by the lower bound at the original
pole. When one subsequent correlation is too small, the same argument
retains its small factor and leaves a sum of inverse-square kernels.
-/

namespace IsingLattice.Charges.Shifted

noncomputable section

open Real Narrow PalmEstimate Thermal Thermal.Physical
open scoped Classical

variable {t s β η : ℝ} {a x : Site}

theorem kernel_pos (z : Site) : 0 < kernel z := by
  unfold kernel
  positivity

theorem kernel_le {z : Site} (h : G β z * (1+(maxRadius z:ℝ))^2 ≤ η) :
    G β z ≤ η * kernel z := by
  rw [kernel,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact h

theorem basic_nonneg (hβ : 0 ≤ β) (a x v : Site) : 0 ≤ basic β a x v :=
  add_nonneg (G_nonneg hβ _) (G_nonneg hβ _)

theorem Scale.multiplier (h : Scale t s) : 8*T t^8*irCost ≤ T t^10 := by
  have hx := (le_self_pow₀ h.largeIR (by decide : 2 ≠ 0))
  have h₁ : 8*irCost ≤ T t^2 := by
    linarith only [h.cost,hx,le_self_pow₀ h.time.one (by decide : 2 ≠ 0)]
  calc
    _ = 8*irCost*T t^8 := by ring
    _ ≤ T t^2*T t^8 := mul_le_mul_of_nonneg_right h₁ (pow_nonneg h.pos.le _)
    _ = _ := by ring

theorem triangle (ha : l1 a ≤ 1) (x v : Site) :
    (1+(maxRadius x:ℝ))^2 ≤ 8*((1+(maxRadius (v-a):ℝ))^2+(1+(maxRadius (v-x):ℝ))^2) := by
  have h₁ := maxRadius_triangle 0 v x
  have h₂ := maxRadius_triangle 0 a v
  rw [sub_zero,sub_zero,maxRadius_symm x v] at h₁
  rw [sub_zero,sub_zero] at h₂
  have h₃ : 1+(maxRadius x:ℝ) ≤ 1+maxRadius (v-a)+(1+maxRadius (v-x)) := by
    exact_mod_cast (show 1+maxRadius x ≤ 1+maxRadius (v-a)+(1+maxRadius (v-x)) by
      have := (maxRadius_le_l1 _).trans ha
      omega)
  have h₄ := pow_le_pow_left₀ (by positivity) h₃ 2
  linarith only [h₄,sq_nonneg ((1+(maxRadius (v-a):ℝ))-(1+(maxRadius (v-x):ℝ))),
    sq_nonneg (1+(maxRadius (v-a):ℝ)),sq_nonneg (1+(maxRadius (v-x):ℝ))]

theorem weighted_bound (h : Scale t s) (ha : l1 a ≤ 1)
    (hx : adequate (betaC-s) (threshold s) x) (v : Site) :
    weighted (betaC-s) a x v ≤ 8*T t^8 *
      (G (betaC-s) (v-a) * (1+(maxRadius (v-a):ℝ))^2 * G (betaC-s) (v-x) +
       G (betaC-s) (v-x) * (1+(maxRadius (v-x):ℝ))^2 * G (betaC-s) (v-a)) := by
  have hβ := h.cut.subcritical.1
  have hu := h.adequacy.trans hx
  have hp := h.pos
  have hg : 0 < G (betaC-s) x := by
    have he := lt_of_lt_of_le (by positivity) hu
    exact pos_of_mul_pos_left he (sq_nonneg _)
  have hd : 1/G (betaC-s) x ≤ T t^8*(1+(maxRadius x:ℝ))^2 := by
    rw [div_le_iff₀ hg]
    rw [div_le_iff₀ (by positivity)] at hu
    exact hu.trans_eq (by ring)
  have hd' := hd.trans (mul_le_mul_of_nonneg_left (triangle ha x v) (pow_nonneg hp.le _))
  have he := mul_le_mul_of_nonneg_left hd'
    (mul_nonneg (G_nonneg hβ (v-a)) (G_nonneg hβ (v-x)))
  apply le_trans (b := G (betaC-s) (v-a) * G (betaC-s) (v-x) * (1/G (betaC-s) x))
  · rw [weighted,← mul_div_assoc,mul_one_div]
  exact he.trans_eq (by ring)

theorem low_spin (h : Scale t s) (z w : Site)
    (hz : ¬ adequate (betaC-s) (1/T t^80) z) :
    G (betaC-s) z * (1+(maxRadius z:ℝ))^2 * G (betaC-s) w +
    G (betaC-s) w * (1+(maxRadius w:ℝ))^2 * G (betaC-s) z ≤
      irCost*(1/T t^80)*(kernel z+kernel w) := by
  have hp := h.pos
  have hi := irCost_pos
  have hz' := (lt_of_not_ge hz).le
  have hw := h.ir w
  have hβ := h.cut.subcritical.1
  have hk := kernel_pos z
  have hl := kernel_pos w
  exact (add_le_add
    (mul_le_mul hz' (kernel_le hw) (G_nonneg hβ w) (by positivity))
    (mul_le_mul hw (kernel_le hz') (G_nonneg hβ z) hi.le)).trans_eq (by ring)

theorem displaced (h : Scale t s) (ha : l1 a ≤ 1)
    (hx : eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) x) :
    Leg t s a x (weighted (betaC-s) a x) := by
  have hp := h.pos
  have hβ := h.cut.subcritical.1
  refine ⟨ha,maxRadius_le.mpr (Finset.mem_sdiff.mp hx.1).1,fun v =>
    mul_nonneg (G_nonneg hβ _) (div_nonneg (G_nonneg hβ _) (G_nonneg hβ _)),?_,?_⟩
  · intro v
    refine (weighted_bound h ha hx.2 v).trans ?_
    have h₁ := mul_le_mul_of_nonneg_right (h.ir (v-a)) (G_nonneg hβ (v-x))
    have h₂ := mul_le_mul_of_nonneg_right (h.ir (v-x)) (G_nonneg hβ (v-a))
    have hb := mul_le_mul_of_nonneg_right h.multiplier (basic_nonneg hβ a x v)
    apply le_trans _ hb
    exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity : 0 ≤ 8*T t^8)).trans_eq
      (by unfold basic; ring)
  intro v h₁ h₂ he
  refine (weighted_bound h ha hx.2 v).trans ?_
  simp only [weak,smallLeg,if_pos h₁,if_pos h₂]
  have hk := kernel_pos (v-a)
  have hl := kernel_pos (v-x)
  have hb := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h.multiplier (by positivity : 0 ≤ 1/T t^80))
    (add_nonneg hk.le hl.le)
  apply le_trans _ hb
  rcases not_and_or.mp he with hz|hw
  · exact (mul_le_mul_of_nonneg_left (low_spin h _ _ hz)
      (by positivity : 0 ≤ 8*T t^8)).trans_eq (by ring)
  rw [add_comm (G _ _ * _ * _) (G _ _ * _ * _)]
  exact (mul_le_mul_of_nonneg_left (low_spin h _ _ hw)
    (by positivity : 0 ≤ 8*T t^8)).trans_eq (by ring)

theorem ordinary (h : Scale t s) (ha : l1 a ≤ 1) :
    Leg t s a a (fun v => G (betaC-s) (v-a)) := by
  have hp := h.pos
  have hβ := h.cut.subcritical.1
  have hu := one_le_pow₀ h.time.one (n:=10)
  refine ⟨ha,((maxRadius_le_l1 _).trans ha).trans ((by decide : 1 ≤ 100).trans h.remote),
    fun _ => G_nonneg hβ _,?_,?_⟩
  · intro v
    exact (le_add_of_nonneg_right (G_nonneg hβ _)).trans
      (le_mul_of_one_le_left (basic_nonneg hβ a a v) hu)
  intro v hv _ he
  simp only [weak,smallLeg,if_pos hv,mul_assoc]
  have hk := (kernel_pos (v-a)).le
  have he' := kernel_le (lt_of_not_ge (show ¬ adequate (betaC-s) (1/T t^80) (v-a)
    from fun hs => he ⟨hs,hs⟩)).le
  exact (he'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hk)
    (by positivity))).trans (le_mul_of_one_le_left (by positivity) hu)

end
end IsingLattice.Charges.Shifted
