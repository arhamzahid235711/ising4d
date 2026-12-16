import Ising4D.formal.PinThree
import Ising4D.formal.ShiftedSum

/-!
# Removing the pinned denominator from a chain of three spins

One of the three displacements must pay for the distance from
the pin to the origin. The infrared bound absorbs that pair of
powers. All other factors remain ordinary spin functions, including
the links between visits. This keeps the estimate summable.
-/

namespace IsingLattice.Charges.Shifted

noncomputable section

open Narrow PalmEstimate Thermal Thermal.Physical

variable {t s : ℝ} {x : Site}

theorem triangle_three (x v w : Site) :
    (1+(maxRadius x:ℝ))^2 ≤ 8 * ((1+(maxRadius (v-x):ℝ))^2 +
      (1+(maxRadius (w-v):ℝ))^2 + (1+(maxRadius w:ℝ))^2) := by
  have h₁ := maxRadius_triangle 0 w x
  have h₂ := maxRadius_triangle w v x
  rw [sub_zero,sub_zero] at h₁
  rw [maxRadius_symm v w,maxRadius_symm x v] at h₂
  let a := 1+(maxRadius (v-x):ℝ)
  let b := 1+(maxRadius (w-v):ℝ)
  let c := 1+(maxRadius w:ℝ)
  have h₃ : 1+(maxRadius x:ℝ) ≤ a+b+c := by
    unfold a b c
    exact_mod_cast (show 1+maxRadius x ≤ 1+maxRadius (v-x)+(1+maxRadius (w-v))+
      (1+maxRadius w) by omega)
  have h₄ := pow_le_pow_left₀ (by positivity) h₃ 2
  change _ ≤ 8*(a^2+b^2+c^2)
  linarith only [h₄,sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a),
    sq_nonneg a,sq_nonneg b,sq_nonneg c]

theorem pin_positive (h : Scale t s) (hx : adequate (betaC-s) (threshold s) x) :
    0 < G (betaC-s) x := by
  have hp := h.pos
  exact pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) (h.adequacy.trans hx)) (sq_nonneg _)

theorem three_link (h : Scale t s) (hx : adequate (betaC-s) (threshold s) x) (v w : Site) :
    G (betaC-s) (v-x) * G (betaC-s) (w-v) * G (betaC-s) w / G (betaC-s) x ≤
      T t^10 * (G (betaC-s) (w-v) * G (betaC-s) w +
        G (betaC-s) (v-x) * G (betaC-s) w + G (betaC-s) (v-x) * G (betaC-s) (w-v)) := by
  have hp := h.pos
  have hβ := h.cut.subcritical.1
  have hu := h.adequacy.trans hx
  have hd : 1/G (betaC-s) x ≤ T t^8*(1+(maxRadius x:ℝ))^2 := by
    rw [div_le_iff₀ (pin_positive h hx)]
    rw [div_le_iff₀ (by positivity)] at hu
    exact hu.trans_eq (by ring)
  have hd' := hd.trans (mul_le_mul_of_nonneg_left (triangle_three x v w) (pow_nonneg hp.le _))
  have ga := G_nonneg hβ (v-x)
  have gb := G_nonneg hβ (w-v)
  have gc := G_nonneg hβ w
  have he := mul_le_mul_of_nonneg_left hd' (mul_nonneg (mul_nonneg ga gb) gc)
  rw [mul_one_div] at he
  refine he.trans ?_
  have h₁ := mul_le_mul_of_nonneg_right (h.ir (v-x)) (mul_nonneg gb gc)
  have h₂ := mul_le_mul_of_nonneg_right (h.ir (w-v)) (mul_nonneg ga gc)
  have h₃ := mul_le_mul_of_nonneg_right (h.ir w) (mul_nonneg ga gb)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h.multiplier
    (add_nonneg (add_nonneg (mul_nonneg gb gc) (mul_nonneg ga gc)) (mul_nonneg ga gb)))
  have h₄ := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃)
    (by positivity : 0 ≤ 8*T t^8)
  convert h₄ using 1 <;> ring

def trio (β : ℝ) (x v w : Site) :=
  basic β 0 x v * basic β 0 x w +
  basic β 0 x v * G β (w-v) + basic β 0 x w * G β (v-w)

theorem trio_swap (β : ℝ) (x v w : Site) : trio β x w v = trio β x v w := by
  unfold trio
  ring

theorem trio_price (h : Scale t s)
    (hx : eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) x) (v w : Site) :
    pinChain (betaC-s) x 0 v w + pinChain (betaC-s) x v 0 w + pinChain (betaC-s) x v w 0 ≤
      3 * G (betaC-s) x * T t^10 * trio (betaC-s) x v w := by
  have hβ := h.cut.subcritical.1
  have hc := pin_positive h hx.2
  have hv := G_nonneg hβ v
  have hw := G_nonneg hβ w
  have hav := G_nonneg hβ (v-x)
  have haw := G_nonneg hβ (w-x)
  have hvw := G_nonneg hβ (w-v)
  let g := G (betaC-s)
  have hb : g v * g (w-v) ≤ trio (betaC-s) x v w := by
    simp only [trio,basic,sub_zero,g]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hav) hvw).trans
      ((le_add_of_nonneg_left (mul_nonneg (add_nonneg hv hav) (add_nonneg hw haw))).trans
        (le_add_of_nonneg_right (mul_nonneg (add_nonneg hw haw) (G_nonneg hβ (v-w)))))
  have h₁ : pinChain (betaC-s) x 0 v w ≤ g x * T t^10 * trio (betaC-s) x v w := by
    simp only [pinChain,zero_sub,G_neg hβ,sub_zero,g]
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb.trans (le_mul_of_one_le_left
      ((mul_nonneg hv hvw).trans hb) (one_le_pow₀ h.time.one))) hc.le
  have h₂ : pinChain (betaC-s) x v 0 w ≤ g x * T t^10 * trio (betaC-s) x v w := by
    have hy := (displaced h (by simp [l1] : l1 0 ≤ 1) hx).major v
    simp only [weighted,sub_zero] at hy
    have he := mul_le_mul_of_nonneg_right hy hw
    have h' : basic (betaC-s) 0 x v * g w ≤ trio (betaC-s) x v w := by
      simp only [trio,basic,sub_zero,g]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right haw) (add_nonneg hv hav)).trans
        ((le_add_of_nonneg_right (mul_nonneg (add_nonneg hv hav) hvw)).trans
          (le_add_of_nonneg_right (mul_nonneg (add_nonneg hw haw) (G_nonneg hβ (v-w)))))
    simp only [pinChain,zero_sub,G_neg hβ,sub_zero,g]
    rw [mul_assoc (G _ x),← div_le_iff₀' hc]
    refine le_trans ?_ ((he.trans_eq (mul_assoc _ _ _)).trans
      (mul_le_mul_of_nonneg_left h' (pow_nonneg h.pos.le _)))
    exact le_of_eq (by ring)
  have h₃ : pinChain (betaC-s) x v w 0 ≤ g x * T t^10 * trio (betaC-s) x v w := by
    simp only [pinChain,zero_sub,G_neg hβ,g]
    rw [mul_assoc (G _ x),← div_le_iff₀' hc]
    apply (three_link h hx.2 v w).trans
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg h.pos.le _)
    simp only [trio,basic,sub_zero]
    rw [← neg_sub w v,G_neg hβ]
    linarith only [mul_nonneg hv hw,mul_nonneg hv haw,mul_nonneg hav haw,
      mul_nonneg hv hvw,mul_nonneg haw hvw]
  unfold g at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃]

theorem pinBoth_price {S : Finset Site} {a z : S} (h : Scale t s) (hz : z.val = 0)
    (ha : eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) a.val) (v w : S) :
    pinBoth (betaC-s) z a v w ≤ 6 * T t^10 * trio (betaC-s) a.val v.val w.val := by
  have hp := pin_positive h ha.2
  have he := pinBoth_six (a:=a) (z:=z) h.cut.subcritical.1 h.cut.subcritical.2.2
    (by simpa [hz] using hp.ne') v w
  rw [hz,sub_zero] at he
  have ht := trio_price h ha w.val v.val
  rw [trio_swap] at ht
  apply le_of_mul_le_mul_left _ hp
  exact (he.trans (add_le_add (trio_price h ha v.val w.val) ht)).trans_eq (by ring)

end
end IsingLattice.Charges.Shifted
