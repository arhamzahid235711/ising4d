import Ising4D.formal.PinTolerance

/-!
# The two endpoint errors have different orders

Only the averaged loss uses the shifted square sum. The upper error
for each of the two complementary tests uses one shell factor. The
sum of the two tests gains a second shell factor because the same
leading marked price occurs on both sides.
-/

namespace IsingLattice.Narrow
noncomputable section
open Filter Real Thermal PalmEstimate Charges
open scoped Topology

variable {a b W D K : ℝ}

theorem shell_nonneg {β : ℝ} (hβ : 0 ≤ β) (hs : Summable (G β)) (R : ℕ) :
    0 ≤ exteriorSq β R :=
  sub_nonneg.mpr ((G_sq_summable hβ hs).sum_le_tsum (box R) (fun _ _ => sq_nonneg _))

theorem pin_loss (ha : 0 < a) (hab : a < b) :
    ∀ᶠ t in 𝓝[>] 0, markLossCost (betaC-t) irCost (radius a t) (radius b t) ≤
      4 * shellCost b * (shellCost b+1) * (B t)^2 * (relative t)^2 := by
  filter_upwards [CutoffRange.eventually,radius_order ha hab 1,shell_bound (ha.trans hab),
    bubble_atTop.eventually_ge_atTop 1,(Rapid.thin_budget ha hab).relative] with t ht hr hh hB hn
  have h₀ := ht.subcritical
  have hs := shell_nonneg h₀.1 h₀.2.2 (radius b t)
  have he : 0 ≤ relative t := (relative_eq ht.pos).symm ▸ Real.rpow_nonneg ht.pos.le _
  have hm := hn.trans (le_mul_of_one_le_left he hB)
  have hi := irCost_pos
  have hp : 0 ≤ nearBudget irCost (radius b t) (radius a t) := by
    unfold nearBudget
    positivity
  rw [one_mul] at hr
  rw [markLossCost,min_eq_right hr]
  have hx : exteriorSq (betaC-t) (radius b t) ≤ shellCost b * B t * relative t := hh
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 4))
    (add_le_add hx hm) (add_nonneg hs hp)
    (mul_nonneg (by norm_num) (hs.trans hx))).trans_eq (by ring)

/-- A uniform constant for both error orders. -/
def pinConstant (W D a b : ℝ) : ℝ :=
  max 1 (max (4*((W+2)*a+2)) (2*(2*a+1+4*D*b*(b+1))))

theorem pin_scalar {X e U κ A E L H : ℝ}
    (hW : 0 ≤ W) (hD : 0 ≤ D) (hX : 0 < X) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hE : 0 ≤ E) (hs : E ≤ a*X*e)
    (hu : U ≤ W/X) (hk : κ ≤ e/X) (hA : A ≤ e/X)
    (hd : H ≤ e^2) (hl : L ≤ 4*b*(b+1)*X^2*e^2)
    (hK : pinConstant W D a b ≤ K) :
    (U+2*κ)*E+2*H ≤ K*e/4 ∧ (κ+A)*E+H+D/X^2*L ≤ (K*e)^2/2 := by
  obtain ⟨hK₁,hK₂,hK₃⟩ := show 1 ≤ K ∧ 4*((W+2)*a+2) ≤ K ∧
      2*(2*a+1+4*D*b*(b+1)) ≤ K by
    simpa only [pinConstant,max_le_iff] using hK
  have hk' := hk.trans (div_le_div_of_nonneg_right he1 hX.le)
  have hp : (U+2*κ)*E ≤ (W+2)*a*e := by
    refine (mul_le_mul (add_le_add hu (mul_le_mul_of_nonneg_left hk' (by norm_num : (0:ℝ) ≤ 2)))
      hs hE (by positivity)).trans_eq ?_
    field_simp
    ring
  have hm : (κ+A)*E ≤ 2*a*e^2 := by
    refine (mul_le_mul (add_le_add hk hA) hs hE (by positivity)).trans_eq ?_
    field_simp
    ring
  have hn : D/X^2*L ≤ 4*D*b*(b+1)*e^2 := by
    refine (mul_le_mul_of_nonneg_left hl (show 0 ≤ D/X^2 by positivity)).trans_eq ?_
    field_simp
    ring
  constructor
  · have hd' := hd.trans (show e^2 ≤ e by nlinarith only [he,he1])
    linarith only [mul_le_mul_of_nonneg_right hK₂ he,hp,hd']
  · have hK' := hK₃.trans (show K ≤ K^2 by nlinarith only [hK₁])
    linarith only [mul_le_mul_of_nonneg_right hK' (sq_nonneg e),hm,hd,hn]

theorem pin_totals (hW : 0 ≤ W) (hD : 0 ≤ D) :
    ∀ᶠ t in 𝓝[>] 0, ∀ K, pinConstant W D (shellCost 360) (shellCost 400) ≤ K →
    w (betaC-t) (radius 395 t) (radius 385 t) ≤ W/B t →
    MarkCosts (betaC-t) irCost (threshold t) (w (betaC-t) (radius 395 t) (radius 385 t))
      (pinCost (betaC-t) irCost (threshold t) (1/T t^3) (radius 360 t) (farRadius t) (binCount t))
      (2/T t^2) (D/B t^2) (K*relative t/4) ((K*relative t)^2/2)
      (radius 360 t) (radius 351 t) (farRadius t) (binCount t) (radius 400 t) := by
  filter_upwards [CutoffRange.eventually,bubble_atTop.eventually (eventually_gt_atTop 0),
    relative_zero.eventually_le_const zero_lt_one,shell_bound (by norm_num : (0:ℝ)<360),
    pin_tolerance (by norm_num : (0:ℝ)<360),tolerance (show (0:ℝ) ≤ 2 by norm_num),
    pole_omission (by norm_num : (0:ℝ)<351) (by norm_num : (351:ℝ)<360),
    pin_loss (by norm_num : (0:ℝ)<360) (by norm_num : (360:ℝ)<400)]
    with t ht hb he1 hs hk ha hd hl K hK hu
  have he : 0 ≤ relative t := by rw [relative_eq ht.pos]; exact Real.rpow_nonneg ht.pos.le _
  exact pin_scalar hW hD hb he he1 (shell_nonneg ht.subcritical.1 ht.subcritical.2.2 _)
    hs hu hk ha hd hl hK

end
end IsingLattice.Narrow
