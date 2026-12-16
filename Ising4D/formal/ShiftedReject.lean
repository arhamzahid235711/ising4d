import Ising4D.formal.ShiftedNear

/-!
# Complete rejection bound for two legs

Each leg may be an ordinary spin function or a displaced product.
For a near miss in one leg the other displaced pole must be distant.
There is no spatial restriction on the summation set apart from
avoiding the specified box about the origin.
-/

namespace IsingLattice.Charges.Shifted

noncomputable section

open Finset Narrow PalmEstimate Thermal Thermal.Physical
open scoped Classical

variable {t s : ℝ} {a x b y v : Site} {f g : Site → ℝ}

theorem weak_bound (h : Scale t s) (l : Leg t s a x f) (r : Leg t s b y g)
    (hv : v-a ∈ box (farRadius s^2) ∧ v-x ∈ box (farRadius s^2))
    (he : ¬ (adequate (betaC-s) (1/T t^80) (v-a) ∧ adequate (betaC-s) (1/T t^80) (v-x))) :
    f v * g v ≤ 1/T t^20 * weakCost s a x b y v := by
  have ht := h.pos
  have h₁ := l.low v hv.1 hv.2 he
  have h₂ : T t^20 * (1/T t^80) ≤ 1/T t^20 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),mul_one,one_mul,← pow_add]
    exact pow_le_pow_right₀ h.time.one (by decide)
  have h₃ : weak (farRadius s ^ 2) a x v * basic (betaC-s) b y v ≤ weakCost s a x b y v := by
    unfold weakCost
    linarith only [sq_nonneg (weak (farRadius s ^ 2) a x v-basic (betaC-s) b y v),
      sq_nonneg (weak (farRadius s ^ 2) a x v),sq_nonneg (basic (betaC-s) b y v)]
  refine (mul_le_mul h₁ (r.major v) (r.nonneg v) ((l.nonneg v).trans h₁)).trans ?_
  refine le_trans (b := T t^20 * (1/T t^80) *
    (weak (farRadius s ^ 2) a x v * basic (betaC-s) b y v)) (le_of_eq (by ring)) ?_
  exact (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ T t^20 * (1/T t^80))).trans
    (mul_le_mul_of_nonneg_right h₂ (weak_nonneg _ _ _ _ _ _))

theorem one_failed (h : Scale t s) (l : Leg t s a x f) (r : Leg t s b y g)
    (hv : radius 400 t < maxRadius v)
    (hy : v-x ∈ box (radius 405 t) → radius 402 t ≤ maxRadius (v-y))
    (he : ¬ good t s a x v) :
    f v * g v ≤ 1/T t^20 * rejection t s a x b y v := by
  have ht := h.pos
  have hn := near_nonneg t s a x v
  have hf := far_nonneg h b y v
  have hw := weak_nonneg s a x b y v
  unfold rejection
  by_cases hh : v-a ∈ box (farRadius s^2) ∧ v-x ∈ box (farRadius s^2)
  · by_cases hx : v-x ∈ box (radius 405 t)
    · exact (near_bound h l r hx (small_origin h r.near hv).le (hy hx)).trans
        (mul_le_mul_of_nonneg_left (by linarith only [hf,hw]) (by positivity))
    have ha : v-a ∉ box (radius 405 t) :=
      fun hm => (not_le.mpr ((gap_order h).trans_lt (small_origin h l.near hv))) (maxRadius_le.mpr hm)
    refine (weak_bound h l r hh ?_).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hn,hf]) (by positivity))
    exact fun hg => he ⟨⟨mem_sdiff.mpr ⟨hh.1,ha⟩,hg.1⟩,⟨mem_sdiff.mpr ⟨hh.2,hx⟩,hg.2⟩⟩
  exact (far_bound h l r hh).trans
    (mul_le_mul_of_nonneg_left (by linarith only [hn,hw]) (by positivity))

theorem reject (h : Scale t s) (l : Leg t s a x f) (r : Leg t s b y g)
    (H : Finset Site) (hH : ∀ v ∈ H, radius 400 t < maxRadius v)
    (hy : ∀ v ∈ H, v-x ∈ box (radius 405 t) → radius 402 t ≤ maxRadius (v-y))
    (hx : ∀ v ∈ H, v-y ∈ box (radius 405 t) → radius 402 t ≤ maxRadius (v-x))
    (E : Site → Prop) (he : ∀ v, good t s a x v → good t s b y v → E v) :
    (∑ v ∈ H, if E v then 0 else f v * g v) ≤ 1/T t^11 := by
  have ht := h.pos
  have hc : 0 ≤ 1/T t^20 := by positivity
  calc
    _ ≤ ∑ v ∈ H, 1/T t^20 * (rejection t s a x b y v + rejection t s b y a x v) := by
      refine sum_le_sum fun v hv => ?_
      have ha := rejection_nonneg h a x b y v
      have hb := rejection_nonneg h b y a x v
      split
      · exact mul_nonneg hc (add_nonneg ha hb)
      next hn =>
        by_cases h₁ : good t s a x v
        · rw [mul_comm (f v)]
          exact (one_failed h r l (hH _ hv) (hx _ hv) (mt (he v h₁) hn)).trans
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha) hc)
        exact (one_failed h l r (hH _ hv) (hy _ hv) h₁).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hb) hc)
    _ ≤ 1/T t^20 * (T t^3 + T t^3) := by
      rw [← mul_sum,sum_add_distrib]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (rejection_sum h H a x b y) (rejection_sum h H b y a x)) hc
    _ ≤ _ := by
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
      have hu : 2 ≤ T t^6 := (by norm_num : (2:ℝ) ≤ 100).trans
        (h.large.trans (le_self_pow₀ h.time.one (by decide)))
      linarith only [mul_le_mul_of_nonneg_right hu (pow_nonneg ht.le 14)]

end
end IsingLattice.Charges.Shifted
