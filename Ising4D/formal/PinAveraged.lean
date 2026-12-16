import Ising4D.formal.PinIntegrate
import Ising4D.formal.PinAverage
import Ising4D.formal.ObstaclePrice

/-!
# Averaged one-pin extension

The extension is integrated in both orientations and then averaged
over the full first pair. There are two inverse bubble gains, one
from the local inverse and one from the retained earlier survival.
The rejected contribution never passes through either inverse.
-/

namespace IsingLattice.Thermal.Physical
noncomputable section
open Filter Finset Real Charges Grid Narrow PalmEstimate IsingCurrent Price Ordered
open scoped Classical Topology

theorem average_extension {A : Type*} [Fintype A] {f g h μ : A → ℝ} {L D E K U F : ℝ}
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (hμ : ∀ p, 0 ≤ μ p) (hm : ∑ p, μ p ≤ 1)
    (hf : ∀ p, f p ≤ L*g p + D*(16*(E + K*h p)))
    (hg : integral μ g ≤ U) (hh : integral μ h ≤ F) :
    integral μ f ≤ L*U + D*(16*(E + K*F)) := by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hg hL)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_of_le_one_right hE hm) (mul_le_mul_of_nonneg_left hh hK))
      (by norm_num : (0:ℝ) ≤ 16)) hD))
  simp only [integral,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun p _ => (mul_le_mul_of_nonneg_left (hf p) (hμ p)).trans_eq (by ring)

theorem price_extension_budget {K U X t s : ℝ}
    (h : PriceTime t s) (hK : 0 ≤ K)
    (hx : 0 ≤ X) (ht : 16*betaC*(1+K) ≤ T t) :
    X*(K/B t)*(U/B t)+(betaC-s)*(16*(X*(1/T t^10)+1/T t^10+K*(1/T t^10))) ≤
      (K*U+16*betaC)/B t^2*X+1/T t^4 := by
  have hb := zero_lt_one.trans_le h.large
  have hp := h.valid.pos
  have hβ := sub_le_self betaC h.window.1.le
  have hb' := (pow_le_pow_left₀ hb.le (h.mono.trans h.clock) 2).trans
    (show (T t^2)^2 ≤ T t^10 by
      rw [← pow_mul]; exact pow_le_pow_right₀ h.one (by decide))
  have hh : 1/T t^10 ≤ 1/B t^2 := one_div_le_one_div_of_le (by positivity) hb'
  have hf : 16*betaC*(1+K)*(1/T t^10) ≤ 1/T t^4 := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      show T t^10=T t^6*T t^4 by ring]
    exact mul_le_mul_of_nonneg_right (ht.trans (le_self_pow₀ h.one (by decide))) (by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ betaC*16*X by have := critical_point_bounds.1; positivity)
  have h₂ := mul_le_mul_of_nonneg_right hβ
    (show 0 ≤ 16*(X*(1/T t^10)+1/T t^10+K*(1/T t^10)) by positivity)
  rw [show X*(K/B t)*(U/B t)=K*U/B t^2*X by ring,add_div,add_mul,
    show 16*betaC/B t^2*X=betaC*16*X*(1/B t^2) by ring]
  linarith only [hf,h₁,h₂]

theorem extension_price {W : ℝ} (hW : 0 ≤ W) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      w (betaC-s) (radius 430 t) (radius 425 t) ≤ W/B t →
      ∀ᶠ S : Finset Site in atTop, ∀ z a b : S, z.val = 0 →
      eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) a.val →
      eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) b.val →
      integral (pinVisit (betaC-s) z a)
        (fun P => pinLocal (betaC-s) z b (radius 395 t) (radius 385 t) P -
          pinMiddle (betaC-s) z b (radius 385 t) P) ≤
        K/B t^2 * shiftedTail (betaC-s) b.val (radius 400 t) + 1/T t^4 := by
  obtain ⟨K,hK,hE⟩ := pin_extension
  obtain ⟨U,hU,hμ⟩ := pinVisit_mean hW
  have hβ := critical_point_bounds.1
  refine ⟨K*U+16*betaC,by positivity,?_⟩
  filter_upwards [hE,hμ,obstacles_price,price_time,price_region,
    T_atTop.eventually_ge_atTop (16*betaC*(1+K))] with t he hm ho ht hr hc s hs hw
  have h := ht s hs
  have hp := h.valid.pos
  obtain ⟨hγ,_,hG⟩ := (hr s hs).cut.subcritical
  have hb := zero_lt_one.trans_le h.large
  have hu := (eventually_all_finset (box (farRadius s))).mpr fun c _ => hm s hs hw c
  filter_upwards [he s hs,hu] with S hh hu z a b hz ha hB
  let X := shiftedTail (betaC-s) b.val (radius 400 t)
  let Y := shiftedObstacles (S := S) (betaC-s) b.val (radius 400 t) (rounded (T t/10))
  let E := 1/T t^10
  have hx : 0 ≤ X := shiftedTail_nonneg hγ _ _
  have hE : 0 ≤ E := by unfold E; positivity
  have ha' := hu a.val (mem_sdiff.mp ha.1).1 a z rfl (by simpa only [hz,sub_zero] using ha)
  refine le_trans ?_ (price_extension_budget (U := U) h hK hx hc)
  refine average_extension (mul_nonneg hx (div_nonneg hK hb.le)) hγ
    (add_nonneg (mul_nonneg hx hE) hE) hK (pinVisit_nonneg hγ hG z a)
    (pinVisit_mass hγ hG z a) ?_ ha' (ho s hs S z a b hz ha hB)
  intro P
  have hy : 0 ≤ Y P := shiftedObstacles_nonneg hγ _ _ _ _
  refine pin_local_price hγ hz b (beforeMark S z (radius 385 t) P)
    (beforeMark S z (radius 425 t) P) (radius 395 t) (radius 430 t)
    (X*(K/B t)) (X*E+E+K*Y P) (by positivity) ?_
  intro c d h₁ h₂ u hu'
  exact (hh z c d b hz h₁ h₂ hB u hu' P).trans_eq (by unfold X Y E; ring)

end
end IsingLattice.Thermal.Physical
