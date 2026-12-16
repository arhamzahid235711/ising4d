import Ising4D.formal.PinVisitBound
import Ising4D.formal.SquareScales

/-!
# The two single-hit factors in the pin peel

If v is far from both 0 and a, the product of the two inverse-square
transfer kernels gains the square of this distance. The lower
threshold on G(a) then pays the only pin denominator. The remaining
star leg is charged in units of G(v).
-/

namespace IsingLattice.Charges

noncomputable section
open IsingCurrent CurrentSwitch Finset Filter Ordered Price Detector ConnectedHit HitProduct
open scoped Classical Topology

variable {S : Finset Site} {β C ξ η ε : ℝ} {z a v : S} {m r M N : ℕ}

open PalmEstimate
variable {P : ℕ}

def noisePoint := hitExitFactor 2 irCost
def noiseStar := windowFactor 2 * (144*irCost*1)

theorem noisePoint_nonneg : 0 ≤ noisePoint := by
  unfold noisePoint hitExitFactor
  exact mul_nonneg (windowFactor_nonneg zero_le_two) (sq_nonneg _)

theorem noiseStar_nonneg : 0 ≤ noiseStar := by
  have := irCost_pos
  exact mul_nonneg (windowFactor_nonneg zero_le_two) (by positivity)

theorem pin_hit (hβ : 0 ≤ β) (ht : β ≤ betaC) (hm : CrossingReady betaC 2 m)
    (z a v : S) (hz : 4*m ≤ radiusAt S v.val z) (ha : 4*m ≤ radiusAt S v.val a) :
    hitLeg (spinGraph S) (fun _ => β) (hitRegion S v.val m) z (atPin β z a) ≤
      (G β (a.val-z.val))⁻¹ * (noisePoint * ((m:ℝ)^2*crossingLog m) /
        (1+(radiusAt S v.val z:ℝ))^2 / (1+(radiusAt S v.val a:ℝ))^2) := by
  obtain ⟨h₁,h₂⟩ := hitbox_rate critical_point_bounds.1.le zero_le_two irCost_pos.le
    Sliding.infrared hm S (fun _ => β) (fun _ => hβ) (fun _ => ht) v.val z a hz ha
  simp only [hitLeg,atPin,pin,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
  exact mul_le_mul_of_nonneg_left (h₁.trans h₂) (inv_nonneg.mpr (G_nonneg hβ _))

theorem star_hit (hβ : 0 ≤ β) (ht : β ≤ betaC) (hs : Summable (G β))
    (hm : CrossingReady betaC 2 m) (z v : S) (hz : 4*m ≤ radiusAt S v.val z) :
    hitLeg (spinGraph S) (fun _ => β) (hitRegion S v.val m) z (palmWeight S β) ≤
      noiseStar * ((m:ℝ)^2*crossingLog m) / (1+(radiusAt S v.val z:ℝ))^2 := by
  have hh := weight_nonneg_palm (S:=S) hβ hs
  have h₁ := hitbox_row critical_point_bounds.1.le zero_le_two irCost_pos.le Sliding.infrared
    hm S (fun _ => β) (fun _ => β) (fun _ => hβ) le_rfl (fun _ => ht)
    v.val z hz ∅ (palmWeight S β) hh zero_le_one
    (fun y _ => terminal_cap_palm hβ hs _ (fun _ => hβ) (fun _ => le_rfl) y _ le_rfl)
  refine le_trans ?_ h₁
  simp only [terminalWeight,Set.mem_empty_iff_false,or_self,if_false]
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (singleHit_le_supplemented (spinGraph S) (fun _ => β) _ _ _ (fun _ => hβ)) (hh y)

private theorem noise_point_scalar {A H X V Y P : ℝ} (hA : 0 ≤ A)
    (hp : 0 < P) (hp' : P ≤ V) (hq' : P ≤ Y) (hX : 0 ≤ X) (hx : X ≤ V+Y)
    (hξ : 0 < ξ) (hh : 0 < H) (h : ξ ≤ H*X^2) :
    H⁻¹ * (A/V^2/Y^2) ≤ 4*A/ξ/P^2 := by
  have hv := hp.trans_le hp'
  have hy := hp.trans_le hq'
  have he : X*P ≤ 2*(V*Y) := by
    linarith only [mul_le_mul_of_nonneg_right hx hp.le,
      mul_le_mul_of_nonneg_left hp' hy.le,mul_le_mul_of_nonneg_left hq' hv.le]
  have h' : ξ * P^2 ≤ 4*H*V^2*Y^2 := by
    have h₁ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hX hp.le) he 2) hh.le
    linarith only [h₁,mul_le_mul_of_nonneg_right h (sq_nonneg P)]
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h' hA]

private theorem noise_star_scalar {A H V : ℝ} (hA : 0 ≤ A) (hv : 0 < V)
    (hη : 0 < η) (h : η ≤ H*V^2) : A/V^2 ≤ A/η*H := by
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h hA]

def pinPeelBudget (m P : ℕ) (ξ η : ℝ) :=
  8*noisePoint*noiseStar * (((m:ℝ)^2/P)^2) * (crossingLog m)^2 * ξ⁻¹ * η⁻¹

theorem pin_noise_bound (hβ : 0 ≤ β) (ht : β ≤ betaC) (hs : Summable (G β))
    (hm : CrossingReady betaC 2 m) (hP : 4*m ≤ P) (z a v : S) (hz : z.val = 0)
    (hξ : 0 < ξ) (hη : 0 < η) (ha : adequate β ξ a.val) (hv : adequate β η v.val)
    (h₁ : P ≤ maxRadius v.val) (h₂ : P ≤ maxRadius (v.val-a.val)) :
    pinNoise β z a v m ≤ G β v.val * pinPeelBudget m P ξ η := by
  have hp : 0 < P := by have := hm.pos; omega
  have h₃ : radiusAt S v.val z = maxRadius v.val := by
    unfold radiusAt
    rw [maxRadius_symm,hz,sub_zero]
  have h₄ : radiusAt S v.val a = maxRadius (v.val-a.val) := maxRadius_symm _ _
  have h₅ : 4*m ≤ radiusAt S v.val z := by rw [h₃]; exact hP.trans h₁
  have h₆ : 4*m ≤ radiusAt S v.val a := by rw [h₄]; exact hP.trans h₂
  have ha' := pin_positive hξ ha
  have h₇ : (P:ℝ) ≤ 1+(maxRadius v.val:ℝ) := by
    exact (Nat.cast_le.mpr h₁).trans (le_add_of_nonneg_left zero_le_one)
  have h₈ : (P:ℝ) ≤ 1+(maxRadius (v.val-a.val):ℝ) := by
    exact (Nat.cast_le.mpr h₂).trans (le_add_of_nonneg_left zero_le_one)
  have hx : 1+(maxRadius a.val:ℝ) ≤
      1+(maxRadius v.val:ℝ)+(1+(maxRadius (v.val-a.val):ℝ)) := by
    have h := maxRadius_triangle 0 v.val a.val
    rw [sub_zero,sub_zero,maxRadius_symm a.val v.val] at h
    exact_mod_cast show 1+maxRadius a.val ≤ 1+maxRadius v.val+(1+maxRadius (v.val-a.val))
      by omega
  have hA := noisePoint_nonneg
  have hB := noiseStar_nonneg
  have hL := crossingLog_pos m
  have hp₀ := pin_hit hβ ht hm z a v h₅ h₆
  have hs₀ := star_hit hβ ht hs hm z v h₅
  rw [h₃,h₄,hz,sub_zero] at hp₀
  rw [h₃] at hs₀
  have hp₁ := hp₀.trans (noise_point_scalar (by positivity) (by positivity) h₇ h₈
    (by positivity) hx hξ ha' ha)
  have hs₁ := hs₀.trans (noise_star_scalar (by positivity) (by positivity) hη hv)
  have hk : 0 ≤ hitLeg (spinGraph S) (fun _ => β) (hitRegion S v.val m) z (palmWeight S β) :=
    sum_nonneg fun y _ => mul_nonneg (weight_nonneg_palm hβ hs y)
      (singleHit_nonneg (spinGraph S) (fun _ => β) _ _ _ (fun _ => hβ))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hp₁ zero_le_two) hs₁ hk (by positivity)).trans_eq ?_
  unfold pinPeelBudget
  ring

end
end IsingLattice.Charges
