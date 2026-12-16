import Ising4D.formal.ExponentialDecay
import Ising4D.formal.ThermalResponse

/-!
# Differentiating polynomially growing displacement tests

The same finite susceptibility assumption as for the thermal identity
implies every fixed moment needed to differentiate the mixed endpoint
sum. The proof retains the shift of the second endpoint by e. No
estimate here gives constants uniform as β approaches a critical point.
-/

namespace IsingLattice
noncomputable section
open Endpoint Finset

variable {β γ p C : ℝ} {k : ℕ} {φ : Site → ℝ}

theorem expWeight_pos (p : ℝ) (x : Site) : 0 < expWeight p x := Real.exp_pos _

theorem expWeight_add_le (hp : 0 ≤ p) (x y : Site) :
    expWeight p (x+y) ≤ expWeight p x * expWeight p y := by
  unfold expWeight
  rw [← Real.exp_add, ← mul_add]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hp
  exact_mod_cast l1_add_le x y

theorem expWeight_sub_le (hp : 0 ≤ p) (x y : Site) :
    expWeight p (x-y) ≤ expWeight p x * expWeight p y := by
  simpa [expWeight, sub_eq_add_neg] using expWeight_add_le hp x (-y)

theorem expWeight_endpoints (hp : 0 ≤ p) (x y e : Site) :
    expWeight p (x-y) ≤ expWeight p x * (expWeight p (y-e) * expWeight p e) := by
  apply (expWeight_sub_le hp x y).trans
  apply mul_le_mul_of_nonneg_left _ (expWeight_pos p x).le
  simpa only [sub_add_cancel] using expWeight_add_le hp (y-e) e

theorem polynomial_domination (hp : 0 < p) (hc : 0 ≤ C)
    (hφ : ∀ v, |φ v| ≤ C * (1 + (l1 v : ℝ))^k) :
    ∃ K, 0 ≤ K ∧ ∀ v, |φ v| ≤ K * expWeight p v := by
  refine ⟨C * (Real.exp p * (k.factorial : ℝ) / p^k), by positivity, ?_⟩
  intro v
  refine (hφ v).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos hp k)).mpr
  have h := (div_le_iff₀ (by positivity : 0 < (k.factorial : ℝ))).mp
    (Real.pow_div_factorial_le_exp (p * (1 + (l1 v : ℝ))) (by positivity) k)
  rw [mul_pow, show p * (1 + (l1 v : ℝ)) = p + p * (l1 v : ℝ) by ring,
      Real.exp_add, mul_comm (p^k)] at h
  exact h.trans_eq (by unfold expWeight; ring)

theorem G_polynomial_summable (hβ : 0 ≤ β) (hs : Summable (G β)) (hc : 0 ≤ C)
    (hφ : ∀ v, |φ v| ≤ C * (1 + (l1 v : ℝ))^k) :
    Summable (fun v => φ v * G β v) := by
  obtain ⟨p,hp,hpG⟩ := G_exponential hβ hs
  obtain ⟨K,_,hK⟩ := polynomial_domination hp hc hφ
  apply Summable.of_norm_bounded _ (hpG.mul_left K)
  intro v
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (G_nonneg hβ _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hK _) (G_nonneg hβ _)

theorem endpoint_polynomial_summable (hβ : 0 ≤ β) (hs : Summable (G β)) (hc : 0 ≤ C)
    (hφ : ∀ v, |φ v| ≤ C * (1 + (l1 v : ℝ))^k) (e : Site) :
    Summable (tested (majorant (G β)) φ e) := by
  obtain ⟨p,hp,hpG⟩ := G_exponential hβ hs
  obtain ⟨K,hK0,hK⟩ := polynomial_domination hp hc hφ
  have hW (x : Site) := mul_nonneg (expWeight_pos p x).le (G_nonneg hβ x)
  have hm := majorant_product hW hpG e
  apply Summable.of_norm_bounded _ (hm.mul_left (K * expWeight p e))
  rintro ⟨x,y⟩
  have h := (hK (x-y)).trans (mul_le_mul_of_nonneg_left (expWeight_endpoints hp.le x y e) hK0)
  simp only [tested, majorant, sub_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg (G_nonneg hβ _)]
  refine (mul_le_mul_of_nonneg_right h (mul_nonneg (G_nonneg hβ x) (G_nonneg hβ (y-e)))).trans_eq ?_
  ring

theorem polynomial_G_hasDerivAt (hβ : 0 < β) (hs : Summable (G β)) (hc : 0 ≤ C)
    (hφ : ∀ v, |φ v| ≤ C * (1 + (l1 v : ℝ))^k) :
    HasDerivAt (fun t => ∑' v, φ v * G t v)
      (8 * (chi β)^2 * endpointAvg β φ) β := by
  obtain ⟨γ,hbg,hg⟩ := exists_larger_summable hβ.le hs
  exact weighted_G_hasDerivAt hβ hbg hg (G_polynomial_summable hβ.le hs hc hφ)
    (endpoint_polynomial_summable (hβ.trans hbg).le hg hc hφ)

theorem polynomial_G_div_chi (hβ : 0 < β) (hs : Summable (G β)) (hc : 0 ≤ C)
    (hφ : ∀ v, |φ v| ≤ C * (1 + (l1 v : ℝ))^k) :
    deriv (fun t => ∑' v, φ v * G t v) β / deriv chi β = conditionedEndpoint β φ := by
  obtain ⟨γ,hbg,hg⟩ := exists_larger_summable hβ.le hs
  exact weighted_G_div_chi hβ hbg hg (G_polynomial_summable hβ.le hs hc hφ)
    (endpoint_polynomial_summable (hβ.trans hbg).le hg hc hφ)

/-- Axial displacement test, with arbitrary nonnegative integer exponent. -/
def coordinatePower (i : Fin 4) (k : ℕ) (v : Site) : ℝ := (v i : ℝ)^k

def axialMoment (i : Fin 4) (k : ℕ) (β : ℝ) : ℝ :=
  ∑' v, coordinatePower i k v * G β v

theorem coordinatePower_bound (i : Fin 4) (k : ℕ) (v : Site) :
    |coordinatePower i k v| ≤ 1 * (1 + (l1 v : ℝ))^k := by
  rw [coordinatePower, abs_pow, one_mul]
  apply pow_le_pow_left₀ (abs_nonneg _)
  have h : (v i).natAbs ≤ l1 v :=
    single_le_sum (f := fun j => (v j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hh : ((v i).natAbs : ℝ) ≤ l1 v := by exact_mod_cast h
  rw [Int.cast_natAbs, Int.cast_abs] at hh
  exact hh.trans (le_add_of_nonneg_left zero_le_one)

theorem axialMoment_summable (hβ : 0 ≤ β) (hs : Summable (G β)) (i : Fin 4) (k : ℕ) :
    Summable (fun v => coordinatePower i k v * G β v) :=
  G_polynomial_summable hβ hs zero_le_one (coordinatePower_bound i k)

theorem axialMoment_hasDerivAt (hβ : 0 < β) (hs : Summable (G β)) (i : Fin 4) (k : ℕ) :
    HasDerivAt (axialMoment i k) (8 * (chi β)^2 * endpointAvg β (coordinatePower i k)) β :=
  polynomial_G_hasDerivAt hβ hs zero_le_one (coordinatePower_bound i k)

theorem axialMoment_div_chi (hβ : 0 < β) (hs : Summable (G β)) (i : Fin 4) (k : ℕ) :
    deriv (axialMoment i k) β / deriv chi β = conditionedEndpoint β (coordinatePower i k) :=
  polynomial_G_div_chi hβ hs zero_le_one (coordinatePower_bound i k)

theorem bounded_G_div_chi (hβ : 0 < β) (hs : Summable (G β)) (hφ : ∀ v, |φ v| ≤ C) :
    deriv (fun t => ∑' v, φ v * G t v) β / deriv chi β = conditionedEndpoint β φ := by
  apply polynomial_G_div_chi (k := 0) hβ hs ((abs_nonneg _).trans (hφ 0))
  simpa using hφ

theorem G_hasDerivAt_of_summable (hβ : 0 < β) (hs : Summable (G β)) (v : Site) :
    HasDerivAt (fun t => G t v) (siteResponse (J β) v) β := by
  obtain ⟨γ,hbg,hg⟩ := exists_larger_summable hβ.le hs
  exact G_hasDerivAt hβ hbg hg v

theorem chi_hasDerivAt_of_summable (hβ : 0 < β) (hs : Summable (G β)) :
    HasDerivAt chi (8 * (chi β)^2 * q β) β := by
  obtain ⟨γ,hbg,hg⟩ := exists_larger_summable hβ.le hs
  exact chi_hasDerivAt hβ hbg hg

theorem chi_deriv_pos_of_summable (hβ : 0 < β) (hs : Summable (G β)) : 0 < deriv chi β := by
  obtain ⟨γ,hbg,hg⟩ := exists_larger_summable hβ.le hs
  exact chi_deriv_pos hβ hbg hg

theorem thermal_hasDerivAt_of_summable {ξ t : ℝ} (hβ : 0 < ξ-t) (hs : Summable (G (ξ-t))) :
    HasDerivAt (fun s => (chi (ξ-s))⁻¹) (8 * q (ξ-t)) t := by
  obtain ⟨γ,hbg,hg⟩ := exists_larger_summable hβ.le hs
  exact thermal_hasDerivAt hβ hbg hg

theorem infiniteBubble_log_response_of_summable (hβ : 0 < β) (hs : Summable (G β)) :
    chi β * (deriv infiniteBubble β / deriv chi β) =
      2 * chi β * conditionedEndpoint β (G β) := by
  obtain ⟨γ,hbg,hg⟩ := exists_larger_summable hβ.le hs
  exact infiniteBubble_log_response hβ hbg hg

end
end IsingLattice
