import Ising4D.formal.PalmGrowth
import Ising4D.formal.DPInput

/-!
# The sliding bubble estimate from the sliding susceptibility

Use the ordinary truncated spin sum. The sliding susceptibility
estimate is the dimension-four specialization of Aizenman and
Duminil-Copin, Theorem 5.6. Its factor C/β is retained in the
constant T. No visit comparison occurs in this argument.
-/

namespace IsingLattice.PalmEstimate

open Finset Filter Real
open scoped Classical Topology
noncomputable section

variable {β A C K a d ε : ℝ} {L r U n : ℕ}

variable {T : ℝ} {m : ℕ}

def normalizedSpin (β : ℝ) (m : ℕ) : ℝ := spinSum β m / (m:ℝ)^2

/-- Equation (5.24), with T including the inverse temperature factor. -/
def SlidingIR (β T : ℝ) : Prop :=
  ∀ ⦃l m : ℕ⦄, 1 ≤ l → l ≤ m → normalizedSpin β m ≤ T*normalizedSpin β l

theorem spin_nonneg (hβ : 0 ≤ β) (m : ℕ) : 0 ≤ normalizedSpin β m :=
  div_nonneg (sum_nonneg fun _ _ => G_nonneg hβ _) (sq_nonneg _)

theorem spin_one (hβ : 0 ≤ β) : normalizedSpin β 1 ≤ 81 := by
  simp only [normalizedSpin,Nat.cast_one,one_pow,div_one]
  calc
    _ ≤ ∑ _ ∈ box 1, (1:ℝ) := sum_le_sum fun x _ => G_le_one hβ x
    _ = _ := by norm_num [box_card]

theorem spin_cauchy (β : ℝ) (D : Finset Site) :
    (∑ x ∈ D, G β x)^2 ≤ D.card * ∑ x ∈ D, G β x^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq D (fun _ => (1:ℝ)) (G β)

theorem shell_card (hm : 0 < m) :
    ((box (2*m) \ box m).card:ℝ) ≤ (5*(m:ℝ))^4 := by
  have h : (box (2*m) \ box m).card ≤ (box (2*m)).card := card_le_card sdiff_subset
  rw [box_card] at h
  exact_mod_cast (h.trans (Nat.pow_le_pow_left (show 2*(2*m)+1 ≤ 5*m by omega) 4))

theorem spin_energy (β : ℝ) (hm : 0 < m) :
    8*normalizedSpin β (2*m)^2 ≤ normalizedSpin β m^2 +
      625*(bubble (G β) (2*m) - bubble (G β) m) := by
  let S := box (2*m) \ box m
  have hs : ∑ x ∈ S, G β x = spinSum β (2*m) - spinSum β m :=
    eq_sub_iff_add_eq.mpr (sum_sdiff (box_mono (by omega)))
  have hb : ∑ x ∈ S, G β x^2 = bubble (G β) (2*m) - bubble (G β) m :=
    eq_sub_iff_add_eq.mpr (sum_sdiff (box_mono (by omega)))
  have h := (spin_cauchy β S).trans
    (mul_le_mul_of_nonneg_right (shell_card hm) (sum_nonneg fun _ _ => sq_nonneg _))
  rw [hs,hb] at h
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have h₁ : normalizedSpin β m^2*(m:ℝ)^4 = spinSum β m^2 := by
    unfold normalizedSpin
    rw [div_pow,div_mul_eq_mul_div,div_eq_iff (by positivity)]
    ring
  have h₂ : normalizedSpin β (2*m)^2*(16*(m:ℝ)^4) = spinSum β (2*m)^2 := by
    unfold normalizedSpin
    push_cast
    rw [div_pow,div_mul_eq_mul_div,div_eq_iff (by positivity)]
    ring
  apply (mul_le_mul_right (show 0 < 2*(m:ℝ)^4 by positivity)).mp
  linarith only [h,h₁,h₂,sq_nonneg (spinSum β (2*m) - 2*spinSum β m)]

/-- The extra terminal square absorbs the previous square when the
radius doubles. This gives the dyadic sum estimate without a
convolution over shell sequences. -/
theorem dyadic_energy (hβ : 0 ≤ β) (h : SlidingIR β T) (n : ℕ) (hm : 2^n ≤ m) :
    ((n:ℝ)+1)*normalizedSpin β m^2 + T^2*normalizedSpin β (2^n)^2 ≤
      200*T^2*bubble (G β) (2^n) := by
  induction n with
  | zero =>
    rw [pow_zero] at hm ⊢
    have hc := spin_cauchy β (box 1)
    rw [box_card] at hc
    norm_num at hc
    have hc' : normalizedSpin β 1 ^2 ≤ 81 * bubble (G β) 1 := by
      simpa only [normalizedSpin,Nat.cast_one,one_pow,div_one] using hc
    have hz := pow_le_pow_left₀ (spin_nonneg hβ m) (h le_rfl hm) 2
    have hb : 0 ≤ bubble (G β) 1 := sum_nonneg fun _ _ => sq_nonneg _
    push_cast
    linarith only [hz,mul_le_mul_of_nonneg_left hc' (sq_nonneg T),mul_nonneg (sq_nonneg T) hb]
  | succ n ih =>
    rw [pow_succ' (2:ℕ) n] at hm ⊢
    have hp : 0 < (2:ℕ)^n := by positivity
    have h₁ := ih (by omega)
    have h₂ := pow_le_pow_left₀ (spin_nonneg hβ m) (h (by omega) hm) 2
    have h₃ := spin_energy β hp
    have h₄ := bubble_mono (G β) (show 2^n ≤ 2*2^n by omega)
    rw [Nat.cast_succ]
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (sq_nonneg T),
      mul_le_mul_of_nonneg_left h₄ (sq_nonneg T),
      mul_nonneg (sq_nonneg T) (sq_nonneg (normalizedSpin β (2^n)))]

theorem spin_log_bound (hβ : 0 ≤ β) (h : SlidingIR β T) (hL : 2 ≤ L) (hm : L ≤ m) :
    normalizedSpin β m^2*log L ≤ 200*T^2*bubble (G β) L := by
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near (show 1 ≤ L by omega) (show (1:ℕ)<2 by omega)
  have hp : 0 < (L:ℝ) := by exact_mod_cast show 0 < L by omega
  have h₁ : log L ≤ (n:ℝ)+1 := by
    have hu := log_le_log hp (show (L:ℝ) ≤ 2^(n+1) by exact_mod_cast hn'.le)
    rw [log_pow] at hu
    push_cast at hu
    have h₂ := log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    exact hu.trans (mul_le_of_le_one_right (by positivity) (by linarith))
  have h₂ := dyadic_energy hβ h n (hn.trans hm)
  linarith only [h₂,mul_le_mul_of_nonneg_right h₁ (sq_nonneg (normalizedSpin β m)),
    mul_nonneg (sq_nonneg T) (sq_nonneg (normalizedSpin β (2^n))),
    mul_le_mul_of_nonneg_left (bubble_mono (G β) hn) (sq_nonneg T)]

end
end IsingLattice.PalmEstimate
