import Ising4D.formal.CJNQuotient

/-!
# Exact secant identity for one bond

Changing one coupling by t multiplies the spin weight by
cosh t + sinh t σᵤσᵥ. This gives a signed correlation increment
with coefficient sinh t times the old-to-new partition ratio.
No assumption about the sign of a field or convergence of a
series is used here.
-/

namespace IsingCurrent.CJN
noncomputable section
open CurrentSwitch Finset Jet
open scoped Classical
variable {V E : Type*} (G : Bonds E V) [Fintype E] [DecidableEq V] [Fintype V]
  (J K : E → ℝ) (e : E)

omit [Fintype V] [DecidableEq V] in
theorem bond_energy (hc : ∀ i, i ≠ e → J i = K i) (σ : Bits V) :
    energy G K σ - energy G J σ =
      (K e - J e) * (sign (σ (G.left e)) * sign (σ (G.right e))) := by
  unfold energy
  rw [← sum_sub_distrib,sum_eq_single e,sub_mul]
  · intro i _ hi
    rw [hc i hi,sub_self]
  · simp

theorem bond_weight (hc : ∀ i, i ≠ e → J i = K i) (σ : Bits V) :
    spinWeight G K σ = spinWeight G J σ *
      (Real.cosh (K e - J e) + Real.sinh (K e - J e) *
        character (pair (G.left e) (G.right e)) σ) := by
  have he := sub_eq_iff_eq_add'.mp (bond_energy G J K e hc σ)
  rw [spinWeight,spinWeight,he,Real.exp_add,character_pair,Real.cosh_eq,Real.sinh_eq]
  rcases sign_cases (σ (G.left e)) with h|h <;>
    rcases sign_cases (σ (G.right e)) with k|k <;> rw [h,k] <;>
    simp only [neg_mul,one_mul,mul_one,neg_neg,mul_neg] <;> ring

theorem bond_total (hc : ∀ i, i ≠ e → J i = K i) (A : Bits V) :
    spinSum G K A = Real.cosh (K e - J e) * spinSum G J A +
      Real.sinh (K e - J e) * spinSum G J (pair (G.left e) (G.right e) + A) := by
  simp only [spinSum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  rw [bond_weight G J K e hc,character_add]
  ring

def slope : ℝ := Real.sinh (K e - J e) * spinPartition G J / spinPartition G K

theorem slope_nonneg (h : J e ≤ K e) : 0 ≤ slope G J K e := by
  have ht : 0 ≤ K e - J e := sub_nonneg.mpr h
  have hs : 0 ≤ Real.sinh (K e - J e) := by
    rw [Real.sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
      ((neg_nonpos.mpr ht).trans ht))) zero_le_two
  exact div_nonneg (mul_nonneg hs (spinPartition_pos G J).le) (spinPartition_pos G K).le

theorem correlation_step (hc : ∀ i, i ≠ e → J i = K i) (A : Bits V) :
    correlation G K A = correlation G J A + slope G J K e *
      (correlation G J (pair (G.left e) (G.right e) + A) -
        correlation G J (pair (G.left e) (G.right e)) * correlation G J A) := by
  have hz := bond_total G J K e hc 0
  rw [spinSum_zero,spinSum_zero,add_zero,spinSum_eq_correlation] at hz
  have hp := (spinPartition_pos G K).ne'
  apply mul_right_cancel₀ hp
  rw [← spinSum_eq_correlation,bond_total G J K e hc,spinSum_eq_correlation,
    spinSum_eq_correlation,add_mul,slope,mul_right_comm (_ / _),div_mul_cancel₀ _ hp,hz]
  ring

theorem F_step (hc : ∀ i, i ≠ e → J i = K i) (hJ : ∀ i, 0 ≤ J i) :
    F G K = F G J * (1 - C (slope G J K e) * H G J (G.left e) (G.right e)) := by
  let x := G.left e
  let y := G.right e
  let c := C (slope G J K e) (V := V)
  calc
    _ = F G J + c * (B G J x y - C (correlation G J (pair x y)) * F G J) := by
      ext w
      rw [val_add,C_mul,val_sub,B_val,C_mul,F,F,rot_val,rot_val,realJet_val,realJet_val,
        correlation_step G J K e hc]
      simp only [add_zero,x,y]
      ring
    _ = F G J + c * (B G J x y * (F G J * inv1 (F G J)) -
        C (correlation G J (pair x y)) * F G J) := by rw [mul_inv1 (F_nil G J hJ),mul_one]
    _ = _ := by unfold c x y H; ring

end
end IsingCurrent.CJN
