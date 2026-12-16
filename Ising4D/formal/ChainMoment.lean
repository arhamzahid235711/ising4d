import Ising4D.formal.ChainPower

/-!
# From a chain estimate to all marker moments

Only the chain inequality for a single terminal is required. The last
spin is summed with its endpoint weight first. Each successive mark
costs a single weighted spin sum. This accounts for repeated labels
and one common supplement at every order.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset
open scoped Classical

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
variable (G : Bonds E V) (J : E → ℝ) (P : Finset V) (w : V → ℝ)
variable {U Q F N : ℝ}

theorem chainPower_row_step (p : ℕ) (a : V) (h : V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hw : ∀ z ∈ P, 0 ≤ w z)
    (hU : 0 ≤ U) (hq : ∑ z ∈ P, w z * correlation G J (pair a z) ≤ Q)
    (hs : ∀ z ∈ P, ∑ y, h y * chainPower G J P w p z y ≤ U) :
    ∑ y, h y * chainPower G J P w (p+1) a y ≤ Q * U := by
  simp only [chainPower_succ,mul_sum]
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right hq hU)
  rw [sum_mul]
  apply sum_le_sum
  intro z hz
  apply le_trans _ (mul_le_mul_of_nonneg_left (hs z hz)
    (mul_nonneg (hw z hz) (correlation_nonneg _ _ _ hJ)))
  rw [mul_sum]
  apply le_of_eq
  exact sum_congr rfl fun y _ => mul_left_comm _ _ _

theorem chainPower_row (p : ℕ) (a : V) (h : V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hw : ∀ z ∈ P, 0 ≤ w z) (hQ : 0 ≤ Q) (hF : 0 ≤ F)
    (hq : ∀ x ∈ insert a P, ∑ z ∈ P, w z * correlation G J (pair x z) ≤ Q)
    (hf : ∀ z ∈ P, ∑ y, h y * correlation G J (pair z y) ≤ F) :
    ∑ y, h y * chainPower G J P w (p+1) a y ≤ Q^(p+1) * F := by
  have hs (r : ℕ) : ∀ z ∈ P, ∑ y, h y * chainPower G J P w r z y ≤ Q^r * F := by
    induction r with
    | zero => simpa using hf
    | succ r ih =>
      intro z hz
      rw [pow_succ',mul_assoc]
      exact chainPower_row_step G J P w r z h hJ hw (by positivity)
        (hq z (mem_insert_of_mem hz)) ih
  rw [pow_succ',mul_assoc]
  exact chainPower_row_step G J P w p a h hJ hw (by positivity)
    (hq a (mem_insert_self _ _)) (hs p)

/-- The explicit premise is the all-mark estimate with terminal y
before performing its weighted sum. -/
def ChainEstimate (p : ℕ) (a : V) (N : ℝ) : Prop :=
  ∀ y, ∑ K : Set V, clusterMass G J a y K *
      (∑ z ∈ P, w z * if z ∈ K then 1 else 0)^p ≤ N * chainPower G J P w p a y

theorem markerMoment_of_chain (X : Set V) (p : ℕ) (a : V) (h : V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hw : ∀ z ∈ P, 0 ≤ w z) (hh : ∀ y, 0 ≤ h y)
    (hN : 0 ≤ N) (hQ : 0 ≤ Q) (hF : 0 ≤ F)
    (hq : ∀ x ∈ insert a P, ∑ z ∈ P, w z * correlation G J (pair x z) ≤ Q)
    (hf : ∀ z ∈ P, ∑ y, h y * correlation G J (pair z y) ≤ F)
    (hc : ChainEstimate G J P w (p+1) a N) :
    markerMoment G J X a h P w (p+1) ≤ N * (Q^(p+1) * F) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (chainPower_row G J P w p a h hJ hw hQ hF hq hf) hN)
  rw [markerMoment_eq,mul_sum]
  apply sum_le_sum
  intro y _
  apply (mul_le_mul_of_nonneg_left (hc y) (terminalWeight_nonneg hh X a y)).trans
  rw [mul_left_comm N]
  have hy : terminalWeight h X a y ≤ h y := by unfold terminalWeight; split; exact hh y; exact le_rfl
  exact mul_le_mul_of_nonneg_right hy
    (mul_nonneg hN (chainPower_nonneg G J P w _ a y hJ hw))

/-- The first factor of a factorial costs one, leaving only n factors. -/
theorem factorial_power (n : ℕ) : ((n+1).factorial : ℝ) ≤ ((n:ℝ)+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact ih.trans (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _)

theorem chain_factorial {p : ℕ} (hp : 1 ≤ p) :
    ((2*p+1).factorial : ℝ) ≤ (3*(p:ℝ))^(2*p) := by
  apply (factorial_power (2*p)).trans
  apply pow_le_pow_left₀ (by positivity)
  have h : (1:ℝ) ≤ p := by exact_mod_cast hp
  push_cast
  linarith

/-- A sufficient moment budget whenever the single-chain coefficient
is at most the stated factorial. -/
def chainMomentPrice (p : ℕ) (Q F : ℝ) : ℝ := ((3 * (p:ℝ))^2 * Q)^p * F

theorem markerMoment_price (X : Set V) (p : ℕ) (a : V) (h : V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hw : ∀ z ∈ P, 0 ≤ w z) (hh : ∀ y, 0 ≤ h y)
    (hQ : 0 ≤ Q) (hF : 0 ≤ F)
    (hq : ∀ x ∈ insert a P, ∑ z ∈ P, w z * correlation G J (pair x z) ≤ Q)
    (hf : ∀ z ∈ P, ∑ y, h y * correlation G J (pair z y) ≤ F)
    (hc : ChainEstimate G J P w (p+1) a ((2*(p+1)+1).factorial : ℝ)) :
    markerMoment G J X a h P w (p+1) ≤ chainMomentPrice (p+1) Q F := by
  apply (markerMoment_of_chain G J P w X p a h hJ hw hh
    (by positivity) hQ hF hq hf hc).trans
  rw [chainMomentPrice,mul_pow,← pow_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right (chain_factorial (Nat.succ_pos _)) (by positivity)

/-- Choose the moment order after the cap. With 36·m²·Q ≤ T, the cap
tail loses at most T times the terminal bound times 4 to the power -m. -/
theorem chain_cap_tail (p : ℕ) {T : ℝ} (hT : 0 < T) (hQ : 0 ≤ Q) (hF : 0 ≤ F)
    (ht : 36 * ((p+1:ℕ):ℝ)^2 * Q ≤ T) :
    chainMomentPrice (p+1) Q F / T^p ≤ T * F * (1/4:ℝ)^(p+1) := by
  apply (div_le_iff₀ (by positivity : 0 < T^p)).mpr
  have hu : (3 * ((p+1:ℕ):ℝ))^2 * Q ≤ T * (1/4) := by nlinarith only [ht]
  apply (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hu (p+1)) hF).trans_eq
  rw [mul_pow,pow_succ T]
  ring

end
end IsingCurrent
