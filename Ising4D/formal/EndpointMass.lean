import Ising4D.formal.LatticeResponse
import Ising4D.formal.FreeDisconnection

/-!
# Positivity and bounds for endpoint masses on ℤ⁴

The disconnection kernel is a nonnegative submeasure of the product of
two unrestricted rows. Summability of the full two-point function alone
gives strict positivity of the averaged disconnection probability.
-/

namespace IsingLattice
noncomputable section
open Endpoint Finset CurrentSwitch IsingCurrent

variable {β γ : ℝ} {φ : Site → ℝ}

theorem J_recenter (hβ : 0 ≤ β) (a x b y : Site) :
    J β a x b y = J β 0 (x-a) (b-a) (y-a) := by
  simpa only [← sub_eq_add_neg, sub_self] using (J_translate hβ a x b y (-a)).symm

theorem J_majorant (hβ : 0 ≤ β) (hbg : β ≤ γ) (a x b y : Site) :
    J β a x b y ≤ majorant (G γ) a x b y :=
  (J_le hβ a x b y).trans (mul_le_mul (G_mono hβ hbg _) (G_mono hβ hbg _)
    (G_nonneg hβ _) (G_nonneg (hβ.trans hbg) _))

theorem J_tested_summable (hβ : 0 ≤ β) (hs : Summable (G β))
    {C : ℝ} (hφ : ∀ v, |φ v| ≤ C) (e : Site) :
    Summable (tested (J β) φ e) :=
  tested_summable (J_nonneg hβ) (J_majorant hβ le_rfl)
    (majorant_bounded (G_nonneg hβ) hs hφ) e

theorem J_one_summable (hβ : 0 ≤ β) (hs : Summable (G β)) (e : Site) :
    Summable (tested (J β) (fun _ => 1) e) :=
  J_tested_summable hβ hs (fun _ => le_rfl) e

theorem J_testMass_nonneg (hβ : 0 ≤ β) (e : Site) :
    0 ≤ testMass (J β) (fun _ => 1) e :=
  tsum_nonneg fun _ => mul_nonneg zero_le_one (J_nonneg hβ _ _ _ _)

theorem chi_pos (hβ : 0 ≤ β) (hs : Summable (G β)) : 0 < chi β :=
  zero_lt_one.trans_le (chi_ge_one hβ hs)

theorem endpoint_den_pos (hβ : 0 ≤ β) (hs : Summable (G β)) :
    0 < 8 * (chi β)^2 := mul_pos (by norm_num) (pow_pos (chi_pos hβ hs) _)

theorem endpoint_den_mul (hβ : 0 ≤ β) (hs : Summable (G β)) (φ : Site → ℝ) :
    8 * (chi β)^2 * endpointAvg β φ = directions (testMass (J β) φ) :=
  mul_div_cancel₀ _ (endpoint_den_pos hβ hs).ne'

theorem q_nonneg (hβ : 0 ≤ β) : 0 ≤ q β :=
  div_nonneg (sum_nonneg fun _ _ =>
    add_nonneg (J_testMass_nonneg hβ _) (J_testMass_nonneg hβ _))
    (mul_nonneg (by norm_num) (sq_nonneg _))

theorem q_le_one (hβ : 0 ≤ β) (hs : Summable (G β)) : q β ≤ 1 := by
  apply (div_le_one (endpoint_den_pos hβ hs)).mpr
  rw [show 8 * (chi β)^2 = _ from (majorant_total (G_nonneg hβ) hs).symm]
  apply directions_mono
  intro e
  apply (J_one_summable hβ hs e).tsum_le_tsum _ (majorant_one (G_nonneg hβ) hs e)
  intro p
  simpa only [tested, one_mul] using J_majorant hβ le_rfl 0 p.1 e p.2

theorem J_testMass_bound (hβ : 0 ≤ β) (hs : Summable (G β))
    {C : ℝ} (hφ : ∀ v, |φ v| ≤ C) (e : Site) :
    |testMass (J β) φ e| ≤ C * testMass (J β) (fun _ => 1) e := by
  have ha : Summable (fun p => ‖tested (J β) φ e p‖) := by
    simpa only [Real.norm_eq_abs] using (J_tested_summable hβ hs hφ e).abs
  rw [testMass, ← Real.norm_eq_abs, testMass, ← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm ha).trans (ha.tsum_le_tsum ?_ ((J_one_summable hβ hs e).mul_left C))
  intro p
  simp only [tested, Real.norm_eq_abs, abs_mul, abs_of_nonneg (J_nonneg hβ _ _ _ _), one_mul]
  exact mul_le_mul_of_nonneg_right (hφ _) (J_nonneg hβ _ _ _ _)

/-- Absolute error under the subprobability law retains q. -/
theorem endpointAvg_bound (hβ : 0 ≤ β) (hs : Summable (G β))
    {C : ℝ} (hφ : ∀ v, |φ v| ≤ C) :
    |endpointAvg β φ| ≤ C * q β := by
  have h := J_testMass_bound hβ hs hφ
  unfold q endpointAvg directions
  rw [abs_div, abs_of_pos (endpoint_den_pos hβ hs), ← mul_div_assoc, mul_sum]
  apply div_le_div_of_nonneg_right _ (endpoint_den_pos hβ hs).le
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun i _ => ?_
  rw [mul_add]
  exact (abs_add_le _ _).trans (add_le_add (h _) (h _))


/-- A repeated terminal gives an exact two-point correlation defect. -/
theorem J_diagonal (hβ : 0 ≤ β) (x e : Site) :
    J β 0 x e e = G β x - G β e * G β (x-e) := by
  simp only [J, pair_self, add_zero, freeCorr_zero hβ, freeCorr_pair hβ, sub_zero,
    show e - x = -(x-e) by abel, G_neg hβ]
  ring

/-- Positivity of this defect prevents perfect nearest-neighbour
correlation when the full two-point function is summable. -/
theorem G_step_lt_one (hβ : 0 ≤ β) (hs : Summable (G β)) (i : Fin 4) :
    G β (step i) < 1 := by
  apply lt_of_le_of_ne (G_le_one hβ _)
  intro h
  have hinj : Function.Injective (fun n : ℕ => n • step i) := by
    intro n m he
    simpa [Pi.smul_apply, nsmul_eq_mul] using congrFun he i
  have heq (n : ℕ) : G β (n • step i) = 1 := by
    induction n with
    | zero => simpa using G_zero hβ
    | succ n ih =>
      rw [succ_nsmul]
      have h0 := J_nonneg hβ 0 (n • step i + step i) (step i) (step i)
      rw [J_diagonal hβ, add_sub_cancel_right, h, ih, one_mul] at h0
      exact le_antisymm (G_le_one hβ _) (sub_nonneg.mp h0)
  have hc : Summable (fun _ : ℕ => (1 : ℝ)) := (hs.comp_injective hinj).congr heq
  exact one_ne_zero ((summable_const_iff _).mp hc)

theorem J_step_mass_pos (hβ : 0 ≤ β) (hs : Summable (G β)) (i : Fin 4) :
    0 < testMass (J β) (fun _ => 1) (step i) := by
  refine (J_one_summable hβ hs _).tsum_pos
    (fun _ => mul_nonneg zero_le_one (J_nonneg hβ _ _ _ _)) (0, step i) ?_
  simp only [tested, one_mul, J_diagonal hβ, G_zero hβ, zero_sub, G_neg hβ]
  have hl := G_step_lt_one hβ hs i
  exact sub_pos.mpr ((mul_le_of_le_one_left (G_nonneg hβ _) hl.le).trans_lt hl)

/-- No angular symmetry or quantitative lower estimate is required to
divide by the disconnection probability at a summable temperature. -/
theorem q_pos (hβ : 0 ≤ β) (hs : Summable (G β)) : 0 < q β := by
  apply div_pos _ (endpoint_den_pos hβ hs)
  apply sum_pos' (fun _ _ =>
    add_nonneg (J_testMass_nonneg hβ _) (J_testMass_nonneg hβ _))
  exact ⟨0, mem_univ _, add_pos_of_pos_of_nonneg (J_step_mass_pos hβ hs _)
    (J_testMass_nonneg hβ _)⟩

theorem G_sq_summable (hβ : 0 ≤ β) (hs : Summable (G β)) :
    Summable (fun v => (G β v)^2) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun v => by rw [pow_two]; exact mul_le_of_le_one_left (G_nonneg hβ v) (G_le_one hβ v)) hs


end
end IsingLattice
