import Ising4D.formal.OddTrail
import Ising4D.formal.HitExit
import Mathlib.Data.Fintype.Powerset

/-!
# Summing first visits before integrating a terminal

The first-visit mass at a mark is exactly the two-point function.
With a continuation test the residual graph can depend on the entire
inspection set. A uniform hit estimate is used on that graph before
the first-visit weights are added. The terminal weights stay fixed.
-/

namespace IsingCurrent.Trail

noncomputable section

open Finset CurrentSwitch
open scoped Classical

variable {E V : Type*} [Fintype E] [DecidableEq V] (G : Bonds E V) (J : E → ℝ)

theorem observe_expand {α : Type*} (A : Bits V) (F : Counts E → ℝ)
    (T : Finset α) (H : α → Counts E → ℝ)
    (hf : ∀ n, G.boundary n = A → F n = ∑ i ∈ T, H i n)
    {M : ℝ} (hb : ∀ i n, |H i n| ≤ M) :
    observe G J A F = ∑ i ∈ T, observe G J A (H i) := by
  have hs (i : α) (_ : i ∈ T) : Summable (fun n => W G J A n * H i n) :=
    summable_observe _ _ _ _ (hb i)
  simp only [observe_eq_tsum]
  rw [← Summable.tsum_finsetSum hs]
  refine tsum_congr fun n => ?_
  by_cases hn : G.boundary n = A
  · rw [hf n hn,mul_sum]
  · simp [W,mass,hn]

def firstMass (a u : V) (D : Finset E) : ℝ :=
  observe G J (pair a u) (fun n => if Prefix G n a u D then 1 else 0)

theorem firstMass_nonneg (a u : V) (D : Finset E) (hJ : ∀ e, 0 ≤ J e) :
    0 ≤ firstMass G J a u D := by
  unfold firstMass
  apply observe_nonneg _ _ _ hJ
  intro n
  split <;> simp

/-- All first prefixes have total mass G(a,u), without a separate
factor for skipped even edges. -/
theorem firstMass_sum (a u : V) :
    ∑ D, firstMass G J a u D = correlation G J (pair a u) := by
  rw [← observe_one]
  symm
  unfold firstMass
  refine observe_expand _ _ _ _ _ _ ?_ (M := 1) ?_
  · intro n hn
    obtain ⟨D,hD⟩ := prefix_source G n a u hn
    rw [sum_eq_single_of_mem D (mem_univ _)]
    · exact (if_pos hD).symm
    · exact fun T _ hT => if_neg (fun h => hT (prefix_unique h hD))
  · intro D n
    split <;> simp

/-- The continuation test is evaluated on what remains after the
first visit to u. If u is not visited the event fails. -/
def After (a u : V) (P : Counts E → Prop) (n : Counts E) : Prop :=
  ∃ D, Prefix G n a u D ∧ P (back D n)

theorem after_mass (hJ : ∀ e, 0 ≤ J e) (a u y : V) (P : Counts E → Prop) :
    observe G J (pair a y) (fun n => if After G a u P n then 1 else 0) =
      ∑ D, firstMass G J a u D * observe G (reduced D J) (pair u y)
        (fun n => if P n then 1 else 0) := by
  let F := fun n => if P n then (1:ℝ) else 0
  let H := fun D n => if Prefix G n a u D then F (back D n) else 0
  have hf (n) : |F n| ≤ 1 := by unfold F; split <;> simp
  have hh (D n) : |H D n| ≤ 1 := by unfold H F; split_ifs <;> simp
  refine (observe_expand G J _ _ univ H ?_ hh).trans ?_
  · intro n _
    by_cases h : After G a u P n
    · rw [if_pos h]
      obtain ⟨D,hD,hP⟩ := h
      rw [sum_eq_single_of_mem D (mem_univ _)]
      · simp [H,F,hD,hP]
      · exact fun T _ hT => if_neg (fun h' => hT (prefix_unique h' hD))
    · rw [if_neg h]
      symm
      apply sum_eq_zero
      intro D _
      by_cases hd : Prefix G n a u D
      · simp [H,F,hd,show ¬ P (back D n) from fun hp => h ⟨D,hd,hp⟩]
      · simp [H,hd]
  · exact sum_congr rfl fun D _ => prefix_switch G J hJ (prefix_certificate G a u D) y F hf

/-- After the terminal itself the remaining current is sourceless. -/
theorem after_source_bound (hJ : ∀ e, 0 ≤ J e) (a y : V) (P : Counts E → Prop)
    {M : ℝ} (hp : ∀ D, observe G (reduced D J) 0 (fun n => if P n then 1 else 0) ≤ M) :
    observe G J (pair a y) (fun n => if After G a y P n then 1 else 0) ≤
    correlation G J (pair a y) * M := by
  rw [after_mass G J hJ,pair_self,← firstMass_sum,sum_mul]
  exact sum_le_sum fun D _ => mul_le_mul_of_nonneg_left (hp D) (firstMass_nonneg G J _ _ _ hJ)

variable [Fintype V]

theorem after_source_terminal (hJ : ∀ e, 0 ≤ J e) (S : Set V) (a : V)
    (h : V → ℝ) (hh : ∀ y, 0 ≤ h y) (P : Counts E → Prop)
    {M : ℝ} (hp : ∀ D, observe G (reduced D J) 0 (fun n => if P n then 1 else 0) ≤ M) :
    terminalObserve G J S a h (fun y n => if After G a y P n then 1 else 0) ≤
      terminalRow G J S a h * M := by
  rw [terminalObserve_eq_sum,terminalRow_eq_sum,sum_mul]
  apply sum_le_sum
  intro y _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (after_source_bound G J hJ a y P hp)
    (terminalWeight_nonneg hh _ _ _)

/-- The old mask S is allowed to discard a terminal. After stopping,
dropping the mask in the upper bound preserves all its original weights. -/
theorem after_terminal_bound (hJ : ∀ e, 0 ≤ J e) (S : Set V) (a u : V)
    (h : V → ℝ) (hh : ∀ y, 0 ≤ h y) (P : Counts E → Prop)
    {M : ℝ} (hp : ∀ D, terminalObserve G (reduced D J) ∅ u h
      (fun _ n => if P n then 1 else 0) ≤ M) :
    terminalObserve G J S a h (fun _ n => if After G a u P n then 1 else 0) ≤
      correlation G J (pair a u) * M := by
  have hw (y : V) : terminalWeight h S a y ≤ terminalWeight h ∅ u y := by
    simpa [terminalWeight] using terminalWeight_antitone hh a y (Set.empty_subset S)
  simp only [terminalObserve_eq_sum,after_mass G J hJ,mul_sum] at hp ⊢
  rw [sum_comm,← firstMass_sum,sum_mul]
  refine sum_le_sum fun D _ => le_trans ?_ (mul_le_mul_of_nonneg_left (hp D)
    (firstMass_nonneg G J a u D hJ))
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (firstMass_nonneg G J _ _ _ hJ)
  apply mul_le_mul_of_nonneg_right (hw y)
  apply observe_nonneg _ _ _ (reduced_nonneg D J hJ)
  intro n
  split <;> simp
theorem after_hit_terminal (hJ : ∀ e, 0 ≤ J e) (S T : Set V) (a u : V)
    (h : V → ℝ) (hh : ∀ y, 0 ≤ h y)
    {M : ℝ} (hp : ∀ D, (∑ y, terminalWeight h ∅ u y * supplementedHit G (reduced D J) T u y) ≤ M) :
    terminalObserve G J S a h (fun _ n =>
      if After G a u (fun m => Touch G m (· ∈ T) u) n then 1 else 0) ≤
      correlation G J (pair a u) * M := by
  apply after_terminal_bound G J hJ S a u h hh
  intro D
  rw [terminalObserve_eq_sum]
  exact (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (singleHit_le_supplemented G (reduced D J) T u y (reduced_nonneg D J hJ))
    (terminalWeight_nonneg hh ∅ u y)).trans (hp D)

theorem after_arm_terminal (hJ : ∀ e, 0 ≤ J e) (S : Set V) (a : V)
    (h : V → ℝ) (hh : ∀ y, 0 ≤ h y) (r : V → ℕ) (C : Detector.Cut)
    (hr : Detector.Height G r) (hg : 4*C.m ≤ C.l) {M : ℝ}
    (hp : ∀ D, Detector.offCost G (reduced D J) r C a ≤ M) :
    terminalObserve G J S a h (fun y n =>
      if After G a y (fun m => (Detector.Arms G r C m).Nonempty) n then 1 else 0) ≤
      terminalRow G J S a h * M := by
  apply after_source_terminal G J hJ S a h hh
  intro D
  exact (Detector.arm_neutral G (reduced D J) r hr C hg a (reduced_nonneg D J hJ)).trans (hp D)

end
end IsingCurrent.Trail
