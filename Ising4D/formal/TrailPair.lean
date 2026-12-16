import Ising4D.formal.PairCover
import Ising4D.formal.TrailCover
import Ising4D.formal.Remote

/-!
# Two terminal rows with a common starting site

The first two costs are single-colour missed connections, each times
the mass of the other row. The neutral error also carries both masses.
The strengths may differ and the masks are applied before identifying
a pair of equal labels with the empty source.
-/

namespace IsingCurrent.Trail

noncomputable section

open Detector Finset
open scoped Classical

variable {E V : Type*} [Fintype E] [DecidableEq V]
variable (G : Bonds E V) (J K : E → ℝ)

theorem pair_miss_fixed (a x y : V) (r : V → ℕ) (C : Cut) {δ : ℝ}
    (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e) (hr : Height G r)
    (he : pairW G J K (pair a x) (pair a y)
        (eventTest (fun n m => ¬Clear G r C a a n m)) ≤
      correlation G J (pair a x) * correlation G K (pair a y) * δ) :
    pairW G J K (pair a x) (pair a y)
        (eventTest (fun n m => Miss G (n+m) a r C.l C.R)) ≤
      observe G J (pair a x) (fun n => if Miss G n a r C.M C.R then 1 else 0) *
        correlation G K (pair a y) +
      correlation G J (pair a x) *
        observe G K (pair a y) (fun n => if Miss G n a r C.M C.R then 1 else 0) +
      correlation G J (pair a x) * correlation G K (pair a y) * δ := by
  let f (n : Counts E) : ℝ := if Miss G n a r C.M C.R then 1 else 0
  have hf (n) : |f n| ≤ 1 := by unfold f; split <;> simp
  have h₁ := pairW_first_test G J K (pair a x) (pair a y) f hf
  have h₂ : pairW G J K (pair a x) (pair a y) (fun _ m => f m) =
      correlation G J (pair a x) * observe G K (pair a y) f := by
    rw [pairW_comm, pairW_first_test _ _ _ _ _ _ hf, mul_comm]
  have h₃ (n m) : |f n + f m| ≤ 1+1 :=
    (abs_add_le _ _).trans (add_le_add (hf n) (hf m))
  apply le_trans _ (add_le_add (add_le_add h₁.le h₂.le) he)
  rw [← pairW_add _ _ _ _ _ _ _ (fun n _ => hf n) (fun _ m => hf m),
      ← pairW_add _ _ _ _ _ _ _ h₃ (eventTest_bound _)]
  refine pairW_mono _ _ _ _ _ hJ hK (eventTest_bound _) (R := 1+1+1) ?_ ?_
  · exact fun n m => (abs_add_le _ _).trans (add_le_add (h₃ n m) (eventTest_bound _ n m))
  · intro n m _ _
    have h := pair_cover G r hr C a n m
    unfold f eventTest
    split_ifs <;> norm_num
    tauto

variable [Fintype V]

def pairMissMass (X Y : Set V) (a : V) (h k : V → ℝ) (r : V → ℕ) (M N : ℕ) : ℝ :=
  ∑ x, ∑ y, terminalWeight h X a x * terminalWeight k Y a y *
    pairW G J K (pair a x) (pair a y) (eventTest (fun n m => Miss G (n+m) a r M N))

theorem pairMissMass_le (X Y : Set V) (a : V) (h k : V → ℝ)
    (r : V → ℕ) (M N : ℕ) (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e)
    (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y) :
    pairMissMass G J K X Y a h k r M N ≤ terminalRow G J X a h * terminalRow G K Y a k := by
  rw [terminalRow_eq_sum,terminalRow_eq_sum,sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [mul_mul_mul_comm (terminalWeight h X a x) (correlation G J (pair a x)),
    ← pairW_one]
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (terminalWeight_nonneg hh X a x) (terminalWeight_nonneg hk Y a y))
  refine pairW_mono _ _ _ _ _ hJ hK (eventTest_bound _) (R := 1) (by simp) ?_
  exact fun n m _ _ => (le_abs_self _).trans (eventTest_bound _ n m)

theorem pair_miss_price (X Y : Set V) (a : V) (h k : V → ℝ)
    (r : V → ℕ) (C : Cut) {δ : ℝ}
    (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e)
    (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y) (hr : Height G r)
    (he : ∀ x y, pairW G J K (pair a x) (pair a y)
        (eventTest (fun n m => ¬Clear G r C a a n m)) ≤
      correlation G J (pair a x) * correlation G K (pair a y) * δ) :
    pairMissMass G J K X Y a h k r C.l C.R ≤
      missMass G J X a h r C.M C.R * terminalRow G K Y a k +
      terminalRow G J X a h * missMass G K Y a k r C.M C.R +
      terminalRow G J X a h * terminalRow G K Y a k * δ := by
  simp only [missMass, terminalObserve_eq_sum, terminalRow_eq_sum, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  simp only [mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  exact (mul_le_mul_of_nonneg_left (pair_miss_fixed G J K a x y r C hJ hK hr (he x y))
    (mul_nonneg (terminalWeight_nonneg hh X a x)
      (terminalWeight_nonneg hk Y a y))).trans_eq (by ring)

theorem pair_miss_capped (X Y : Set V) (a : V) (h k : V → ℝ)
    (r : V → ℕ) (C : Cut) {δ d F H : ℝ}
    (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e)
    (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y) (hr : Height G r)
    (he : ∀ x y, pairW G J K (pair a x) (pair a y)
        (eventTest (fun n m => ¬Clear G r C a a n m)) ≤
      correlation G J (pair a x) * correlation G K (pair a y) * δ)
    (hδ : 0 ≤ δ) (hd : 0 ≤ d)
    (hF : terminalRow G J X a h ≤ F) (hH : terminalRow G K Y a k ≤ H)
    (hp : missMass G J X a h r C.M C.R ≤ F*d)
    (hq : missMass G K Y a k r C.M C.R ≤ H*d) :
    pairMissMass G J K X Y a h k r C.l C.R ≤ F * H * (2*d + δ) := by
  have hf := terminalRow_nonneg G J X a h hJ hh
  have hg := terminalRow_nonneg G K Y a k hK hk
  have h₁ := hf.trans hF
  have h₂ := hg.trans hH
  apply (pair_miss_price G J K X Y a h k r C hJ hK hh hk hr he).trans
  exact (add_le_add (add_le_add (mul_le_mul hp hH hg (mul_nonneg h₁ hd))
    ((mul_le_mul_of_nonneg_left hq hf).trans
      (mul_le_mul_of_nonneg_right hF (mul_nonneg h₂ hd))))
    (mul_le_mul_of_nonneg_right (mul_le_mul hF hH hg h₁) hδ)).trans_eq (by ring)

end
end IsingCurrent.Trail
