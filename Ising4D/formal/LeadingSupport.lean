import Ising4D.formal.LeadingScore
import Ising4D.formal.PinTrim

/-!
# Domination and support of the leading remote score

The local reciprocal contributes at most one, including the mass
of the auxiliary local law. Agreement on the exterior determines
both the indicator and the full restricted intersection.
-/

namespace IsingLattice.Charges.Removal

open IsingCurrent Price Ordered Finset HitSquare Simultaneous ConnectedHit
open scoped Classical
noncomputable section

variable {S : Finset Site} {γ : ℝ}

theorem markRef_single_le (hγ : 0 ≤ γ) (hs : Summable (G γ))
    (v : S) (m : ℕ) (L : Set S) :
    singleInverse (markRef S γ v m) L ≤ 1 := by
  have hmass := palm_row_le S hγ hs v
  have hp : 0 ≤ amount (spinGraph S) (fun _ => γ) (palmWeight S γ) v ∅ :=
    amount_nonneg _ _ _ _ _ (fun _ => hγ) (weight_nonneg_palm hγ hs)
  calc
    _ ≤ ∑ H, markRef S γ v m H := sum_le_sum fun H _ =>
      mul_le_of_le_one_right (Price.remote_nonneg _ _ _ _ _ _ (fun _ => hγ)
        (weight_nonneg_palm hγ hs) (weight_nonneg_palm hγ hs) H) (price_bounds H L).2
    _ ≤ 1 := by
      rw [markRef,remote_mass]
      exact (mul_le_of_le_one_right hp hmass).trans hmass

theorem leading_le (hγ : 0 ≤ γ) (hs : Summable (G γ))
    (y : Site) (m : ℕ) (V : Finset S) (P : Set S) :
    leading γ y m V P ≤ HitSquare.score (fun v : S => pinKernel γ y v.val) P := by
  have hn (v : S) : 0 ≤ pinKernel γ y v.val := pinKernel_nonneg hγ _ _
  calc
    _ ≤ ∑ v ∈ V, pinKernel γ y v.val * HitSquare.seen P v := by
      refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hn v)
      unfold HitSquare.seen
      split
      · exact markRef_single_le hγ hs v m _
      · exact le_rfl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun v _ _ => mul_nonneg (hn v) (by unfold HitSquare.seen; split <;> norm_num))

theorem leading_congr (γ : ℝ) (y : Site) {m l r : ℕ} (V : Finset S)
    (hg : l + m ≤ r) (hv : ∀ v ∈ V, r < maxRadius v.val) (P Q : Set S)
    (he : ∀ v : S, l < maxRadius v.val → (v ∈ P ↔ v ∈ Q)) :
    leading γ y m V P = leading γ y m V Q := by
  apply sum_congr rfl
  intro v hv'
  have hv₀ := hv v hv'
  have hw : P ∩ hitRegion S v.val m = Q ∩ hitRegion S v.val m := by
    ext w
    by_cases ha : w ∈ hitRegion S v.val m
    · have ht := maxRadius_triangle 0 w.val v.val
      rw [sub_zero,sub_zero,← neg_sub w.val v.val,maxRadius_neg] at ht
      change maxRadius (w.val - v.val) ≤ m at ha
      exact and_congr (he w (by omega)) Iff.rfl
    · simp [ha]
  simp only [he v (by omega),hw]

end
end IsingLattice.Charges.Removal
