import Ising4D.formal.PinIdentity
import Ising4D.formal.ThreeVisit

/-!
# Two visits under the pinned current pair

The full normalising factor is restored first. Switching a visit
to the origin identifies the resulting numerator with a three-visit
event on a supplemented pair. The weighted far terminal can then
be summed off the end of each of six paths.
-/

namespace IsingLattice.Charges
noncomputable section

open IsingCurrent Price ConnectedHit Finset Ordered
open scoped Classical

variable {S : Finset Site} {β : ℝ} {a z : S}

def pinBoth (β : ℝ) (z a v w : S) :=
  integral (pinVisit β z a) (fun P => if v ∈ P ∧ w ∈ P then 1 else 0)

def pinChain (β : ℝ) (x i j k : Site) :=
  G β (i-x) * G β (j-i) * G β (k-j)

theorem pinBoth_eq (hβ : 0 ≤ β) (ha : G β (a.val-z.val) ≠ 0) (v w : S) :
    G β (a.val-z.val) * pinBoth β z a v w =
      ∑ y : S, (chi β)⁻¹ * threeVisit (spinGraph S) (fun _ => β) a y z v w := by
  rw [← neg_sub z.val a.val,G_neg hβ,pinBoth,integral,mul_sum]
  simp_rw [← mul_assoc,pinVisit_eq hβ ha,← current_marked_cluster,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [threeVisit,mul_sum]
  exact sum_congr rfl fun P _ => by
    by_cases hz : z ∈ P <;> by_cases hv : v ∈ P <;> by_cases hw : w ∈ P <;>
      simp [hz,hv,hw]

theorem pinChain_end (hβ : 0 ≤ β) (hs : Summable (G β)) (x i j k : S) :
    (∑ y : S, (chi β)⁻¹ * threePath (spinGraph S) (fun _ => β) x y i j k) ≤
      pinChain β x.val i.val j.val k.val := by
  let f (a b : S) := correlation (spinGraph S) (fun _ => β) (pair a b)
  have h₀ (u v : S) : 0 ≤ f u v := correlation_nonneg _ _ _ (fun _ => hβ)
  have h₁ (u v : S) : f u v ≤ G β (v.val-u.val) :=
    spin_corr_le S _ β (fun _ => hβ) hβ (fun _ => le_rfl) _ _
  have he : ∑ y : S, (chi β)⁻¹ * f k y ≤ 1 := by
    simpa only [amount,row,remaining_empty,palmWeight,one_div,f] using palm_row_le S hβ hs k
  calc
    _ = f x i * f i j * f j k * ∑ y : S, (chi β)⁻¹ * f k y := by
      rw [mul_sum]
      exact sum_congr rfl fun y _ => mul_left_comm _ _ _
    _ ≤ f x i * f i j * f j k := mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg (h₀ _ _) (h₀ _ _)) (h₀ _ _)) he
    _ ≤ _ := mul_le_mul (mul_le_mul (h₁ _ _) (h₁ _ _) (h₀ _ _) (G_nonneg hβ _))
      (h₁ _ _) (h₀ _ _) (mul_nonneg (G_nonneg hβ _) (G_nonneg hβ _))

theorem pinBoth_six (hβ : 0 ≤ β) (hs : Summable (G β)) (ha : G β (a.val-z.val) ≠ 0)
    (v w : S) :
    G β (a.val-z.val) * pinBoth β z a v w ≤
      (pinChain β a.val z.val v.val w.val + pinChain β a.val v.val z.val w.val +
       pinChain β a.val v.val w.val z.val) +
      (pinChain β a.val z.val w.val v.val + pinChain β a.val w.val z.val v.val +
       pinChain β a.val w.val v.val z.val) := by
  rw [pinBoth_eq hβ ha]
  have hh := inv_nonneg.mpr (zero_le_one.trans (chi_ge_one hβ hs))
  refine (sum_le_sum (s := univ) (fun y _ => mul_le_mul_of_nonneg_left
    (three_visit_upper (spinGraph S) (fun _ => β) a y z v w (fun _ => hβ)) hh)).trans ?_
  simp only [mul_add,sum_add_distrib]
  linarith only [pinChain_end hβ hs a z v w,pinChain_end hβ hs a z w v,
    pinChain_end hβ hs a v z w,pinChain_end hβ hs a v w z,
    pinChain_end hβ hs a w z v,pinChain_end hβ hs a w v z]

end
end IsingLattice.Charges
