import Ising4D.formal.PriceEstimate

/-!
# Summing retained and exceptional marks

The raw cost is paid on each exception. For the ordered price the
earlier mass still multiplies the *whole* tested sum. The error is
also summed only over marks belonging to the prescribed set.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent Price Detector ConnectedHit Finset
open scoped Classical

variable {S : Finset Site} {β γ B C ε δ Z : ℝ} {s M m N R d : ℕ}
variable {j k : bonds S → ℝ} {a b : S} {h h₀ l l₀ : S → ℝ} {L T : Set S}

theorem MarkScale.price_nonneg (g : MarkScale β γ B C s M m N R) (hε : 0 ≤ ε) :
    0 ≤ priceError B C ε s M m N R :=
  add_nonneg (g.first_nonneg hε) (g.later_nonneg hε)

def pairLeg (γ : ℝ) (a b v : Site) : ℝ := G γ (v-a) * G γ (v-b)

theorem pairLeg_nonneg (hγ : 0 ≤ γ) (a b v : Site) : 0 ≤ pairLeg γ a b v :=
  mul_nonneg (G_nonneg hγ _) (G_nonneg hγ _)

theorem raw_pair (hγ : 0 ≤ γ) (hs : Summable (G γ))
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ γ)
    (hh : PalmRule S γ h) (hl : PalmRule S γ l) (a b v : S) (L T : Set S) :
    pairAt (spinGraph S) j a b h l L T v ≤ pairLeg γ a.val b.val v.val :=
  (pairAt_raw _ _ _ _ _ _ _ _ _ hj hh.nonneg hl.nonneg).trans
    (mul_le_mul (weighted_legs hγ hs j hj hub _ _ _ hh.le)
      (weighted_legs hγ hs j hj hub _ _ _ hl.le)
      (legs_nonneg _ _ _ _ _ hj hl.nonneg) (G_nonneg hγ _))

theorem raw_side (hγ : 0 ≤ γ) (hs : Summable (G γ))
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ γ)
    (hh : PalmRule S γ h) (hl : PalmRule S γ l) (a b v : S) (P : Set S) :
    sideAt (spinGraph S) j a b h l P v ≤ G γ (v.val-a.val) :=
  (sideAt_raw _ _ _ _ _ _ _ _ hj hh.nonneg hl.nonneg).trans
    ((mul_le_of_le_one_right (legs_nonneg _ _ _ _ _ hj hh.nonneg)
      (weight_cap_palm hγ hs j hj hub b _ hl.le)).trans (weighted_legs hγ hs j hj hub a v _ hh.le))

/-- Finite-graph part (i) of the price, for both weighted arms. -/
theorem MarkScale.between (g : MarkScale β γ B C s M m N R)
    (hs : Summable (G γ)) (hε : 0 ≤ ε) (hZ : 0 ≤ Z)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ γ) (hk : ∀ e, 0 ≤ k e)
    (hh : PalmRule S γ h) (hl : PalmRule S γ l) (hh₀ : PalmRule S γ h₀) (hl₀ : PalmRule S γ l₀)
    (ha : spinRadius S a ≤ s) (hd : d ≤ s) (hL : {x | spinRadius S x ≤ s} ⊆ L)
    (V : Set S)
    (hp : ∀ v ∈ T, v ∈ V → PairInputs S γ s M m N R j k a b v h₀ l₀ L T ε)
    (hi : ∀ v ∈ T, v ∈ V → pairInverse (markRef S γ v m) ≤ Z) :
    Price.between (spinGraph S) j a b h l L T ≤
      (∑ v ∈ T.toFinset, pairLeg γ a.val b.val v.val) *
        (localJ (spinGraph S) k a b h₀ l₀ (spinRadius S) d * Z + priceError B C ε s M m N R) +
      ∑ v ∈ T.toFinset, if v ∈ V then 0 else pairLeg γ a.val b.val v.val := by
  have hJ := localJ_nonneg (spinGraph S) k a b h₀ l₀ (spinRadius S) d hk hh₀.nonneg hl₀.nonneg
  rw [between_eq_sum,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun v hv => ?_
  have hw := pairLeg_nonneg g.lower a.val b.val v.val
  by_cases hV : v ∈ V
  · rw [if_pos hV,add_zero]
    have hf := Set.mem_toFinset.mp hv
    exact (g.pair hs hε hh hl hh₀ hl₀ ha hd hL (hp v hf hV)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (hi v hf hV) hJ)
        le_rfl) hw)
  · rw [if_neg hV]
    exact le_add_of_nonneg_of_le (mul_nonneg hw (add_nonneg (mul_nonneg hJ hZ) (g.price_nonneg hε)))
      (raw_pair g.lower hs hj hub hh hl a b v L T)

/-- Equation (remoterow) before averaging over the set of holes.
Q v must be the locally read subset containing v. -/
def remoteRow (S : Finset Site) (γ : ℝ) (a : S) (m : ℕ) (P V : Set S)
    (Q : S → Set S) : ℝ :=
  ∑ v ∈ P.toFinset, if v ∈ V then G γ (v.val-a.val) *
    singleInverse (markRef S γ v m) (Q v) else 0

theorem MarkScale.ordered (g : MarkScale β γ B C s M m N R)
    (hs : Summable (G γ)) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ γ)
    (hh : PalmRule S γ h) (hl : PalmRule S γ l) (hh₀ : PalmRule S γ h₀) (hl₀ : PalmRule S γ l₀)
    (ha : spinRadius S a ≤ s) (hd : d ≤ s)
    (P V : Set S) (Q : S → Set S)
    (hp : ∀ v ∈ P, v ∈ V → MarkSite S γ M N R j k v ∧ ReverseAt S γ a v m ε ∧
      EarlierProduct S γ s m k a v h₀ ε ∧ v ∈ Q v ∧ Q v ⊆ P)
    (he : ∀ A : Set S, A ⊆ {x | spinRadius S x ≤ s} →
      amount (spinGraph S) j l b A ≤ amount (spinGraph S) k l₀ b A + δ) :
    sideLoss (spinGraph S) j a b h l P ≤
      localJ (spinGraph S) k a b h₀ l₀ (spinRadius S) d * remoteRow S γ a m P V Q +
      (∑ v ∈ P.toFinset, G γ (v.val-a.val)) * (firstBound B C ε s M m N R + δ) +
      ∑ v ∈ P.toFinset, if v ∈ V then 0 else G γ (v.val-a.val) := by
  rw [sideLoss_eq_sum,remoteRow,mul_sum,sum_mul,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun v hv => ?_
  by_cases hV : v ∈ V
  · rw [if_pos hV,if_pos hV,add_zero,mul_left_comm,← mul_add]
    obtain ⟨q,z,hp',hQ,hQ'⟩ := hp v (Set.mem_toFinset.mp hv) hV
    exact g.side hs hε hδ hh hl hh₀ hl₀ ha hd q z hp' P (Q v) hQ hQ' he
  · rw [if_neg hV,if_neg hV,mul_zero,zero_add]
    exact le_add_of_nonneg_of_le (mul_nonneg (G_nonneg g.lower _) (add_nonneg
      (g.first_nonneg hε) hδ)) (raw_side g.lower hs hj hub hh hl a b v P)

end
end IsingLattice
