import Ising4D.formal.PricePoint

/-!
# The relative price at one retained mark

The comparison assumptions concern a marked first arm, a second
test with its actual random deletion, and a row on the earlier set.
The conclusion keeps the exact earlier local disconnection at radius d.
-/

namespace IsingCurrent.Price

noncomputable section

open Finset Ordered HitSquare ConnectedHit Simultaneous Detector
open scoped Classical

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
variable (G : Bonds E V) (J J₀ : E → ℝ)

theorem amount_unit (b : V) (k : V → ℝ) (hJ : ∀ e, 0 ≤ J e) (hk : ∀ y, 0 ≤ k y)
    (hm : amount G J k b ∅ ≤ 1) (S : Set V) :
    0 ≤ amount G J k b S ∧ amount G J k b S ≤ 1 :=
  ⟨amount_nonneg _ _ _ _ _ hJ hk,
    (row_antitone G J k b hJ hk (Set.empty_subset S)).trans hm⟩

theorem earlier_survives (a b : V) (h k : V → ℝ) (r : V → ℕ)
    (d s : ℕ) (hd : d ≤ s)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y) :
    integral (earlier G J a h (above G r s)) (amount G J k b) ≤
      localJ G J a b h k r d :=
  (earlier_amount G J a b h k r s).trans_le (survfactor G J a b h k r d s hd hJ hh hk)

/-- Part (i), fixed graph, fixed bond and fixed mark. The price p and
q can be chosen on an ambient full graph. -/
theorem retained_pair (a b v : V) (h k h₀ k₀ : V → ℝ) (r : V → ℕ)
    (d s : ℕ) (O : E → Prop) (L T : Set V)
    (hv : v ∈ T) (ho : ∀ e, incident G Tᶜ e → O e) (hd : d ≤ s)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y)
    (hJ₀ : ∀ e, 0 ≤ J₀ e) (hh₀ : ∀ x, 0 ≤ h₀ x) (hk₀ : ∀ y, 0 ≤ k₀ y)
    (hM : amount G J₀ k₀ b ∅ ≤ 1)
    {p q ε δ : ℝ} {ν : Set V → ℝ}
    (hp : legs G J a v h ≤ p) (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (hν : ∀ H, 0 ≤ ν H) (hν1 : (∑ H, ν H) ≤ 1)
    (hA : First (markedLaw G J a v h (above G r s) O)
      (earlier G J₀ a h₀ (above G r s)) ν p ε)
    (hB : Second (markedLaw G J a v h (above G r s) O)
      (laterLaw G J b v k (above G r s) O L) (amount G J₀ k₀ b) ν q δ) :
    pairAt G J a b h k L T v ≤
      p * q * (localJ G J₀ a b h₀ k₀ r d * pairInverse ν + (ε + δ)) := by
  apply (pairAt_local G J a b v h k (above G r s) O L T hv ho hJ hh hk).trans
  exact jointpriceI_factor hA hB (markedLaw_nonneg _ _ _ _ _ _ _ hJ hh)
    ((markedLaw_mass _ _ _ _ _ _ _).trans_le hp) hq hδ
    (amount_unit G J₀ b k₀ hJ₀ hk₀ hM) hν hν1
    (earlier_survives G J₀ a b h₀ k₀ r d s hd hJ₀ hh₀ hk₀)

/-- Part (ii) for the first ordered contribution. R comes from the
independent pair that determines the hole set. -/
theorem retained_side (a b v : V) (h k h₀ k₀ : V → ℝ) (r : V → ℕ)
    (d s : ℕ) (O : E → Prop) (P R : Set V)
    (hv : v ∈ R) (hP : R ⊆ P) (ha : r a ≤ s) (hd : d ≤ s)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y)
    (hJ₀ : ∀ e, 0 ≤ J₀ e) (hh₀ : ∀ x, 0 ≤ h₀ x) (hk₀ : ∀ y, 0 ≤ k₀ y)
    (hM : amount G J₀ k₀ b ∅ ≤ 1)
    {p ε δ : ℝ} {ν : Set V → ℝ}
    (hp : legs G J a v h ≤ p) (hδ : 0 ≤ δ) (hν : ∀ H, 0 ≤ ν H)
    (hA : First (markedLaw G J a v h (above G r s) O)
      (earlier G J₀ a h₀ (above G r s)) ν p ε)
    (he : ∀ S : Set V, S ⊆ {z | r z ≤ s} → amount G J k b S ≤ amount G J₀ k₀ b S + δ) :
    sideAt G J a b h k P v ≤
      p * (localJ G J₀ a b h₀ k₀ r d * singleInverse ν R + (ε + δ)) := by
  apply (sideAt_local G J a b v h k (above G r s) O P R hv hP hJ hh hk).trans
  exact jointpriceII_factor hA
    (payment_le G J a b v h k r s O ha hJ hk (amount G J₀ k₀ b) δ he)
    (markedLaw_nonneg _ _ _ _ _ _ _ hJ hh)
    ((markedLaw_mass _ _ _ _ _ _ _).trans_le hp) hδ
    (amount_unit G J₀ b k₀ hJ₀ hk₀ hM) hν
    (earlier_survives G J₀ a b h₀ k₀ r d s hd hJ₀ hh₀ hk₀) R

end
end IsingCurrent.Price
