import Ising4D.formal.PinProduct
import Ising4D.formal.PinBudget
import Ising4D.formal.RatePins

/-!
# The singleton and constant terminal laws needed for the mixed product

The singleton retains its denominator at the origin. The finite-volume
threshold is uniform over every eligible site at the fixed temperature.
-/

namespace IsingLattice.Charges
noncomputable section
open IsingCurrent Price Detector Grid Filter Finset
open scoped Classical Topology

variable {β ξ ε : ℝ} {m M R N : ℕ}

def productAt (β : ℝ) (S : Finset Site) (z : S) (h : S → ℝ) (m M : ℕ) (ε : ℝ) : Prop :=
  RowProduct (inside (spinGraph S) (spinRadius S) m) (outside (spinGraph S) (spinRadius S) M)
    (test (spinGraph S) (fun _ => β) z h)
    (test (spinGraph S) (fun _ => β) z (palmWeight S β))
    (test (spinGraph S) (fun _ => β) z h) ε

theorem product_uniform (hβ : 0 ≤ β) {h : Site → ℝ} (q : Comparison β 0 h m m M ε) :
    ∀ᶠ S : Finset Site in atTop, ∀ z : S, z.val = 0 →
      productAt β S z (fun y => h y.val) m M ε := by
  filter_upwards [q] with S hS z hz F H hF hH bf bh
  let G := spinGraph S
  let J := fun _ : bonds S => β
  have ht : TwoEnds S 0 m M β J J J ∅ ∅ :=
    ⟨⟨fun _ => hβ,le_rfl,le_rfl,le_rfl,le_rfl,fun _ _ => rfl,fun _ _ => rfl,
      Set.empty_subset _,Set.empty_subset _⟩,fun _ _ => rfl,fun _ _ => rfl⟩
  have hi (e) (he : inside G (spinRadius S) m e) : insideCut S 0 m e := by
    simpa only [insideCut,radiusAt,sub_zero] using not_lt.mp (not_or.mp he).1
  have ho (e) (he : outside G (spinRadius S) M e) : outsideCut S 0 M e := by
    simpa only [outsideCut,radiusAt,sub_zero] using not_lt.mp (not_or.mp he).1
  have hp : PairObserves (insideCut S 0 m) (outsideCut S 0 M)
      (fun r l => F r * H l) :=
    fun r l r' l' hr hl => congrArg₂ (· * ·)
      (hF r r' (fun e he => hr _ (hi e he))) (hH l l' (fun e he => hl _ (ho e he)))
  have h₀ : radiusAt S 0 z ≤ m := by simp [radiusAt,hz]
  have hq := hS _ _ _ _ _ ht z z h₀ h₀
    1 (fun _ r l => F r * H l) (fun _ => hp) zero_le_one (fun _ r l => by
      rw [abs_mul]
      exact mul_le_one₀ (bf.abs _) (abs_nonneg _) (bh.abs _))
  have he (w : S → ℝ) (f : Counts (bonds S) → ℝ) :
      terminalObserve (spinGraph S) J ∅ z w (fun _ n => f n) = test (spinGraph S) J z w f := by
    rw [← test_terminal]
    rw [show terminalWeight w ∅ z = w by funext _; simp [terminalWeight]]
  simp only [Set.union_empty,one_mul,he] at hq
  have hpalm : palmWeight S β = fun _ => (chi β)⁻¹ := by funext _; simp [palmWeight,one_div]
  rw [hpalm]
  simp only [test_scale] at hq
  have hel (c) : test (spinGraph S) J z (fun _ => (chi β)⁻¹) (fun n => F n * c) =
      test (spinGraph S) J z (fun _ => (chi β)⁻¹) F * c := by
    rw [show (fun n => F n * c) = (fun n => c * F n) from funext fun _ => mul_comm _ _,
      test_scale,mul_comm c]
  rw [hel] at hq
  exact hq

theorem products_available (hβ : 0 ≤ β)
    (h : PinProducts β m M ε ξ) (q : Comparison β 0 (fun _ => (chi β)⁻¹) m m M ε)
    (hR : M ≤ R) (N : ℕ) :
    ∀ᶠ S : Finset Site in atTop, ∀ z a : S, z.val = 0 → eligible β ξ R N a.val →
      productAt β S z (atPin β z a) m M ε ∧ productAt β S z (palmWeight S β) m M ε := by
  have hp : ∀ᶠ S : Finset Site in atTop, ∀ y ∈ box N, eligible β ξ R N y →
      ∀ z : S, z.val = 0 → productAt β S z (fun v => fixedWeight β 0 y v.val) m M ε := by
    apply (eventually_all_finset (box N)).mpr
    intro y hy
    by_cases hx : eligible β ξ R N y
    · have hv : M ≤ maxRadius y := hR.trans (lt_of_not_ge (fun hh =>
        (mem_sdiff.mp hx.1).2 (maxRadius_le.mp hh))).le
      have hx' := h 0 y (by rwa [sub_zero]) (by rw [sub_zero]; exact hx.2)
      exact (product_uniform hβ hx').mono fun _ hh _ => hh
    · exact Eventually.of_forall fun _ hx' => (hx hx').elim
  filter_upwards [hp,product_uniform hβ q] with S h₁ h₂ z a hz hx
  have he : atPin β z a = fun v : S => fixedWeight β 0 a.val v.val := by
    funext y
    simp [atPin,pin,fixedWeight,hz,Subtype.val_inj]
  have hstar : palmWeight S β = fun _ => (chi β)⁻¹ := by funext _; simp [palmWeight,one_div]
  rw [he,hstar]
  exact ⟨h₁ a.val (mem_sdiff.mp hx.1).1 hx z hz,h₂ z hz⟩

end
end IsingLattice.Charges
