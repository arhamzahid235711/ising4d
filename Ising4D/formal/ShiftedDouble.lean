import Ising4D.formal.ShiftedReject

/-!
# Scalar rejection for two displaced poles

The mutual separation condition is used only when a later mark
is close to one of the earlier poles. The estimate is uniform over
arbitrary finite summation sets outside the inner box.
-/

namespace IsingLattice.Charges

noncomputable section

open Filter Narrow PalmEstimate Thermal Thermal.Physical Shifted Finset
open scoped Classical Topology

theorem shifted_double :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s → ∀ x y a b : Site,
      eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) x →
      eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) y →
      radius 350 t ≤ maxRadius (x-y) → l1 a ≤ 1 → l1 b ≤ 1 →
      ∀ H : Finset Site, (∀ v ∈ H, radius 400 t < maxRadius v) →
      (∑ v ∈ H, if shiftedGood (betaC-s) (1/T t^80) x y a b (radius 405 t) (farRadius s ^ 2) v
        then 0 else G (betaC-s) (v-a) * G (betaC-s) (v-b) *
          (G (betaC-s) (v-x) / G (betaC-s) x) * (G (betaC-s) (v-y) / G (betaC-s) y)) ≤
          1/T t^11 := by
  filter_upwards [Shifted.scale] with t ht s hs x y a b hx hy hxy ha hb H hH
  have h := ht s hs
  have hyx : radius 350 t ≤ maxRadius (y-x) := by rwa [maxRadius_symm y x]
  refine le_trans (le_of_eq ?_) (reject h (displaced h ha hx) (displaced h hb hy) H hH
    (fun _ _ => separate h hxy) (fun _ _ => separate h hyx)
    (shiftedGood (betaC-s) (1/T t^80) x y a b (radius 405 t) (farRadius s ^ 2))
    (fun _ h₁ h₂ => ⟨h₁.1,h₂.1,h₁.2,h₂.2⟩))
  refine sum_congr rfl fun v _ => ?_
  unfold weighted
  split <;> ring

end
end IsingLattice.Charges
