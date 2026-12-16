import Ising4D.formal.ShiftedReject

/-!
# Scalar rejection for one displaced pole

This is the raw spin product in the upper estimate for the
one-pole local price. The additional ordinary term in a size bound
can be treated independently. No random deletion is used here.
-/

namespace IsingLattice.Charges

noncomputable section

open Filter Narrow PalmEstimate Thermal Thermal.Physical Shifted Finset
open scoped Classical Topology

theorem shifted_single :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s → ∀ x a b : Site,
      eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) x →
      l1 a ≤ 1 → l1 b ≤ 1 → ∀ H : Finset Site, (∀ v ∈ H, radius 400 t < maxRadius v) →
      (∑ v ∈ H, if shiftedGood (betaC-s) (1/T t^80) x x a b (radius 405 t) (farRadius s ^ 2) v
        then 0 else G (betaC-s) (v-a) * G (betaC-s) (v-b) *
          (G (betaC-s) (v-x) / G (betaC-s) x)) ≤ 1/T t^11 := by
  filter_upwards [Shifted.scale] with t ht s hs x a b hx ha hb H hH
  have h := ht s hs
  refine le_trans (le_of_eq ?_) (reject h (displaced h ha hx) (ordinary h hb) H hH
    (fun _ hv _ => (small_origin h hb (hH _ hv)).le) (fun _ hv hn =>
      ((not_le.mpr ((gap_order h).trans_lt (small_origin h hb (hH _ hv)))) (maxRadius_le.mpr hn)).elim)
    (shiftedGood (betaC-s) (1/T t^80) x x a b (radius 405 t) (farRadius s ^ 2))
    (fun _ h₁ h₂ => ⟨h₁.1,h₂.1,h₁.2,h₁.2⟩))
  refine sum_congr rfl fun v _ => ?_
  unfold weighted
  split <;> ring

end
end IsingLattice.Charges
