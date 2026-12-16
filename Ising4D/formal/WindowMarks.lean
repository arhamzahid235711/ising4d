import Ising4D.formal.AnnulusRate
import Ising4D.formal.BandSpin
import Ising4D.formal.SlidingInfrared

/-!
# Normalised marks on a translated lattice box

The finite site set contains the whole mark window. Its denominator
therefore uses the same unrestricted spin sum at every larger volume.
Moving to a new root changes only the spin argument.
-/

namespace IsingLattice

noncomputable section

open Finset Real Filter PalmEstimate
open scoped Classical

def ContainsTranslated (S : Finset Site) (o : Site) (R : ℕ) : Prop :=
  ∀ y ∈ box R, y+o ∈ S

def windowSites (S : Finset Site) (o : Site) (r R : ℕ) : Finset S :=
  univ.filter fun z => r < radiusAt S o z ∧ radiusAt S o z ≤ R

variable {S : Finset Site} {o : Site} {r R : ℕ} {γ C c : ℝ}

theorem ContainsTranslated.eventually (o : Site) (R : ℕ) :
    ∀ᶠ S in atTop, ContainsTranslated S o R := by
  filter_upwards [eventually_ge_atTop ((box R).image (fun x => x+o))] with S hS y hy
  exact hS (mem_image.mpr ⟨y,hy,rfl⟩)

theorem ContainsTranslated.restrict (hS : ContainsTranslated S o R) (hr : r ≤ R) :
    ContainsTranslated S o r := fun _ hy => hS _ (box_mono hr hy)

theorem windowSites_mem {z : S} :
    z ∈ windowSites S o r R ↔ r < radiusAt S o z ∧ radiusAt S o z ≤ R := by
  simp only [windowSites,mem_filter,mem_univ,true_and]

theorem windowSites_sum (hS : ContainsTranslated S o R) (r : ℕ) (f : Site → ℝ) :
    ∑ z ∈ windowSites S o r R, f (z.val-o) = ∑ x ∈ box R \ box r, f x := by
  apply sum_bij (fun z _ => z.val-o)
  · intro z hz
    obtain ⟨hl,hu⟩ := windowSites_mem.mp hz
    exact mem_sdiff.mpr ⟨maxRadius_le.mp hu,fun h => not_le.mpr hl (maxRadius_le.mpr h)⟩
  · intro z _ y _ he
    exact Subtype.ext (sub_left_inj.mp he)
  · intro x hx
    obtain ⟨hu,hl⟩ := mem_sdiff.mp hx
    refine ⟨⟨x+o,hS x hu⟩,?_,add_sub_cancel_right _ _⟩
    rw [windowSites_mem]
    simp only [radiusAt,add_sub_cancel_right]
    exact ⟨lt_of_not_ge (mt maxRadius_le.mp hl),maxRadius_le.mpr hu⟩
  · intro _ _
    rfl

theorem SpinWindow.normalized (u : SpinWindow γ C c r R)
    (hS : ContainsTranslated S o R) :
    ∑ z ∈ windowSites S o r R, (bandMass γ r R)⁻¹ * G γ (z.val-o) = 1 := by
  have hm : ∑ x ∈ box R \ box r, G γ x = bandMass γ r R :=
    eq_sub_iff_add_eq.mpr (sum_sdiff (box_mono u.order))
  rw [← mul_sum,windowSites_sum hS r (G γ),hm,inv_mul_cancel₀ u.mass_pos.ne']

theorem SpinWindow.total_weight (u : SpinWindow γ C c r R)
    (hS : ContainsTranslated S o R) :
    ∑ _ ∈ windowSites S o r R, (bandMass γ r R)⁻¹ ≤
      32 / c * (1+(R:ℝ))^2 * log (2+(R:ℝ)) := by
  have hs := windowSites_sum hS r (fun _ => (bandMass γ r R)⁻¹)
  rw [hs,sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset))
    (inv_nonneg.mpr u.mass_pos.le)).trans u.weight_le

theorem SpinWindow.shifted (u : SpinWindow γ C c r R)
    (hc : γ ≤ betaC) (x : S) (hx : radiusAt S o x ≤ R) :
    ∑ z ∈ windowSites S o r R, (bandMass γ r R)⁻¹ * G γ (z.val-x.val) ≤
      8 * Sliding.constant := by
  let e : S ↪ Site := ⟨fun z => z.val-x.val,fun _ _ he => Subtype.ext (sub_left_inj.mp he)⟩
  have he : (windowSites S o r R).map e ⊆ box (2*R) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
    apply maxRadius_le.mp
    apply (maxRadius_triangle x.val o z.val).trans
    rw [maxRadius_symm o x.val,two_mul]
    exact Nat.add_le_add hx (windowSites_mem.mp hz).2
  have hs := sum_le_sum_of_subset_of_nonneg (f := G γ) he
    (fun _ _ _ => G_nonneg u.nonneg _)
  rw [sum_map] at hs
  have hu := u.slide (Sliding.actual u.nonneg hc) Sliding.constant_pos.le 2 (by decide)
  norm_num at hu
  rw [← mul_sum,inv_mul_le_iff₀ u.mass_pos,mul_comm (bandMass γ r R)]
  exact hs.trans hu

end
end IsingLattice
