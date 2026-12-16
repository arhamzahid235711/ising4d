import Ising4D.formal.FreeLimit

/-!
# Translation invariance on the infinite free lattice

Translate the *finite volume* along with the sources and compare the two
directed suprema. This is why the conclusion need not hold for a pair of
observations inside one fixed box.
-/

namespace IsingLattice
noncomputable section
open CurrentSwitch IsingCurrent Finset

def shift (z : Site) : Site ↪ Site := ⟨fun x => x + z, add_left_injective z⟩

@[simp] theorem shift_apply (z x : Site) : shift z x = x + z := rfl

theorem shifted_bond (S : Finset Site) (z : Site) (e : bonds S) :
    (e.val.1 + z, e.val.2 + z) ∈ bonds (S.map (shift z)) := by
  obtain ⟨⟨hl,hr⟩,i,hi⟩ := mem_bonds.mp e.property
  apply mem_bonds.mpr
  refine ⟨⟨mem_map.mpr ⟨_,hl,rfl⟩,mem_map.mpr ⟨_,hr,rfl⟩⟩, i, ?_⟩
  change e.val.2 + z = e.val.1 + z + step i
  rw [hi, add_right_comm]

def shiftEdges (S : Finset Site) (z : Site) : (bonds S) ↪ (bonds (S.map (shift z))) where
  toFun e := ⟨(e.val.1+z, e.val.2+z), shifted_bond S z e⟩
  inj' := by
    intro e f he
    apply Subtype.ext
    have h := congrArg (fun a : bonds (S.map (shift z)) => a.val) he
    exact Prod.ext (add_right_cancel (congrArg Prod.fst h)) (add_right_cancel (congrArg Prod.snd h))

def shiftInclusion (S : Finset Site) (z : Site) :
    Inclusion (graph S) (graph (S.map (shift z))) where
  edges := shiftEdges S z
  vertices := shift z
  left _ := rfl
  right _ := rfl

theorem freeCorr_shift_le {β : ℝ} (hβ : 0 ≤ β) (A : Bits Site) (z : Site) :
    freeCorr β A ≤ freeCorr β (pad (shift z) A) := by
  apply ciSup_le
  intro S
  have h := (shiftInclusion S z).correlation_le (fun _ => β) (fun _ => β) A
    (fun _ => hβ) (fun _ => hβ) (fun _ => le_rfl)
  exact h.trans (finiteCorr_le (S.map (shift z)) hβ _)

theorem freeCorr_shift {β : ℝ} (hβ : 0 ≤ β) (A : Bits Site) (z : Site) :
    freeCorr β (pad (shift z) A) = freeCorr β A := by
  apply le_antisymm _ (freeCorr_shift_le hβ A z)
  have h := freeCorr_shift_le hβ (pad (shift z) A) (-z)
  have he : pad (shift (-z)) (pad (shift z) A) = A := by
    funext x
    have hh := pad_image (shift (-z)) (pad (shift z) A) (shift z x)
    have hh2 := hh.trans (pad_image (shift z) A x)
    simpa only [shift_apply, add_neg_cancel_right] using hh2
  rwa [he] at h

theorem freeCorr_pair_shift {β : ℝ} (hβ : 0 ≤ β) (x y z : Site) :
    freeCorr β (pair (x+z) (y+z)) = freeCorr β (pair x y) := by
  simpa using freeCorr_shift hβ (pair x y) z

theorem freeCorr_pair {β : ℝ} (hβ : 0 ≤ β) (x y : Site) :
    freeCorr β (pair x y) = G β (y-x) := by
  simpa [sub_eq_add_neg, G] using (freeCorr_pair_shift hβ x y (-x)).symm

theorem G_neg {β : ℝ} (hβ : 0 ≤ β) (x : Site) : G β (-x) = G β x := by
  simpa only [zero_sub, IsingCurrent.pair_comm x 0] using (freeCorr_pair hβ x 0).symm

theorem J_translate {β : ℝ} (hβ : 0 ≤ β) (a x b y z : Site) :
    J β (a+z) (x+z) (b+z) (y+z) = J β a x b y := by
  have hf := freeCorr_shift hβ (pair a x + pair b y) z
  simp only [pad_add, pad_pair, shift_apply] at hf
  simp only [J, freeCorr_pair_shift hβ, hf]

theorem J_exchange (β : ℝ) (a x b y : Site) : J β a x b y = J β b y a x := by
  unfold J
  rw [add_comm (pair a x), IsingCurrent.pair_comm b a, IsingCurrent.pair_comm y x]
  ring

theorem G_row_summable {β : ℝ} (hs : Summable (G β)) (x : Site) :
    Summable (fun y => G β (y-x)) := hs.comp_injective sub_left_injective

theorem G_row_tsum (β : ℝ) (x : Site) : ∑' y, G β (y-x) = chi β := by
  simpa [sub_eq_add_neg] using (Equiv.addRight (-x)).tsum_eq (G β)

end
end IsingLattice
