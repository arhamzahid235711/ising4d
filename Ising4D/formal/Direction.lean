import Ising4D.formal.EndpointMass

/-!
# Lattice symmetries and the normalisation of q

Permuting coordinates moves the entire finite volume, so the argument
passes to the directed free limit. Reversal of the marked bond instead
uses translation and exchange of the two source pairs. For endpoint
tests this also reverses their displacement argument.
-/

namespace IsingLattice

noncomputable section
open CurrentSwitch IsingCurrent Endpoint Finset

/-- Permute the four coordinate axes. -/
def relabel (π : Equiv.Perm (Fin 4)) : Site ≃ Site where
  toFun x := fun i => x (π.symm i)
  invFun x := fun i => x (π i)
  left_inv x := by ext; simp
  right_inv x := by ext; simp

@[simp] theorem relabel_zero (π : Equiv.Perm (Fin 4)) : relabel π 0 = 0 := rfl

@[simp] theorem relabel_add (π : Equiv.Perm (Fin 4)) (x y : Site) :
    relabel π (x+y) = relabel π x + relabel π y := rfl

@[simp] theorem relabel_sub (π : Equiv.Perm (Fin 4)) (x y : Site) :
    relabel π (x-y) = relabel π x - relabel π y := rfl

@[simp] theorem relabel_neg (π : Equiv.Perm (Fin 4)) (x : Site) :
    relabel π (-x) = -relabel π x := rfl

@[simp] theorem relabel_step (π : Equiv.Perm (Fin 4)) (i : Fin 4) :
    relabel π (step i) = step (π i) := by
  funext j
  simp [relabel, step, π.symm_apply_eq]

@[simp] theorem relabel_symm (π : Equiv.Perm (Fin 4)) (x : Site) :
    relabel π.symm (relabel π x) = x := (relabel π).symm_apply_apply x

theorem relabel_bond (S : Finset Site) (π : Equiv.Perm (Fin 4)) (e : bonds S) :
    (relabel π e.val.1, relabel π e.val.2) ∈ bonds (S.map (relabel π).toEmbedding) := by
  obtain ⟨⟨hl,hr⟩,i,hi⟩ := mem_bonds.mp e.property
  apply mem_bonds.mpr
  refine ⟨⟨mem_map.mpr ⟨_,hl,rfl⟩, mem_map.mpr ⟨_,hr,rfl⟩⟩, π i, ?_⟩
  change relabel π e.val.2 = relabel π e.val.1 + step (π i)
  rw [hi,relabel_add,relabel_step]

def relabelInclusion (S : Finset Site) (π : Equiv.Perm (Fin 4)) :
    Inclusion (graph S) (graph (S.map (relabel π).toEmbedding)) where
  vertices := (relabel π).toEmbedding
  edges := {
    toFun := fun e => ⟨_,relabel_bond S π e⟩
    inj' := by
      intro e f h
      apply Subtype.ext
      have he := congrArg Subtype.val h
      exact Prod.ext ((relabel π).injective (congrArg Prod.fst he))
        ((relabel π).injective (congrArg Prod.snd he))
  }
  left _ := rfl
  right _ := rfl

variable {β : ℝ}

theorem freeCorr_relabel_le (hβ : 0 ≤ β) (A : Bits Site) (π : Equiv.Perm (Fin 4)) :
    freeCorr β A ≤ freeCorr β (pad (relabel π).toEmbedding A) := by
  apply ciSup_le
  intro S
  have h := (relabelInclusion S π).correlation_le (fun _ => β) (fun _ => β) A
    (fun _ => hβ) (fun _ => hβ) (fun _ => le_rfl)
  exact h.trans (finiteCorr_le (S.map (relabel π).toEmbedding) hβ _)

theorem freeCorr_relabel (hβ : 0 ≤ β) (A : Bits Site) (π : Equiv.Perm (Fin 4)) :
    freeCorr β (pad (relabel π).toEmbedding A) = freeCorr β A := by
  apply le_antisymm _ (freeCorr_relabel_le hβ A π)
  have h := freeCorr_relabel_le hβ (pad (relabel π).toEmbedding A) π.symm
  have he : pad (relabel π.symm).toEmbedding (pad (relabel π).toEmbedding A) = A := by
    funext x
    have hx := pad_image (relabel π.symm).toEmbedding (pad (relabel π).toEmbedding A)
      ((relabel π).toEmbedding x)
    simpa only [Equiv.toEmbedding_apply, relabel_symm] using
      hx.trans (pad_image (relabel π).toEmbedding A x)
  rwa [he] at h

theorem freeCorr_pair_relabel (hβ : 0 ≤ β) (π : Equiv.Perm (Fin 4)) (x y : Site) :
    freeCorr β (pair (relabel π x) (relabel π y)) = freeCorr β (pair x y) := by
  simpa using freeCorr_relabel hβ (pair x y) π

theorem G_relabel (hβ : 0 ≤ β) (π : Equiv.Perm (Fin 4)) (x : Site) :
    G β (relabel π x) = G β x := freeCorr_pair_relabel hβ π 0 x

theorem J_relabel (hβ : 0 ≤ β) (π : Equiv.Perm (Fin 4)) (a x b y : Site) :
    J β (relabel π a) (relabel π x) (relabel π b) (relabel π y) = J β a x b y := by
  have hf := freeCorr_relabel hβ (pair a x + pair b y) π
  simp only [pad_add, pad_pair, Equiv.toEmbedding_apply] at hf
  simp only [J,freeCorr_pair_relabel hβ,hf]

/-- The endpoint test must be transformed along with the bond direction. -/
theorem J_testMass_relabel (hβ : 0 ≤ β) (π : Equiv.Perm (Fin 4)) (φ : Site → ℝ) (e : Site) :
    testMass (J β) φ (relabel π e) =
      testMass (J β) (fun z => φ (relabel π z)) e := by
  let r := Equiv.prodCongr (relabel π) (relabel π)
  rw [testMass, testMass, ← r.tsum_eq]
  refine tsum_congr fun ⟨x,y⟩ => ?_
  exact congrArg (φ (relabel π (x-y)) * ·) (J_relabel hβ π 0 x e y)

/-- Exchange the ordered endpoints and recenter at the second root. -/
theorem J_testMass_neg (hβ : 0 ≤ β) (φ : Site → ℝ) (e : Site) :
    testMass (J β) φ (-e) = testMass (J β) (fun z => φ (-z)) e := by
  let r := (Equiv.prodComm Site Site).trans
    (Equiv.prodCongr (Equiv.subRight e) (Equiv.subRight e))
  rw [testMass, testMass, ← r.tsum_eq]
  refine tsum_congr fun ⟨x,y⟩ => ?_
  change φ ((y-e)-(x-e)) * J β 0 (y-e) (-e) (x-e) = φ (-(x-y)) * J β 0 x e y
  rw [sub_sub_sub_cancel_right, neg_sub, J_exchange β 0 x e y, J_recenter hβ e y 0 x, zero_sub]

theorem endpointAvg_neg (hβ : 0 ≤ β) (φ : Site → ℝ) :
    endpointAvg β (fun z => φ (-z)) = endpointAvg β φ := by
  unfold endpointAvg directions
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← J_testMass_neg hβ, ← J_testMass_neg hβ, neg_neg, add_comm]

theorem endpointAvg_relabel (hβ : 0 ≤ β) (π : Equiv.Perm (Fin 4)) (φ : Site → ℝ) :
    endpointAvg β (fun z => φ (relabel π z)) = endpointAvg β φ := by
  unfold endpointAvg directions
  congr 1
  rw [← Equiv.sum_comp π (fun i => testMass (J β) φ (step i) + testMass (J β) φ (-step i))]
  exact sum_congr rfl fun i _ => by
    rw [← J_testMass_relabel hβ, ← J_testMass_relabel hβ, relabel_neg, relabel_step]

theorem J_mass_step (hβ : 0 ≤ β) (i j : Fin 4) :
    testMass (J β) (fun _ => 1) (step i) = testMass (J β) (fun _ => 1) (step j) := by
  simpa using J_testMass_relabel hβ (Equiv.swap j i) (fun _ => 1) (step j)

theorem J_mass_direction (hβ : 0 ≤ β) (e : Site) (he : l1 e = 1) (i : Fin 4) :
    testMass (J β) (fun _ => 1) e = testMass (J β) (fun _ => 1) (step i) := by
  obtain ⟨j,rfl|rfl⟩ := (l1_one e).mp he
  · exact J_mass_step hβ j i
  · exact (J_testMass_neg hβ (fun _ => 1) (step j)).trans (J_mass_step hβ j i)

/-- A single nearest-neighbour disconnection mass equals the directional
average, including for a bond in a negative coordinate direction. -/
theorem q_fixed (hβ : 0 ≤ β) (hs : Summable (G β)) (e : Site) (he : l1 e = 1) :
    q β = testMass (J β) (fun _ => 1) e / (chi β)^2 := by
  have h := endpoint_den_mul hβ hs (fun _ => 1)
  change 8 * (chi β)^2 * q β = _ at h
  have hd : directions (testMass (J β) (fun _ => 1)) =
      8 * testMass (J β) (fun _ => 1) e := by
    unfold directions
    have hi (i : Fin 4) : testMass (J β) (fun _ => 1) (step i) =
        testMass (J β) (fun _ => 1) e := (J_mass_direction hβ e he i).symm
    simp only [J_testMass_neg hβ, hi, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [hd] at h
  apply (eq_div_iff (sq_pos_of_pos (chi_pos hβ hs)).ne').mpr
  linarith only [h]

end
end IsingLattice
