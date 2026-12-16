import Ising4D.formal.Direction

/-!
# Reflection of a single coordinate in the free Ising model

Reflection reverses the chosen forward orientation of precisely those
bonds parallel to the reflected axis. Exchanging their labels preserves
the incident edge sets and every current boundary. This gives an actual
inclusion of finite graphs, hence a symmetry of the free limit.
-/

namespace IsingLattice
noncomputable section
open CurrentSwitch IsingCurrent Finset

/-- Reflect one coordinate in the origin. -/
def flipAxis (i : Fin 4) : Site ≃ Site where
  toFun x := fun j => if j = i then -(x j) else x j
  invFun x := fun j => if j = i then -(x j) else x j
  left_inv x := by ext j; by_cases h : j = i <;> simp [h]
  right_inv x := by ext j; by_cases h : j = i <;> simp [h]

@[simp] theorem flipAxis_twice (i : Fin 4) (x : Site) :
    flipAxis i (flipAxis i x) = x := (flipAxis i).left_inv x

@[simp] theorem flipAxis_zero (i : Fin 4) : flipAxis i 0 = 0 := by
  ext j
  simp [flipAxis]

@[simp] theorem flipAxis_add (i : Fin 4) (x y : Site) :
    flipAxis i (x+y) = flipAxis i x + flipAxis i y := by
  ext j
  by_cases h : j = i <;> simp [flipAxis, h, add_comm]

@[simp] theorem flipAxis_step (i j : Fin 4) :
    flipAxis i (step j) = if i = j then -step j else step j := by
  by_cases h : i = j
  · subst j
    ext k
    by_cases g : k = i <;> simp [flipAxis,step,g]
  · ext k
    by_cases g : k = i <;> simp [flipAxis,step,g,h]

/-- Swap the endpoints if the reflected coordinate changes along the bond. -/
def flipOrder (i : Fin 4) (p : Site × Site) : Site × Site :=
  if p.1 i = p.2 i then p else p.swap

theorem flipOrder_twice (i : Fin 4) (p : Site × Site) :
    flipOrder i (flipOrder i p) = p := by
  by_cases h : p.1 i = p.2 i
  · simp [flipOrder, h]
  · simp [flipOrder, h, Ne.symm h]

def flipGraph (S : Finset Site) (i : Fin 4) : Bonds (bonds S) Site where
  left e := (flipOrder i e.val).1
  right e := (flipOrder i e.val).2
  ne e := by
    have h : e.val.1 ≠ e.val.2 := (graph S).ne e
    by_cases ht : e.val.1 i = e.val.2 i <;> simp [flipOrder,ht,h,Ne.symm h]

theorem flipGraph_inc (S : Finset Site) (i : Fin 4) (v : Site) :
    (flipGraph S i).inc v = (graph S).inc v := by
  ext e
  by_cases ht : e.val.1 i = e.val.2 i <;> simp [flipGraph,graph,flipOrder,ht,or_comm]

theorem flipGraph_Z (S : Finset Site) (i : Fin 4) (J : bonds S → ℝ) (A : Bits Site) :
    Z (flipGraph S i) J A = Z (graph S) J A := by
  unfold Z
  refine tsum_congr fun n => ?_
  have h : (flipGraph S i).boundary n = (graph S).boundary n := by
    ext v
    simp only [Bonds.boundary, flipGraph_inc]
  unfold mass
  split <;> split
  · rfl
  · rename_i hl hr
    exact (hr (h.symm.trans hl)).elim
  · rename_i hl hr
    exact (hl (h.trans hr)).elim
  · rfl

theorem flip_bond (S : Finset Site) (i : Fin 4) (e : bonds S) :
    (flipAxis i ((flipGraph S i).left e), flipAxis i ((flipGraph S i).right e)) ∈
      bonds (S.map (flipAxis i).toEmbedding) := by
  obtain ⟨⟨hl,hr⟩,j,hj⟩ := mem_bonds.mp e.property
  have h1 : flipAxis i e.val.1 ∈ S.map (flipAxis i).toEmbedding := mem_map.mpr ⟨_,hl,rfl⟩
  have h2 : flipAxis i e.val.2 ∈ S.map (flipAxis i).toEmbedding := mem_map.mpr ⟨_,hr,rfl⟩
  by_cases h : i = j
  · subst j
    have ht : e.val.1 i ≠ e.val.2 i := by simp [hj]
    simp only [flipGraph,flipOrder,if_neg ht,Prod.fst_swap,Prod.snd_swap]
    refine mem_bonds.mpr ⟨⟨h2,h1⟩, i, ?_⟩
    simp [hj]
  · have ht : e.val.1 i = e.val.2 i := by simp [hj,step,h]
    simp only [flipGraph,flipOrder,if_pos ht]
    refine mem_bonds.mpr ⟨⟨h1,h2⟩, j, ?_⟩
    simp [hj,h]

def flipInclusion (S : Finset Site) (i : Fin 4) :
    Inclusion (flipGraph S i) (graph (S.map (flipAxis i).toEmbedding)) where
  vertices := (flipAxis i).toEmbedding
  edges := {
    toFun := fun e => ⟨_,flip_bond S i e⟩
    inj' := by
      intro e f hef
      have he := congrArg Subtype.val hef
      have h : flipOrder i e.val = flipOrder i f.val :=
        Prod.ext ((flipAxis i).injective (congrArg Prod.fst he))
          ((flipAxis i).injective (congrArg Prod.snd he))
      exact Subtype.ext (by simpa only [flipOrder_twice] using congrArg (flipOrder i) h)
  }
  left _ := rfl
  right _ := rfl

variable {β : ℝ}

theorem freeCorr_flip_le (hβ : 0 ≤ β) (A : Bits Site) (i : Fin 4) :
    freeCorr β A ≤ freeCorr β (pad (flipAxis i).toEmbedding A) := by
  apply ciSup_le
  intro S
  have h := (flipInclusion S i).correlation_le (fun _ => β) (fun _ => β) A
    (fun _ => hβ) (fun _ => hβ) (fun _ => le_rfl)
  simp only [correlation, flipGraph_Z] at h
  exact h.trans (finiteCorr_le (S.map (flipAxis i).toEmbedding) hβ _)

theorem freeCorr_flip (hβ : 0 ≤ β) (A : Bits Site) (i : Fin 4) :
    freeCorr β (pad (flipAxis i).toEmbedding A) = freeCorr β A := by
  apply le_antisymm _ (freeCorr_flip_le hβ A i)
  have h := freeCorr_flip_le hβ (pad (flipAxis i).toEmbedding A) i
  have he : pad (flipAxis i).toEmbedding (pad (flipAxis i).toEmbedding A) = A := by
    funext x
    have hx := pad_image (flipAxis i).toEmbedding (pad (flipAxis i).toEmbedding A)
      ((flipAxis i).toEmbedding x)
    simpa only [Equiv.toEmbedding_apply, flipAxis_twice] using
      hx.trans (pad_image (flipAxis i).toEmbedding A x)
  rwa [he] at h

theorem G_flip (hβ : 0 ≤ β) (i : Fin 4) (x : Site) :
    G β (flipAxis i x) = G β x := by
  simpa [G] using freeCorr_flip hβ (pair 0 x) i

end
end IsingLattice
