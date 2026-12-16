import Ising4D.formal.PlusComparison
import Ising4D.formal.FreeDisconnection

/-!
# The free graph left by deleting the ghost and a set of sites

The smaller graph has exactly the unit bonds of its surviving lattice
vertices, even when deletion disconnects the volume. In particular its
correlations have the smaller graph's own partition function.
-/

namespace IsingLattice
noncomputable section
open IsingCurrent CurrentSwitch Finset
open scoped Classical

def exterior (T S : Finset Site) : Set (Option T) :=
  {v | match v with | none => True | some x => x.val ∉ S}

@[simp] theorem none_mem_exterior (T S : Finset Site) : none ∈ exterior T S := trivial

@[simp] theorem some_mem_exterior {T S : Finset Site} (x : T) :
    some x ∈ exterior T S ↔ x.val ∉ S := Iff.rfl

theorem clip_mem_exterior {T S : Finset Site} (hst : S ⊆ T) (x : Site) :
    clip T x ∈ exterior T S ↔ x ∉ S := by
  by_cases h : x ∈ T
  · rw [clip_in h, some_mem_exterior]
  · have hx : x ∉ S := fun hx => h (hst hx)
    simp [clip_out h, hx]

@[simp] theorem exterior_self (T : Finset Site) : exterior T T = {none} := by
  ext v
  cases v <;> simp

def wiredInclusion {T S : Finset Site} (hst : S ⊆ T) :
    Inclusion (spinGraph S) (wired T) where
  edges := ⟨fun e => ⟨e.val, mem_plusBonds.mpr ⟨(mem_bonds.mp e.property).2,
    Or.inl (hst (mem_bonds.mp e.property).1.1)⟩⟩, fun _ _ h =>
    Subtype.ext (congrArg (fun e : plusBonds T => e.val) h)⟩
  vertices := ⟨fun x => some ⟨x.val,hst x.property⟩, fun _ _ h =>
    Subtype.ext (congrArg (fun x : T => x.val) (Option.some.inj h))⟩
  left e := clip_in (hst (mem_bonds.mp e.property).1.1)
  right e := clip_in (hst (mem_bonds.mp e.property).1.2)

theorem wired_incident {T S : Finset Site} (hst : S ⊆ T) (e : plusBonds T) :
    incident (wired T) (exterior T S) e ↔ e.val ∉ bonds S := by
  change clip T e.val.1 ∈ exterior T S ∨ clip T e.val.2 ∈ exterior T S ↔ _
  rw [clip_mem_exterior hst, clip_mem_exterior hst, mem_bonds]
  have hf := (mem_plusBonds.mp e.property).1
  tauto

theorem wired_pad {T S : Finset Site} (hst : S ⊆ T) (β : ℝ) :
    pad (wiredInclusion hst).edges (fun _ => β) =
      eraseSites (wired T) (exterior T S) (fun _ => β) := by
  apply pad_eq
  · intro e
    have hi : ¬incident (wired T) (exterior T S) ((wiredInclusion hst).edges e) := by
      rw [wired_incident hst]
      exact not_not.mpr e.property
    simp [eraseSites, eraseBonds, replaceOn, hi]
  · intro e he
    have hi := (wired_incident hst e).mpr (fun h => he ⟨⟨e.val,h⟩,rfl⟩)
    simp [eraseSites, eraseBonds, replaceOn, hi]

theorem wired_remaining (T S : Finset Site) (hst : S ⊆ T) (β : ℝ)
    (x y : Site) (hx : x ∈ S) (hy : y ∈ S) :
    remaining (wired T) (fun _ => β) (exterior T S) (clip T x) (clip T y) =
      finiteCorr S β (pair x y) := by
  have hn : ¬ (clip T x ∈ exterior T S ∨ clip T y ∈ exterior T S) := by
    simp only [clip_mem_exterior hst, hx, hy, not_true_eq_false, or_self, not_false_eq_true]
  let X : S := ⟨x,hx⟩
  let Y : S := ⟨y,hy⟩
  have hp := (wiredInclusion hst).correlation_pad (fun _ => β) (pair X Y)
  rw [wired_pad, pad_pair] at hp
  rw [remaining, if_neg hn, clip_in (hst hx), clip_in (hst hy)]
  exact hp.trans (finiteCorr_embed_pair S β X Y).symm

end
end IsingLattice
