import Ising4D.formal.FoldLimit
import Ising4D.formal.SharpExit

/-!
# Intersect the cuts after selecting them

A directed exit from the intersection is paid for by at least one
face. Its free correlation only increases when the other constraints
are dropped. The two directions of a bond are distinct and exhaustive.
-/

namespace IsingLattice.FoldCut
open IsingCurrent Finset
open scoped Classical
noncomputable section

variable {β : ℝ} {B S : Finset Site}

theorem arcs_split (B : Finset Site) :
    arcs B = bonds B ∪ (bonds B).image Prod.swap := by
  ext e
  rw [mem_arcs,nearest,mem_union,mem_bonds]
  have hh : e ∈ (bonds B).image Prod.swap ↔ e.swap ∈ bonds B := by
    constructor
    · rintro h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      simpa
    · exact fun h => mem_image.mpr ⟨_,h,Prod.swap_swap _⟩
  rw [hh,mem_bonds]
  simp only [Prod.fst_swap,Prod.snd_swap]
  tauto

theorem cost_bonds (β : ℝ) (B S : Finset Site) : cost β B S =
    ∑ e ∈ bonds B, (exitWeight S β e.1 e.2 + exitWeight S β e.2 e.1) := by
  have hd : Disjoint (bonds B) ((bonds B).image Prod.swap) := by
    refine disjoint_left.mpr fun e he h => ?_
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    exact forward_asymm (mem_bonds.mp hd).2 (mem_bonds.mp he).2
  rw [cost,arcs_split,sum_union hd,sum_image Prod.swap_injective.injOn,sum_add_distrib]
  rfl

theorem exit_le (hβ : 0 ≤ β) {k : ℕ} (hk : 1 ≤ k) (hS : S ⊆ box (k-1)) :
    exitTotal S β ≤ cost β (box k) S := by
  have hB : S ⊆ box k := hS.trans (box_mono (by omega))
  have hn {x y : Site} (hx : x ∈ S) (hy : l1 (y-x) = 1) : y ∈ box k := by
    have h := Simon.neighbour_mem (hS hx) hy
    rwa [Nat.sub_add_cancel hk] at h
  have he : plusBonds S ⊆ bonds (box k) := by
    intro e he
    obtain ⟨hf,h⟩ := mem_plusBonds.mp he
    refine mem_bonds.mpr ⟨?_,hf⟩
    rcases h with hu|hv
    · exact ⟨hB hu,hn hu ((nearest _ _).mpr (Or.inl hf))⟩
    · exact ⟨hn hv ((nearest _ _).mpr (Or.inr hf)),hB hv⟩
  rw [exitTotal,cost_bonds]
  exact sum_le_sum_of_subset_of_nonneg he fun e _ _ =>
    add_nonneg (exitWeight_nonneg hβ S _ _) (exitWeight_nonneg hβ S _ _)

variable {ι : Type} [Fintype ι]

def meet (B : Finset Site) (A : ι → Finset Site) := B.filter fun x => ∀ i, x ∈ A i

theorem meet_cost (hβ : 0 ≤ β) (B : Finset Site) (A : ι → Finset Site) :
    cost β B (meet B A) ≤ ∑ i, cost β B (A i) := by
  unfold cost
  rw [sum_comm (s := univ)]
  apply sum_le_sum
  intro e he
  rw [exitWeight]
  split
  · rename_i h
    have h₁ := (mem_filter.mp h.1).2
    have h₂ : ¬∀ i, e.2 ∈ A i := fun h' =>
      h.2 (mem_filter.mpr ⟨(mem_arcs.mp he).1.2,h'⟩)
    obtain ⟨i,hi⟩ := not_forall.mp h₂
    refine le_trans ?_ (single_le_sum (f := fun j => exitWeight (A j) β e.1 e.2)
      (fun j _ => exitWeight_nonneg hβ _ _ _) (mem_univ i))
    change _ ≤ exitWeight (A i) β e.1 e.2
    rw [exitWeight,if_pos ⟨h₁ i,hi⟩]
    exact finiteCorr_mono (S := meet B A) (T := A i) (fun z hz => (mem_filter.mp hz).2 i) hβ le_rfl _
  · exact sum_nonneg fun j _ => exitWeight_nonneg hβ _ _ _

theorem all_faces {k : ℕ} (hk : 2 ≤ k) (hβ : 0 ≤ β) (hsharp : ¬ AtSharpScale β (k-1))
    (R : ι → LatticeMirror) (hs : ∀ i, (R i).Separates)
    (hside : ∀ i, ∀ x ∈ box k, 0 ≤ (R i).height x)
    (h₀ : ∀ i, 0 < (R i).height 0) (hhalf : ∀ i, G β ((R i).reflect 0) ≤ 1/2)
    (hcover : ∀ x ∈ box k, (∀ i, (R i).height x ≠ 0) → x ∈ box (k-1)) :
    1/2 ≤ β * ∑ i, 2 * price (R i) β (box k) := by
  choose A ha hb using fun i => free_cut (R i) (hs i) hβ (zero_mem_box k)
    (hside i) (h₀ i) (hhalf i)
  let S := meet (box k) A
  have hd : S ⊆ box (k-1) := fun x hx => hcover x (mem_filter.mp hx).1
    (fun i => (ha i).2.2 _ ((mem_filter.mp hx).2 i))
  have h0 : (0 : Site) ∈ S := mem_filter.mpr ⟨zero_mem_box k,fun i => (ha i).2.1⟩
  have hdiam (u) (hu : u ∈ S) (v) (hv : v ∈ S) : maxRadius (v-u) ≤ 2*(k-1) := by
    apply maxRadius_le.mpr
    refine mem_box.mpr fun i => ?_
    have h₁ := mem_box.mp (hd hu) i
    have h₂ := mem_box.mp (hd hv) i
    rw [Pi.sub_apply]
    omega
  have hp : 1/2 ≤ β * exitTotal S β :=
    le_of_not_gt (fun h => hsharp ⟨S,by omega,h0,hdiam,h⟩)
  exact hp.trans (mul_le_mul_of_nonneg_left ((exit_le hβ (by omega) hd).trans
    ((meet_cost hβ (box k) A).trans (sum_le_sum fun i _ => hb i))) hβ)

end
end IsingLattice.FoldCut
