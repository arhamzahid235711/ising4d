import Ising4D.formal.Lattice
import Ising4D.formal.Inclusion
import Ising4D.formal.Spin
import Ising4D.formal.Deletion

/-!
# The unit nearest-neighbour Ising ferromagnet on a finite subset of ℤ⁴

The bond with endpoints x and x + step i is represented in that direction.
The geometry below proves that each unoriented bond has one such representative.
There is no periodic identification or coupling to the exterior.
-/

namespace IsingLattice
noncomputable section
open CurrentSwitch IsingCurrent Finset
open scoped Classical

def step (i : Fin 4) : Site := fun j => if j = i then 1 else 0

@[simp] theorem step_self (i : Fin 4) : step i i = 1 := by simp [step]

theorem step_ne_zero (i : Fin 4) : step i ≠ 0 := by
  intro h
  simpa using congrFun h i

theorem step_injective : Function.Injective step := by
  intro i j h
  have hi := congrFun h i
  by_contra hn
  simp [step,hn] at hi

@[simp] theorem l1_step (i : Fin 4) : l1 (step i) = 1 := by
  simp [l1, step, apply_ite Int.natAbs]

@[simp] theorem l1_neg (x : Site) : l1 (-x) = l1 x := by simp [l1]

theorem l1_one (z : Site) : l1 z = 1 ↔ ∃ i, z = step i ∨ z = -step i := by
  constructor
  · intro h
    have hn : ∃ i, z i ≠ 0 := by
      by_contra! hn
      simp [l1, hn] at h
    obtain ⟨i,hi⟩ := hn
    have hu : (z i).natAbs ≤ 1 := by
      rw [← h]
      exact single_le_sum (f := fun j => (z j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have hz : ∀ j, j ≠ i → z j = 0 := by
      intro j hj
      have hsum : ∑ k ∈ ({j,i} : Finset (Fin 4)), (z k).natAbs ≤ 1 := by
        rw [← h]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      rw [sum_pair hj] at hsum
      omega
    refine ⟨i, ?_⟩
    rcases (show z i = 1 ∨ z i = -1 by omega) with e|e
    · left
      funext j
      by_cases hj : j = i
      · subst j
        simpa using e
      · simp [step, hj, hz j hj]
    · right
      funext j
      by_cases hj : j = i
      · subst j
        simpa using e
      · simp [step, hj, hz j hj]
  · rintro ⟨i,rfl|rfl⟩ <;> simp

def Forward (x y : Site) : Prop := ∃ i, y = x + step i

theorem forward_ne {x y : Site} (h : Forward x y) : x ≠ y := by
  rintro rfl
  obtain ⟨i,hi⟩ := h
  exact step_ne_zero i (add_eq_left.mp hi.symm)

theorem forward_asymm {x y : Site} (h : Forward x y) : ¬ Forward y x := by
  obtain ⟨i,rfl⟩ := h
  rintro ⟨j,hj⟩
  have hh := congrFun hj i
  simp only [Pi.add_apply, step_self] at hh
  have : 0 ≤ step j i := by unfold step; split <;> simp
  omega

theorem nearest (x y : Site) : l1 (y - x) = 1 ↔ Forward x y ∨ Forward y x := by
  rw [l1_one]
  constructor
  · rintro ⟨i,hi|hi⟩
    · exact Or.inl ⟨i,by rw [add_comm]; exact sub_eq_iff_eq_add.mp hi⟩
    · have h : x - y = step i := by rw [← neg_sub y x, hi, neg_neg]
      exact Or.inr ⟨i,by rw [add_comm]; exact sub_eq_iff_eq_add.mp h⟩
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨i,Or.inl (add_sub_cancel_left _ _)⟩
    · exact ⟨i,Or.inr (by simp)⟩

def bonds (S : Finset Site) : Finset (Site × Site) :=
  (S ×ˢ S).filter (fun e => Forward e.1 e.2)

theorem mem_bonds {S : Finset Site} {e : Site × Site} :
    e ∈ bonds S ↔ (e.1 ∈ S ∧ e.2 ∈ S) ∧ Forward e.1 e.2 := by
  simp [bonds]

theorem bonds_mono {S T : Finset Site} (hst : S ⊆ T) : bonds S ⊆ bonds T := by
  intro e he
  obtain ⟨⟨hl,hr⟩,h⟩ := mem_bonds.mp he
  exact mem_bonds.mpr ⟨⟨hst hl,hst hr⟩,h⟩

/-- Same bonds, with all lattice sites retained as a common type of labels. -/
def graph (S : Finset Site) : Bonds (bonds S) Site where
  left e := e.val.1
  right e := e.val.2
  ne e := forward_ne (mem_bonds.mp e.property).2

/-- This graph carries the actual free spin law on exactly S. -/
def spinGraph (S : Finset Site) : Bonds (bonds S) S where
  left e := ⟨e.val.1, (mem_bonds.mp e.property).1.1⟩
  right e := ⟨e.val.2, (mem_bonds.mp e.property).1.2⟩
  ne e := fun h => (graph S).ne e (congrArg Subtype.val h)

def embedSites (S : Finset Site) : S ↪ Site :=
  ⟨Subtype.val, Subtype.val_injective⟩

def spinInclusion (S : Finset Site) : Inclusion (spinGraph S) (graph S) where
  edges := Function.Embedding.refl _
  vertices := embedSites S
  left _ := rfl
  right _ := rfl

def volumeInclusion {S T : Finset Site} (hst : S ⊆ T) :
    Inclusion (graph S) (graph T) where
  edges := ⟨fun e => ⟨e.val, bonds_mono hst e.property⟩, fun _ _ h =>
    Subtype.ext (congrArg (fun e : bonds T => e.val) h)⟩
  vertices := Function.Embedding.refl _
  left _ := rfl
  right _ := rfl

def finiteCorr (S : Finset Site) (β : ℝ) (A : Bits Site) : ℝ :=
  correlation (graph S) (fun _ => β) A

theorem finiteCorr_spin (S : Finset Site) (β : ℝ) (A : Bits S) :
    finiteCorr S β (pad (embedSites S) A) =
      spinExpectation (spinGraph S) (fun _ => β) (character A) := by
  have h := (spinInclusion S).correlation_pad (fun _ => β) A
  have he : pad (spinInclusion S).edges (fun _ => β) = fun _ => β := by
    funext e
    exact pad_image (spinInclusion S).edges (fun _ => β) e
  rw [he] at h
  rw [spin_current]
  exact h

theorem twoPoint_spin (S : Finset Site) (β : ℝ) (x y : S) :
    finiteCorr S β (pair x.val y.val) =
      spinExpectation (spinGraph S) (fun _ => β) (fun σ => sign (σ x) * sign (σ y)) := by
  have h := finiteCorr_spin S β (pair x y)
  rw [pad_pair] at h
  simpa only [spinExpectation, character_pair] using h

theorem finiteCorr_nonneg (S : Finset Site) {β : ℝ} (hβ : 0 ≤ β) (A : Bits Site) :
    0 ≤ finiteCorr S β A := correlation_nonneg _ _ _ (fun _ => hβ)

theorem finiteCorr_zero (S : Finset Site) {β : ℝ} (hβ : 0 ≤ β) :
    finiteCorr S β 0 = 1 := correlation_zero _ _ (fun _ => hβ)

theorem finiteCorr_le_one (S : Finset Site) {β : ℝ} (hβ : 0 ≤ β) (A : Bits Site) :
    finiteCorr S β A ≤ 1 := by
  have h := griffiths (graph S) (fun _ => β) A A (fun _ => hβ)
  have hh : A + A = 0 := by simpa using CurrentSwitch.add_cancel 0 A
  rw [hh, correlation_zero _ _ (fun _ => hβ)] at h
  unfold finiteCorr
  nlinarith [sq_nonneg (correlation (graph S) (fun _ => β) A - 1)]

theorem finiteCorr_mono {S T : Finset Site} (hst : S ⊆ T)
    {β γ : ℝ} (hβ : 0 ≤ β) (hbg : β ≤ γ) (A : Bits Site) :
    finiteCorr S β A ≤ finiteCorr T γ A := by
  have h := (volumeInclusion hst).correlation_le (fun _ => β) (fun _ => γ) A
    (fun _ => hβ) (fun _ => hβ.trans hbg) (fun _ => hbg)
  have he : pad (volumeInclusion hst).vertices A = A := by
    funext x
    exact pad_image (volumeInclusion hst).vertices A x
  rw [he] at h
  exact h

end
end IsingLattice
