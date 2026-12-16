import Ising4D.formal.FreeGraph
import Ising4D.formal.Pinning

/-!
# Plus boundary conditions on arbitrary finite subsets of ℤ⁴

Retain each bond incident to the volume once. Its exterior endpoint is
identified with one common extra vertex, called the ghost. The correlations
with the ghost will be identified with expectations for spins equal to +1
on the exterior. The free graph has no ghost.
-/

namespace IsingLattice
noncomputable section
open IsingCurrent CurrentSwitch Finset
open scoped Classical

def plusBonds (S : Finset Site) : Finset (Site × Site) :=
  (bonds (box (S.sup l1 + 1))).filter fun e => e.1 ∈ S ∨ e.2 ∈ S

theorem mem_plusBonds {S : Finset Site} {e : Site × Site} :
    e ∈ plusBonds S ↔ Forward e.1 e.2 ∧ (e.1 ∈ S ∨ e.2 ∈ S) := by
  rw [plusBonds, mem_filter, mem_bonds]
  refine ⟨fun h => ⟨h.1.2,h.2⟩, ?_⟩
  rintro ⟨hf,he⟩
  refine ⟨⟨?_,hf⟩,he⟩
  have hh : e.1 ∈ box (S.sup l1) ∨ e.2 ∈ box (S.sup l1) :=
    he.imp (fun h => box_mono (le_sup h) (self_mem_box _))
      (fun h => box_mono (le_sup h) (self_mem_box _))
  obtain ⟨i,hi⟩ := hf
  rw [mem_box,mem_box] at hh ⊢
  have hbound (j : Fin 4) : 0 ≤ step i j ∧ step i j ≤ 1 := by
    unfold step
    split <;> simp
  constructor <;> intro j <;> have hj := congrFun hi j <;>
    simp only [Pi.add_apply] at hj <;> have hb := hbound j <;>
    rcases hh with h|h <;> have ht := h j <;> omega

theorem plusBonds_mono {S T : Finset Site} (h : S ⊆ T) : plusBonds S ⊆ plusBonds T :=
  fun _ he => mem_plusBonds.mpr ⟨(mem_plusBonds.mp he).1,
    (mem_plusBonds.mp he).2.imp (fun hx => h hx) (fun hx => h hx)⟩

def clip (S : Finset Site) (x : Site) : Option S :=
  if h : x ∈ S then some ⟨x,h⟩ else none

theorem clip_in {S : Finset Site} {x : Site} (h : x ∈ S) : clip S x = some ⟨x,h⟩ := dif_pos h

theorem clip_out {S : Finset Site} {x : Site} (h : x ∉ S) : clip S x = none := dif_neg h

theorem clip_edge (S : Finset Site) (e : plusBonds S) :
    clip S e.val.1 ≠ clip S e.val.2 := by
  have he := mem_plusBonds.mp e.property
  have hn := forward_ne he.1
  by_cases h : e.val.1 ∈ S
  · rw [clip_in h]
    by_cases h' : e.val.2 ∈ S
    · rw [clip_in h']
      exact fun hi => hn (congrArg Subtype.val (Option.some.inj hi))
    · simp [clip_out h']
  · simp [clip_out h, clip_in (he.2.resolve_left h)]

def wired (S : Finset Site) : Bonds (plusBonds S) (Option S) where
  left e := clip S e.val.1
  right e := clip S e.val.2
  ne := clip_edge S

def exteriorPlus (S : Finset Site) (σ : Bits S) (x : Site) : ℝ :=
  if h : x ∈ S then sign (σ ⟨x,h⟩) else 1

def plusWeight (S : Finset Site) (β : ℝ) (σ : Bits S) : ℝ :=
  Real.exp (∑ e ∈ plusBonds S, β * (exteriorPlus S σ e.1 * exteriorPlus S σ e.2))

def plusMag (S : Finset Site) (β : ℝ) : ℝ :=
  (∑ σ, plusWeight S β σ * exteriorPlus S σ 0) / ∑ σ, plusWeight S β σ

def ghostMag (S : Finset Site) (β : ℝ) : ℝ :=
  correlation (wired S) (fun _ => β) (pair (clip S 0) none)

/-- Choose the ghost bit and measure every spin relative to it. -/
def ghostEquiv (S : Finset Site) : Fin 2 × Bits S ≃ Bits (Option S) where
  toFun p := fun v => match v with
    | none => p.1
    | some x => p.2 x + p.1
  invFun σ := (σ none, fun x => σ (some x) + σ none)
  left_inv p := Prod.ext rfl (funext fun x => bit_cancel (p.2 x) p.1)
  right_inv σ := by
    funext v
    cases v with
    | none => rfl
    | some x => exact bit_cancel (σ (some x)) (σ none)

theorem ghost_sign (S : Finset Site) (z : Fin 2) (σ : Bits S) (x : Site) :
    sign (ghostEquiv S (z,σ) (clip S x)) = exteriorPlus S σ x * sign z := by
  by_cases h : x ∈ S
  · simp [clip_in h, ghostEquiv, sign_add, exteriorPlus, h]
  · simp [clip_out h, ghostEquiv, exteriorPlus, h]

theorem ghost_product (S : Finset Site) (z : Fin 2) (σ : Bits S) (x y : Site) :
    sign (ghostEquiv S (z,σ) (clip S x)) * sign (ghostEquiv S (z,σ) (clip S y)) =
      exteriorPlus S σ x * exteriorPlus S σ y := by
  rw [ghost_sign, ghost_sign]
  rcases sign_cases z with h|h <;> rw [h] <;> ring

theorem ghost_zero (S : Finset Site) (z : Fin 2) (σ : Bits S) :
    character (pair (clip S 0) none) (ghostEquiv S (z,σ)) = exteriorPlus S σ 0 := by
  rw [character_pair, ghost_sign]
  change _ * sign z = _
  rcases sign_cases z with h|h <;> rw [h] <;> ring

theorem plusWeight_eq (S : Finset Site) (β : ℝ) (z : Fin 2) (σ : Bits S) :
    spinWeight (wired S) (fun _ => β) (ghostEquiv S (z,σ)) = plusWeight S β σ := by
  unfold spinWeight energy plusWeight
  congr 1
  rw [← sum_coe_sort (plusBonds S)]
  exact sum_congr rfl fun e _ => congrArg (β * ·) (ghost_product S z σ e.val.1 e.val.2)

theorem plusMag_eq (S : Finset Site) (β : ℝ) : plusMag S β = ghostMag S β := by
  rw [ghostMag, correlation_eq_spinSum]
  unfold spinSum spinPartition
  rw [← (ghostEquiv S).sum_comp, ← (ghostEquiv S).sum_comp
      (fun σ => spinWeight (wired S) (fun _ => β) σ)]
  simp only [Fintype.sum_prod_type, plusWeight_eq, ghost_zero, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  exact (mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)).symm

end
end IsingLattice
