import Ising4D.formal.AGSum
import Ising4D.formal.FreeDisconnection
import Ising4D.formal.EndpointMass
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Passing the endpoint masses in the deleted-set inequality to the lattice

The directed parameter is the finite set S of sites with free boundary.
All four labels are tested before the source strings are formed. The
finite mass is zero if any of them is missing. A product of two translated
infinite-volume rows controls the resulting double sum.
-/

namespace IsingLattice.AG

noncomputable section

open CurrentSwitch IsingCurrent Finset Filter
open scoped Topology

/-- Finite endpoint mass, zero if any terminal is absent. -/
def restrictedJ (β : ℝ) (u v : Site) (S : Finset Site) (p : Site × Site) : ℝ :=
  if u ∈ S ∧ p.1 ∈ S ∧ v ∈ S ∧ p.2 ∈ S then finiteJ S β u p.1 v p.2 else 0

def mass (β : ℝ) (S : Finset Site) (u v : Site) : ℝ :=
  ∑' p, restrictedJ β u v S p

/-- Rooted susceptibility used only for sets eventually containing 0. -/
def rooted (β : ℝ) (S : Finset Site) : ℝ :=
  ∑ x ∈ S, finiteCorr S β (pair 0 x)

variable {β : ℝ}

theorem mass_in (hβ : 0 ≤ β) (S : Finset Site) (u v : S) :
    mass β S u v = finiteJTotal (spinGraph S) (fun _ => β) u v := by
  have hs (p : Site × Site) (hp : p ∉ S ×ˢ S) : restrictedJ β u v S p = 0 := by
    unfold restrictedJ
    exact if_neg fun h => hp (mem_product.mpr ⟨h.2.1,h.2.2.2⟩)
  rw [mass, tsum_eq_sum hs, sum_product, finiteJTotal, ← sum_coe_sort]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_coe_sort]
  refine sum_congr rfl fun y _ => ?_
  rw [restrictedJ, if_pos ⟨u.property, x.property, v.property, y.property⟩]
  exact finiteJ_eq S hβ u x v y

theorem mass_nonneg (hβ : 0 ≤ β) (S : Finset Site) (u v : Site) :
    0 ≤ mass β S u v := by
  refine tsum_nonneg fun p => ?_
  unfold restrictedJ
  split
  next h => exact finiteJ_nonneg S hβ h.1 h.2.1 h.2.2.1 h.2.2.2
  next => exact le_rfl

theorem restrictedJ_bound (hβ : 0 ≤ β) (u v : Site) (S : Finset Site) (p : Site × Site) :
    ‖restrictedJ β u v S p‖ ≤ G β (p.1-u) * G β (p.2-v) := by
  rw [Real.norm_eq_abs]
  unfold restrictedJ
  split
  next h =>
    rw [abs_of_nonneg (finiteJ_nonneg S hβ h.1 h.2.1 h.2.2.1 h.2.2.2)]
    exact finiteJ_le S hβ le_rfl h.1 h.2.1 h.2.2.1 h.2.2.2
  next =>
    rw [abs_zero]
    exact mul_nonneg (G_nonneg hβ _) (G_nonneg hβ _)

theorem mass_majorant (hs : Summable (G β)) (u v : Site) :
    Summable (fun p : Site × Site => G β (p.1-u) * G β (p.2-v)) :=
  (hasSum_real_mul (G_row_summable hs u).hasSum (G_row_summable hs v).hasSum).summable

theorem mass_le (hβ : 0 ≤ β) (hs : Summable (G β)) (S : Finset Site) (u v : Site) :
    mass β S u v ≤ (chi β)^2 := by
  have hm := mass_majorant hs u v
  have h := restrictedJ_bound hβ u v S
  have hsum := Summable.of_norm_bounded _ hm h
  refine (hsum.tsum_le_tsum (fun p => (Real.le_norm_self _).trans (h p)) hm).trans_eq ?_
  rw [← (G_row_summable hs u).tsum_mul_tsum (G_row_summable hs v) hm, G_row_tsum, G_row_tsum, sq]

theorem restrictedJ_tendsto (hβ : 0 ≤ β) (u v : Site) (p : Site × Site) :
    Tendsto (fun S => restrictedJ β u v S p) atTop (𝓝 (J β u p.1 v p.2)) := by
  apply (finiteJ_tendsto hβ u p.1 v p.2).congr'
  filter_upwards [eventually_site u, eventually_site p.1, eventually_site v, eventually_site p.2]
    with S hu hx hv hy
  exact (if_pos ⟨hu,hx,hv,hy⟩).symm

theorem translate_mass (hβ : 0 ≤ β) (u v : Site) :
    (∑' p : Site × Site, J β u p.1 v p.2) =
    Endpoint.testMass (J β) (fun _ => 1) (v-u) := by
  let e := Equiv.prodCongr (Equiv.subRight u) (Equiv.subRight u)
  rw [Endpoint.testMass, ← e.tsum_eq (Endpoint.tested (J β) (fun _ => 1) (v-u))]
  refine tsum_congr fun ⟨x,y⟩ => ?_
  change J β u x v y = 1 * J β 0 (x-u) (v-u) (y-u)
  rw [one_mul, J_recenter hβ u x v y]

theorem mass_tendsto (hβ : 0 ≤ β) (hs : Summable (G β)) (u v : Site) :
    Tendsto (fun S => mass β S u v) atTop
      (𝓝 (Endpoint.testMass (J β) (fun _ => 1) (v-u))) := by
  rw [← translate_mass hβ u v]
  exact tendsto_tsum_of_dominated_convergence (f := restrictedJ β u v)
    (mass_majorant hs u v) (restrictedJ_tendsto hβ u v)
    (Eventually.of_forall (restrictedJ_bound hβ u v))

theorem rooted_eq (S : Finset Site) (h0 : (0 : Site) ∈ S) :
    rooted β S = finiteChi (spinGraph S) (fun _ => β) ⟨0,h0⟩ := by
  rw [rooted, finiteChi, ← sum_coe_sort]
  exact sum_congr rfl fun x _ => finiteCorr_embed_pair S β ⟨0,h0⟩ x

theorem rooted_tendsto (hβ : 0 ≤ β) (hs : Summable (G β)) :
    Tendsto (rooted β) atTop (𝓝 (chi β)) := by
  let f := fun (S : Finset Site) x => if x ∈ S then finiteCorr S β (pair 0 x) else 0
  have hf : (fun S => ∑' x, f S x) = rooted β := by
    funext S
    have h (x : Site) (hx : x ∉ S) : f S x = 0 := if_neg hx
    rw [tsum_eq_sum h, rooted]
    exact sum_congr rfl fun x hx => if_pos hx
  rw [← hf]
  apply tendsto_tsum_of_dominated_convergence (f := f) hs
  · intro x
    apply (finiteCorr_tendsto hβ (pair 0 x)).congr'
    filter_upwards [eventually_site x] with S hx
    exact (if_pos hx).symm
  · refine Eventually.of_forall fun S x => ?_
    rw [Real.norm_eq_abs]
    unfold f
    split
    · rw [abs_of_nonneg (finiteCorr_nonneg S hβ _)]
      exact finiteCorr_le S hβ _
    · rw [abs_zero]
      exact G_nonneg hβ _

theorem row_le (hβ : 0 ≤ β) (hs : Summable (G β)) (S : Finset Site) (x : S) :
    finiteChi (spinGraph S) (fun _ => β) x ≤ chi β := by
  rw [finiteChi, ← G_row_tsum β x]
  calc
    _ ≤ ∑ y : S, G β (y.val-x.val) := by
      refine sum_le_sum fun y _ => ?_
      rw [← finiteCorr_embed_pair]
      exact finiteCorr_pair_le S hβ le_rfl x y
    _ = ∑ y ∈ S, G β (y-x.val) := sum_coe_sort S (fun y => G β (y-x.val))
    _ ≤ _ := (G_row_summable hs x).sum_le_tsum S (fun _ _ => G_nonneg hβ _)

theorem bubble_le (hβ : 0 ≤ β) (hs : Summable (G β)) (S : Finset Site)
    (h0 : (0 : Site) ∈ S) :
    finiteBubble (spinGraph S) (fun _ => β) ⟨0,h0⟩ ≤ infiniteBubble β := by
  rw [finiteBubble, infiniteBubble]
  calc
    _ ≤ ∑ y : S, G β y.val ^ 2 := by
      refine sum_le_sum fun y _ => ?_
      rw [← finiteCorr_embed_pair]
      exact pow_le_pow_left₀ (finiteCorr_nonneg S hβ _) (finiteCorr_le S hβ _) 2
    _ = ∑ y ∈ S, G β y ^ 2 := sum_coe_sort S (fun y => G β y ^ 2)
    _ ≤ _ := (G_sq_summable hβ hs).sum_le_tsum S (fun _ _ => sq_nonneg _)

end
end IsingLattice.AG
