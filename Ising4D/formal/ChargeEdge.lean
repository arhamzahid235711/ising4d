import Ising4D.formal.ChargeWindow

/-!
# Terminal sums in one incident-bond contribution

Use the product of the two unperturbed lattice spin kernels as a
dominator. The two terminal weights may be different and may be signed.
-/

namespace IsingLattice.Charges
noncomputable section

open Finset Filter IsingCurrent CurrentSwitch IsingCurrent.Detector Cylinder Depleted
open scoped Classical Topology

variable {β u M N : ℝ} {S : Finset Site} {h k : Site → ℝ}

def edgeTerms (β u : ℝ) (F : Set Site) (d : ℕ) (a b : Site)
    (h k : Site → ℝ) (S : Finset Site) (q : Site × Site) : ℝ :=
  h q.1 * k q.2 * windowTerm β u F d a q.1 b q.2 S

def windowPrice (β u : ℝ) (F : Set Site) (d : ℕ) (a b : Site)
    (h k : Site → ℝ) (S : Finset Site) : ℝ :=
  ∑' q, edgeTerms β u F d a b h k S q

def freeWindowPrice (β u : ℝ) (F : Set Site) (d : ℕ) (a b : Site)
    (h k : Site → ℝ) : ℝ :=
  ∑' q : Site × Site, h q.1 * k q.2 * freeWindowTerm β u F d a q.1 b q.2

theorem windowPrice_eq (β u : ℝ) (F : Set Site) (d : ℕ) (p a b : S) (hp : p.val = 0)
    (h k : Site → ℝ) :
    windowPrice β u F d a.val b.val h k S =
    Price.nearby (spinGraph S) (pullback S F) (Price.incidentPath (spinGraph S) β p u)
      a b (fun x => h x.val) (fun y => k y.val) (spinRadius S) d := by
  have hs (q : Site × Site) (hq : q ∉ S ×ˢ S) : edgeTerms β u F d a.val b.val h k S q = 0 := by
    unfold edgeTerms windowTerm
    rw [if_neg (fun t => hq (mem_product.mpr ⟨t.1.2.1,t.1.2.2.2⟩)),mul_zero]
  rw [windowPrice,tsum_eq_sum hs,sum_product,Price.nearby,Price.localJ,
    ConnectedHit.average,← sum_coe_sort]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_coe_sort]
  refine sum_congr rfl fun y _ => ?_
  simp only [edgeTerms,windowTerm,a.property,x.property,b.property,y.property,
    true_and,detector_embed,varies_in β u F p hp,terminalWeight,pullback,Set.mem_setOf_eq]
  by_cases ha : a.val ∈ F ∨ x.val ∈ F
  · simp [ha]
  by_cases hb : b.val ∈ F ∨ y.val ∈ F
  · simp [hb]
  simp [ha,hb]

theorem edgeTerms_bound (hβ : 0 ≤ β) (hu : u ∈ Set.Icc 0 β)
    (F : Set Site) (d : ℕ) (a b : Site)
    (hh : ∀ x, |h x| ≤ M) (hk : ∀ x, |k x| ≤ N) (S : Finset Site) (q : Site × Site) :
    ‖edgeTerms β u F d a b h k S q‖ ≤ M * N * (G β (q.1-a) * G β (q.2-b)) := by
  have ht := windowTerm_bounds hβ hu F d a q.1 b q.2 S
  rw [edgeTerms,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg ht.1]
  have hm := (abs_nonneg _).trans (hh q.1)
  have hn := (abs_nonneg _).trans (hk q.2)
  exact mul_le_mul (mul_le_mul (hh _) (hk _) (abs_nonneg _) hm) ht.2 ht.1 (mul_nonneg hm hn)

theorem windowPrice_tendsto (hβ : 0 ≤ β) (hs : Summable (G β)) (hu : u ∈ Set.Icc 0 β)
    (F : Set Site) (d : ℕ) (a b : Site) (hh : ∀ x, |h x| ≤ M) (hk : ∀ x, |k x| ≤ N) :
    Tendsto (windowPrice β u F d a b h k) atTop (𝓝 (freeWindowPrice β u F d a b h k)) :=
  tendsto_tsum_of_dominated_convergence (f := edgeTerms β u F d a b h k)
    ((AG.mass_majorant hs a b).mul_left (M*N))
    (fun q => (windowTerm_tendsto hβ hu.1 F d a q.1 b q.2).const_mul _)
    (Eventually.of_forall (edgeTerms_bound hβ hu F d a b hh hk))

theorem windowPrice_bound (hβ : 0 ≤ β) (hs : Summable (G β)) (hu : u ∈ Set.Icc 0 β)
    (F : Set Site) (d : ℕ) (a b : Site) (hh : ∀ x, |h x| ≤ M) (hk : ∀ x, |k x| ≤ N)
    (S : Finset Site) : ‖windowPrice β u F d a b h k S‖ ≤ M*N*(chi β)^2 := by
  have hm := AG.mass_majorant hs a b
  have hd := hm.mul_left (M*N)
  have he := edgeTerms_bound hβ hu F d a b hh hk S
  have hf := Summable.of_norm_bounded _ hd he
  refine (norm_tsum_le_tsum_norm (summable_real_norm hf)).trans (((summable_real_norm hf).tsum_le_tsum he hd).trans_eq ?_)
  rw [tsum_mul_left,← (G_row_summable hs a).tsum_mul_tsum (G_row_summable hs b) hm,
    G_row_tsum,G_row_tsum,sq]

theorem windowPrice_nonneg (hβ : 0 ≤ β) (hu : u ∈ Set.Icc 0 β)
    (F : Set Site) (d : ℕ) (a b : Site) (hh : ∀ x, 0 ≤ h x) (hk : ∀ x, 0 ≤ k x)
    (S : Finset Site) : 0 ≤ windowPrice β u F d a b h k S :=
  tsum_nonneg fun q => mul_nonneg (mul_nonneg (hh q.1) (hk q.2))
    (windowTerm_bounds hβ hu F d a q.1 b q.2 S).1

end
end IsingLattice.Charges
