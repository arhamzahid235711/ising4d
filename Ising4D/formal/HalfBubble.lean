import Ising4D.formal.InfraredSum
import Ising4D.formal.ChargeTransport

/-!
# An ordered half of the translated spin bubble

Inversion suffices for each squared factor separately. Translation
can put the two factors on different sides of a coordinate hyperplane,
but the disagreement has an elementary strip bound in four dimensions.
No derivative estimate for the spin kernel is needed in this argument.
-/

namespace IsingLattice.Charges

open Finset Filter
open scoped Classical
noncomputable section

variable {β C : ℝ} {R L r : ℕ} {i : Fin 4}

def strip (i : Fin 4) (L R : ℕ) : Finset Site :=
  Fintype.piFinset fun j : Fin 4 =>
    if j = i then Icc (-(L : ℤ)) (L : ℤ) else Icc (-(R : ℤ)) (R : ℤ)

theorem strip_card (i : Fin 4) (L R : ℕ) :
    (strip i L R).card = (2*L+1)*(2*R+1)^3 := by
  rw [strip,Fintype.card_piFinset]
  have hi (n : ℕ) : (Icc (-(n : ℤ)) (n : ℤ)).card = 2*n+1 := by
    rw [Int.card_Icc]
    omega
  rw [← mul_prod_erase _ _ (mem_univ i)]
  simp only [if_true,eq_self_iff_true,hi]
  congr 1
  have he (j) (hj : j ∈ univ.erase i) :
      (if j = i then Icc (-(L : ℤ)) (L : ℤ) else Icc (-(R : ℤ)) (R : ℤ)).card = 2*R+1 := by
    rw [if_neg (mem_erase.mp hj).1,hi]
  rw [prod_congr rfl he,prod_const,card_erase_of_mem (mem_univ i)]
  rfl

theorem strip_member {x : Site} (hx : x ∈ box R) (hl : (x i).natAbs ≤ L) :
    x ∈ strip i L R := by
  refine Fintype.mem_piFinset.mpr fun j => ?_
  by_cases h : j = i
  · rw [h,if_pos rfl,mem_Icc]
    omega
  · rw [if_neg h,mem_Icc]
    exact mem_box.mp hx j

theorem strip_shell (hβ : 0 ≤ β) (hIR : InfraredMajorant β C)
    (hr : 0 < R) (K : Finset Site)
    (hk : ∀ x ∈ K, x ∉ box R ∧ x ∈ box (2*R) ∧ (x i).natAbs ≤ L) :
    (R : ℝ) * ∑ x ∈ K, (G β x)^2 ≤ 125*C^2*(2*(L : ℝ)+1) := by
  have hr' : (0:ℝ) < R := by exact_mod_cast hr
  have hc : (K.card : ℝ) ≤ (2*(L : ℝ)+1)*(5*(R : ℝ))^3 := by
    have hu : K ⊆ strip i L (2*R) :=
      fun x hx => strip_member (hk x hx).2.1 (hk x hx).2.2
    have hn := card_le_card hu
    rw [strip_card] at hn
    have hn' : K.card ≤ (2*L+1)*(5*R)^3 :=
      hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    exact_mod_cast hn'
  rw [← mul_le_mul_left (show 0 < (R : ℝ)^3 by positivity),← mul_assoc,mul_sum]
  calc
    _ ≤ ∑ _x ∈ K, C^2 := by
      refine sum_le_sum fun x hx => ?_
      rw [show (R : ℝ)^3 * R = ((R : ℝ)^2)^2 by ring,← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (G_nonneg hβ _))
        (hIR.outside hβ (hk x hx).1) _
    _ = _ := sum_const _ |>.trans (nsmul_eq_mul _ _)
    _ ≤ ((2*(L : ℝ)+1)*(5*(R : ℝ))^3) * C^2 :=
      mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = _ := by ring

private theorem strip_tail_aux (hβ : 0 ≤ β) (hIR : InfraredMajorant β C)
    (n : ℕ) (hr : 0 < R) (K : Finset Site) (hsub : K ⊆ box (R+n))
    (hk : ∀ x ∈ K, x ∉ box R ∧ (x i).natAbs ≤ L) :
    (R : ℝ) * ∑ x ∈ K, (G β x)^2 ≤ 250*C^2*(2*(L : ℝ)+1) := by
  induction n generalizing R K with
  | zero =>
    have he : K = ∅ := eq_empty_of_forall_not_mem fun x hx => (hk x hx).1 (hsub hx)
    rw [he,sum_empty,mul_zero]
    positivity
  | succ n ih =>
    let S := K ∩ box (2*R)
    have hs : S ⊆ K := inter_subset_left
    have hnear := strip_shell (L := L) (i := i) hβ hIR hr S fun x hx =>
      ⟨(hk x (hs hx)).1,(mem_inter.mp hx).2,(hk x (hs hx)).2⟩
    have hf : K \ S ⊆ box (2*R+n) := sdiff_subset.trans (hsub.trans (box_mono (by omega)))
    have hfar := ih (by omega : 0 < 2*R) _ hf (fun x hx =>
      ⟨fun h => (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,h⟩),
        (hk x (mem_sdiff.mp hx).1).2⟩)
    rw [← sum_sdiff hs, mul_add]
    push_cast at hfar
    linarith only [hnear,hfar]

theorem strip_tail (hβ : 0 ≤ β) (hIR : InfraredMajorant β C)
    (hr : 0 < R) (K : Finset Site) (hk : ∀ x ∈ K, x ∉ box R ∧ (x i).natAbs ≤ L) :
    (∑ x ∈ K, (G β x)^2) ≤ 250*C^2*(2*(L : ℝ)+1) / R := by
  obtain ⟨n,hn⟩ := (tendsto_box.eventually (eventually_ge_atTop K)).exists
  rw [le_div_iff₀ (show 0 < (R : ℝ) by exact_mod_cast hr),mul_comm]
  exact strip_tail_aux hβ hIR n hr K (Subset.trans hn (box_mono (by omega))) hk

theorem squared_outside (hβ : 0 ≤ β) (hs : Summable (G β)) (K : Finset Site)
    (hk : ∀ x ∈ K, x ∉ box r) :
    (∑ x ∈ K, (G β x)^2) ≤ infiniteBubble β - bubble (G β) r := by
  have hd : Disjoint K (box r) := disjoint_left.mpr hk
  rw [le_sub_iff_add_le,bubble,← sum_union hd]
  exact (G_sq_summable hβ hs).sum_le_tsum _ (fun _ _ => sq_nonneg _)

theorem squared_band (K : Finset Site) (hk : ∀ x ∈ K, x ∉ box r ∧ x ∈ box R)
    (hr : r ≤ R) (β : ℝ) :
    (∑ x ∈ K, (G β x)^2) ≤ bubble (G β) R - bubble (G β) r := by
  have hu : K ⊆ box R \ box r := fun x hx => mem_sdiff.mpr (hk x hx).symm
  rw [le_sub_iff_add_le]
  exact (add_le_add_right (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => sq_nonneg _)) _).trans_eq
    (sum_sdiff (box_mono hr))

def reflected (K : Finset Site) : Finset Site := K.map (Equiv.neg Site).toEmbedding

theorem squared_half (hβ : 0 ≤ β) (hs : Summable (G β)) (K : Finset Site)
    (hk : ∀ x ∈ K, x ∉ box r ∧ -x ∉ K) :
    (∑ x ∈ K, (G β x)^2) ≤ (infiniteBubble β - bubble (G β) r)/2 := by
  have hd : Disjoint K (reflected K) := by
    refine disjoint_left.mpr fun x hx h => ?_
    obtain ⟨y,hy,rfl⟩ := mem_map.mp h
    exact (hk y hy).2 hx
  have hu : ∀ x ∈ K ∪ reflected K, x ∉ box r := by
    intro x hx
    rcases mem_union.mp hx with hl|hr
    · exact (hk x hl).1
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hr
    change -y ∉ box r
    rw [← maxRadius_le,maxRadius_neg]
    exact mt maxRadius_le.mp (hk y hy).1
  have h := squared_outside hβ hs _ hu
  rw [sum_union hd,reflected,sum_map] at h
  simp only [Equiv.toEmbedding_apply,Equiv.neg_apply,G_neg hβ] at h
  linarith only [h]

/-- The part of the shifted half-space that can meet its own negative
lies in a coordinate strip. The same condition also covers a genuine
unshifted half-space. -/
theorem shifted_half (hβ : 0 ≤ β) (hs : Summable (G β)) (hIR : InfraredMajorant β C)
    (hr : r ≤ R) (hR : 0 < R) (K : Finset Site)
    (hk : ∀ x ∈ K, x ∉ box r) (hover : ∀ x ∈ K, -x ∈ K → (x i).natAbs ≤ L) :
    (∑ x ∈ K, (G β x)^2) ≤ (infiniteBubble β - bubble (G β) r)/2 +
      (bubble (G β) R - bubble (G β) r) + 250*C^2*(2*(L : ℝ)+1)/R := by
  let D := K.filter fun x => -x ∉ K
  have hd : D ⊆ K := filter_subset _ _
  have hmain := squared_half hβ hs D (r := r) fun x hx =>
    ⟨hk x (hd hx),fun h => (mem_filter.mp hx).2 (hd h)⟩
  have hi (x : Site) (hx : x ∈ K \ D) : (x i).natAbs ≤ L := by
    obtain ⟨hx1,hx2⟩ := mem_sdiff.mp hx
    exact hover x hx1 (by_contra fun h => hx2 (mem_filter.mpr ⟨hx1,h⟩))
  let N := (K \ D) ∩ box R
  have hn : N ⊆ K \ D := inter_subset_left
  have hnear := squared_band N (R := R)
    (fun x hx => ⟨hk x (mem_sdiff.mp (hn hx)).1,(mem_inter.mp hx).2⟩) hr β
  have hfar := strip_tail hβ hIR hR ((K \ D) \ N) (i := i) (L := L)
    fun x hx => ⟨fun h => (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,h⟩),
      hi x (mem_sdiff.mp hx).1⟩
  rw [← sum_sdiff hd,← sum_sdiff hn]
  linarith only [hmain,hnear,hfar]

theorem product_sq (β : ℝ) (a : Site) (K : Finset Site) :
    2 * poles β a K ≤ (∑ z ∈ K, G β z ^ 2) +
      ∑ z ∈ shiftCluster (-a) K, G β z ^ 2 := by
  rw [poles,mul_sum,shiftCluster_apply,sum_map,← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [shift_apply,← sub_eq_add_neg]
  linarith only [sq_nonneg (G β z - G β (z-a))]

theorem poles_band (β : ℝ) (a : Site) (K : Finset Site) (hr : r ≤ R)
    (hk : ∀ z ∈ K, (z ∉ box r ∧ z ∈ box R) ∧ (z-a ∉ box r ∧ z-a ∈ box R)) :
    poles β a K ≤ bubble (G β) R - bubble (G β) r := by
  have h0 := squared_band K (fun z hz => (hk z hz).1) hr β
  have h1 : ∀ x ∈ shiftCluster (-a) K, x ∉ box r ∧ x ∈ box R := by
    intro x hx
    rw [shiftCluster_apply] at hx
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
    rw [shift_apply,← sub_eq_add_neg]
    exact (hk z hz).2
  linarith only [h0,squared_band _ h1 hr β,product_sq β a K]

def halfBudget (β C : ℝ) (L r R : ℕ) : ℝ :=
  (infiniteBubble β - bubble (G β) r)/2 +
      (bubble (G β) R - bubble (G β) r) + 250*C^2*(2*(L : ℝ)+1)/R

theorem poles_half (hβ : 0 ≤ β) (hs : Summable (G β)) (hIR : InfraredMajorant β C)
    (hr : r ≤ R) (hR : 0 < R) (a : Site) (ha : a ∈ box L) (K : Finset Site)
    (hk : ∀ z ∈ K, z ∉ box r ∧ z-a ∉ box r)
    (hdir : (∀ z ∈ K, z i ≤ 0) ∨ (∀ z ∈ K, 0 ≤ z i)) :
    poles β a K ≤ halfBudget β C L r R := by
  have h0 (z) (hz : z ∈ K) (hn : -z ∈ K) : (z i).natAbs ≤ L := by
    rcases hdir with h|h <;> have he := h z hz <;> have he' := h (-z) hn <;>
      simp only [Pi.neg_apply] at he' <;> omega
  have hshift (x) (hx : x ∈ shiftCluster (-a) K) : x + a ∈ K := by
    rw [shiftCluster_apply] at hx
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
    simpa only [shift_apply,neg_add_cancel_right] using hz
  have h1 (x) (hx : x ∈ shiftCluster (-a) K)
      (hn : -x ∈ shiftCluster (-a) K) : (x i).natAbs ≤ L := by
    have huv := mem_box.mp ha i
    rcases hdir with h|h <;> have he := h _ (hshift x hx) <;>
      have he' := h _ (hshift _ hn) <;>
      simp only [Pi.add_apply,Pi.neg_apply] at he he' <;> omega
  have hx (x) (h : x ∈ shiftCluster (-a) K) : x ∉ box r := by
    simpa only [add_sub_cancel_right] using (hk _ (hshift x h)).2
  unfold halfBudget
  linarith only [product_sq β a K,
    shifted_half hβ hs hIR hr hR K (fun z hz => (hk z hz).1) h0,
    shifted_half hβ hs hIR hr hR _ hx h1]

attribute [local instance 2000] siteOrder
local instance (priority := 3000) : LT Site := siteOrder.toLT
local instance (priority := 3000) : DecidableLT Site := siteOrder.toDecidableLT

theorem ordered_half (hβ : 0 ≤ β) (hs : Summable (G β)) (hIR : InfraredMajorant β C)
    (hr : r ≤ R) (hR : 0 < R) (a : Site) (ha : a ∈ box L) (K : Finset Site)
    (hk : ∀ z ∈ K, z ∉ box r ∧ z-a ∉ box r)
    (hdir : (∀ z ∈ K, z < 0) ∨ (∀ z ∈ K, 0 < z)) :
    poles β a K ≤ halfBudget β C L r R := by
  have h (x y : Site) (hxy : x < y) : x 0 ≤ y 0 := by
    obtain ⟨j,hj,hj'⟩ := hxy
    by_cases hz : j = 0
    · exact hz ▸ hj'.le
    · exact (hj 0 (Fin.pos_of_ne_zero hz)).le
  refine poles_half (i := 0) hβ hs hIR hr hR a ha K hk ?_
  exact hdir.imp (fun hc z hz => h z 0 (hc _ hz)) (fun hc z hz => h 0 z (hc _ hz))

end
end IsingLattice.Charges
