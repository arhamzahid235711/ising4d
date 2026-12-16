import Ising4D.formal.HalfBubble
import Ising4D.formal.InfraredShell
import Ising4D.formal.PalmEstimate

/-!
# Exceptional positions in a shifted bubble

The charge cutoff needs an absolute pole budget, before any gain
from the price. The two near balls, the exterior, a boundary band and
an exceptionally small shifted correlation are controlled separately.
All estimates concern finite subsums and remain valid on arbitrary
subsets of the indicated bad sets.
-/

namespace IsingLattice.Charges
noncomputable section

open Finset
open scoped Classical

variable {β I δ ε ξ : ℝ} {a : Site} {r R N L W D P n : ℕ}

def Discard (β : ℝ) (a : Site) (A : Site → Prop) (δ : ℝ) : Prop :=
  ∀ K : Finset Site, (∀ z ∈ K, A z) → poles β a K ≤ δ

theorem Discard.join {A B : Site → Prop} (ha : Discard β a A δ) (hb : Discard β a B ε) :
    Discard β a (fun z => A z ∨ B z) (δ+ε) := by
  intro K hk
  let T := K.filter A
  have h1 := ha T (fun z hz => (mem_filter.mp hz).2)
  have h2 := hb (K \ T) (fun z hz => (hk z (mem_sdiff.mp hz).1).resolve_left
    fun he => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,he⟩))
  rw [add_comm,poles,← sum_sdiff (filter_subset A K)]
  exact add_le_add h2 h1

theorem Discard.turn {A : Site → Prop} (h : Discard β a A δ) (hβ : 0 ≤ β) :
    Discard β a (fun z => A (a-z)) δ := by
  intro K hk
  let U := K.map (Equiv.subLeft a).toEmbedding
  have hu : ∀ z ∈ U, A z := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    exact hk x hx
  refine le_trans (le_of_eq ?_) (h U hu)
  unfold U
  rw [poles,poles,sum_map]
  refine sum_congr rfl fun z _ => ?_
  change _ = G β (a-z-a) * G β (a-z)
  rw [show a-z-a = -z by abel,G_neg hβ,← neg_sub z a,G_neg hβ,mul_comm]

theorem inverse_shell {r : ℕ} (hr : 0 < r) :
    (∑ z ∈ box (2*r) \ box r, ((1+(maxRadius z:ℝ))^2)⁻¹ ^ 2) ≤ 625 := by
  let K := box (2*r) \ box r
  have hp : 0 < (r : ℝ) := by exact_mod_cast hr
  have hc : (K.card : ℝ) ≤ (5*(r:ℝ))^4 := by
    have h1 : K.card ≤ (box (2*r)).card := card_le_card sdiff_subset
    rw [box_card] at h1
    exact_mod_cast h1.trans (Nat.pow_le_pow_left (show 2*(2*r)+1 ≤ 5*r by omega) _)
  rw [← mul_le_mul_left (show 0 < (r : ℝ)^4 by positivity),mul_sum]
  calc
    _ ≤ ∑ _z ∈ K, (1 : ℝ) := by
      refine sum_le_sum fun z hz => ?_
      have h1 : r ≤ maxRadius z := (lt_of_not_ge (fun h =>
        (mem_sdiff.mp hz).2 (maxRadius_le.mp h))).le
      have h2 : (r : ℝ) ≤ 1 + maxRadius z :=
        (Nat.cast_le.mpr h1).trans (le_add_of_nonneg_left zero_le_one)
      rw [inv_pow,← pow_mul,mul_inv_le_iff₀ (by positivity),one_mul]
      exact pow_le_pow_left₀ hp.le h2 4
    _ = (K.card : ℝ) := by simp
    _ ≤ (5*(r:ℝ))^4 := hc
    _ = _ := by ring

theorem inverse_dyadic (n : ℕ) :
    (∑ z ∈ box (2^n), ((1+(maxRadius z:ℝ))^2)⁻¹ ^ 2) ≤ 81 + 625*(n:ℝ) := by
  induction n with
  | zero =>
    have h : (∑ z ∈ box 1, ((1+(maxRadius z:ℝ))^2)⁻¹ ^ 2) ≤ ∑ _z ∈ box 1, (1 : ℝ) := by
      refine sum_le_sum fun z _ => ?_
      rw [inv_pow,← pow_mul]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))
    simpa [box_card] using h
  | succ n ih =>
    rw [pow_succ',Nat.cast_succ,← sum_sdiff (box_mono (show 2^n ≤ 2*2^n by omega))]
    linarith only [ih,inverse_shell (pow_pos (by decide : 0 < (2:ℕ)) n)]

def nearBudget (I : ℝ) (R P : ℕ) : ℝ :=
  I / (P:ℝ)^2 * (I*(1+40*(R:ℝ)*(R+1)))

theorem discard_near (hβ : 0 ≤ β) (hir : InfraredMajorant β I)
    (hp : 0 < P) (ha : R+P < maxRadius a) :
    Discard β a (fun z => z ∈ box R) (nearBudget I R P) := by
  have hI := zero_le_one.trans (hir.one_le hβ)
  intro K hk
  have hs : K ⊆ box R := fun _ h => hk _ h
  have hp' : 0 < (P : ℝ)^2 := by positivity
  calc
    poles β a K ≤ ∑ z ∈ K, I / (P:ℝ)^2 * G β z := by
      refine sum_le_sum fun z hz => mul_le_mul_of_nonneg_right ?_ (G_nonneg hβ _)
      have hf : z-a ∉ box P := by
        intro h
        have hm := maxRadius_le.mpr (hk z hz)
        have hl := maxRadius_le.mpr h
        have ht := maxRadius_triangle 0 z a
        rw [sub_zero,sub_zero,maxRadius_symm a z] at ht
        omega
      rw [le_div_iff₀ hp',mul_comm]
      exact hir.outside hβ hf
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => G_nonneg hβ _)).trans (infrared_box hβ hir R))
        (div_nonneg hI hp'.le)

theorem discard_far (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (a : Site) (hN : 0 < N) :
    Discard β a (fun z => z ∉ box N) (I/(N:ℝ)^2 * chi β) := by
  have hI := zero_le_one.trans (hir.one_le hβ)
  have hp : 0 < (N:ℝ)^2 := by positivity
  intro K hk
  calc
    poles β a K ≤ ∑ z ∈ K, I/(N:ℝ)^2 * G β (z-a) := by
      refine sum_le_sum fun z hz => ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (G_nonneg hβ _)
      rw [le_div_iff₀ hp,mul_comm]
      exact hir.outside hβ (hk z hz)
    _ ≤ _ := by
      rw [← mul_sum,← G_row_tsum β a]
      exact mul_le_mul_of_nonneg_left
        ((G_row_summable hs a).sum_le_tsum _ (fun _ _ => G_nonneg hβ _)) (div_nonneg hI hp.le)

theorem discard_strip (hβ : 0 ≤ β) (hir : InfraredMajorant β I)
    (hd : 0 < D) (hr : r ≤ W) (ha : maxRadius a + D ≤ W) :
    Discard β a (fun z => z ∈ radialBand W (W+r))
      (1000*(r:ℝ)*(W:ℝ)^3 * (I/(D:ℝ)^2)^2) := by
  have hw : 0 < W := by omega
  have hp : 0 < (D:ℝ)^2 := by positivity
  have hv (x : Site) (h : D < maxRadius x) : G β x ≤ I/(D:ℝ)^2 := by
    rw [le_div_iff₀ hp,mul_comm]
    exact hir.outside hβ (fun hx => (not_le.mpr h) (maxRadius_le.mpr hx))
  intro K hk
  have hc := (Nat.cast_le.mpr (card_le_card (show K ⊆ radialBand W (W+r) from
    fun _ he => hk _ he))).trans (PalmEstimate.band_card hw hr)
  calc
    poles β a K ≤ ∑ _z ∈ K, (I/(D:ℝ)^2)^2 := by
      refine sum_le_sum fun z hz => ?_
      have hu : W < maxRadius z := not_le.mp fun h => (mem_sdiff.mp (hk z hz)).2 (maxRadius_le.mp h)
      have ht := maxRadius_triangle 0 a z
      rw [sub_zero,sub_zero] at ht
      rw [sq]
      exact mul_le_mul (hv (z-a) (by omega)) (hv z (by omega)) (G_nonneg hβ _)
        (div_nonneg (zero_le_one.trans (hir.one_le hβ)) hp.le)
    _ = (K.card : ℝ) * (I/(D:ℝ)^2)^2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg _)

theorem discard_weak (hβ : 0 ≤ β) (hs : Summable (G β)) (hξ : 0 ≤ ξ) (a : Site)
    (hN : N ≤ 2^n) :
    Discard β a (fun z => z-a ∈ box N ∧ G β (z-a) * (1+(maxRadius (z-a):ℝ))^2 < ξ)
      (ξ/2 * (81 + 625*(n:ℝ) + infiniteBubble β)) := by
  intro K hk
  let f (z : Site) := ((1+(maxRadius z:ℝ))^2)⁻¹
  have hT : K.map (Equiv.subRight a).toEmbedding ⊆ box (2^n) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
    exact box_mono hN (hk z hz).1
  have hs1 : (∑ z ∈ K, f (z-a)^2) ≤ 81 + 625*(n:ℝ) := by
    have h := (sum_le_sum_of_subset_of_nonneg hT
      (f := fun z => f z ^ 2) (fun _ _ _ => sq_nonneg _)).trans (inverse_dyadic n)
    rw [sum_map] at h
    exact h
  have hs2 := (G_sq_summable hβ hs).sum_le_tsum K (fun _ _ => sq_nonneg _)
  calc
    poles β a K ≤ ∑ z ∈ K, ξ/2 * (f (z-a)^2 + G β z ^ 2) := by
      refine sum_le_sum fun z hz => ?_
      have he : G β (z-a) ≤ ξ * f (z-a) := by
        unfold f
        rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
        exact (hk z hz).2.le
      refine (mul_le_mul_of_nonneg_right he (G_nonneg hβ _)).trans ?_
      rw [mul_assoc,div_mul_eq_mul_div]
      have ht : f (z-a)*G β z ≤ (f (z-a)^2+G β z^2)/2 := by
        linarith only [sq_nonneg (f (z-a)-G β z)]
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ht hξ
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add hs1 hs2) (by positivity)

end
end IsingLattice.Charges
