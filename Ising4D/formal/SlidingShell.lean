import Ising4D.formal.SlidingTransverse
import Ising4D.formal.PalmSpin
import Ising4D.formal.PlaneMass

/-!
# Summing a transverse difference

A near box uses an absolute axial bound at radius r. At larger
transverse distances the second difference supplies the summable
geometric factor. Only a bound on normalized spin sums at integer
multiples of r appears in the far coefficient.
-/

namespace IsingLattice.Sliding

open Finset Filter
open scoped Classical Topology
noncomputable section

variable {β : ℝ} {r p k m : ℕ}

open PalmEstimate Spectral

variable {U : ℝ} {x : Site}

def Upper (β : ℝ) (r : ℕ) (U : ℝ) : Prop :=
  ∀ k : ℕ, normalizedSpin β (k*r) ≤ U

theorem Upper.nonneg (h : Upper β r U) (hβ : 0 ≤ β) : 0 ≤ U :=
  (spin_nonneg hβ _).trans (h 1)

theorem axis_average (hβ : 0 ≤ β) (hr : 0 < r) :
    (r:ℝ)^2 * G β (axis (4*r)) ≤ normalizedSpin β r := by
  have hs : ∑ _x ∈ box r, G β (axis (4*r)) ≤ spinSum β r :=
    sum_le_sum fun x hx => (mms_lower hβ x _ (l1_le_of_mem_box hx)).2
  rw [sum_const,nsmul_eq_mul] at hs
  have hc : (r:ℝ)^4 ≤ (box r).card := by
    rw [box_card]
    exact_mod_cast Nat.pow_le_pow_left (show r ≤ 2*r+1 by omega) 4
  rw [normalizedSpin,le_div_iff₀ (by positivity)]
  linarith only [hs,mul_le_mul_of_nonneg_right hc (G_nonneg hβ (axis (4*r)))]

theorem drop_near (hβ : 0 ≤ β) (hr : 0 < r) (hx : x 0 = 0) :
    drop β r x ≤ 81*normalizedSpin β r/(r:ℝ)^2 := by
  have hu : r ≤ maxRadius (x+axis (2*r)) := by
    have h₁ := (mem_box.mp (maxRadius_le.mp (le_refl (maxRadius (x+axis (2*r)))))) 0
    simp [axis,hx] at h₁
    omega
  refine (sub_le_self _ (G_nonneg hβ _)).trans ?_
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact spin_pointwise hβ hr hu

theorem drop_far (hβ : 0 ≤ β) (hr : 0 < r) (hp : 0 < p) (h : Upper β r U)
    (hx : x 0 = 0) (ht : 16*p*r ≤ maxRadius x) :
    drop β r x ≤ 2*U/((p:ℝ)^4*(r:ℝ)^2) := by
  have h₁ := drop_le hβ hp hr hx ht
  have h₂ := (axis_average hβ (show 0 < p*r by positivity)).trans (h p)
  rw [← mul_assoc] at h₂
  push_cast at h₂
  rw [le_div_iff₀ (by positivity)]
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁
    (mul_nonneg (sq_nonneg (p:ℝ)) (sq_nonneg (r:ℝ)))]

def sliceSum (β : ℝ) (r d : ℕ) := ∑ x ∈ slice 0 d, drop β r x

theorem sliceSum_mono (hβ : 0 ≤ β) (r : ℕ) : Monotone (sliceSum β r) := by
  intro i j hij
  exact sum_le_sum_of_subset_of_nonneg (slice_mono 0 hij)
    fun _ hx _ => drop_nonneg hβ (mem_filter.mp hx).2 r

theorem slice_near (hβ : 0 ≤ β) (hr : 0 < r) (hp : 0 < p) :
    sliceSum β r (16*p*r) ≤ (r:ℝ) * (81*33^3*(p:ℝ)^3*normalizedSpin β r) := by
  let S := slice 0 (16*p*r)
  have hc : (S.card:ℝ) ≤ (33*(p:ℝ)*r)^3 := by
    unfold S
    rw [slice_card]
    have hm : 0 < p*r := by positivity
    exact_mod_cast Nat.pow_le_pow_left (show 2*(16*p*r)+1 ≤ 33*p*r by
      rw [mul_assoc 16,mul_assoc 33]; omega) 3
  have hn := spin_nonneg hβ r
  calc
    _ ≤ ∑ _x ∈ S, 81*normalizedSpin β r/(r:ℝ)^2 :=
      sum_le_sum fun _ hx => drop_near hβ hr (mem_filter.mp hx).2
    _ = (S.card:ℝ)*(81*normalizedSpin β r/(r:ℝ)^2) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (33*(p:ℝ)*r)^3*(81*normalizedSpin β r/(r:ℝ)^2) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← mul_div_assoc,div_eq_iff (by positivity)]; ring

theorem slice_far (hβ : 0 ≤ β) (hr : 0 < r) (hp : 0 < p) (h : Upper β r U) :
    sliceSum β r (32*p*r) - sliceSum β r (16*p*r) ≤
      2*65^3*U*(r:ℝ)/p := by
  let S := slice 0 (32*p*r) \ slice 0 (16*p*r)
  have hc : (S.card:ℝ) ≤ (65*(p:ℝ)*r)^3 := by
    have hv : S.card ≤ (slice 0 (32*p*r)).card := card_le_card sdiff_subset
    rw [slice_card] at hv
    have hm : 0 < p*r := by positivity
    exact_mod_cast hv.trans (Nat.pow_le_pow_left (show 2*(32*p*r)+1 ≤ 65*p*r by
      rw [mul_assoc 32,mul_assoc 65]; omega) 3)
  have he : sliceSum β r (32*p*r) - sliceSum β r (16*p*r) =
      ∑ x ∈ S, drop β r x := by
    exact (eq_sub_iff_add_eq.mpr (sum_sdiff (slice_mono 0
      (show 16*p*r ≤ 32*p*r by rw [mul_assoc,mul_assoc 32]; omega)))).symm
  have hn := h.nonneg hβ
  rw [he]
  calc
    _ ≤ ∑ _x ∈ S, 2*U/((p:ℝ)^4*(r:ℝ)^2) := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨ht,hx'⟩ := mem_sdiff.mp hx
      have hy := (mem_filter.mp ht).2
      have hm : ¬maxRadius x ≤ 16*p*r :=
        fun hh => hx' (mem_filter.mpr ⟨maxRadius_le.mp hh,hy⟩)
      exact drop_far hβ hr hp h hy (lt_of_not_ge hm).le
    _ = (S.card:ℝ)*(2*U/((p:ℝ)^4*(r:ℝ)^2)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (65*(p:ℝ)*r)^3*(2*U/((p:ℝ)^4*(r:ℝ)^2)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← mul_div_assoc,div_eq_div_iff (by positivity) (by positivity)]; ring

end
end IsingLattice.Sliding
