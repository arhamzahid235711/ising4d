import Ising4D.formal.ShiftedLeg

/-!
# Summable majorants for the later mark

A near ball pays its rescaled counting volume and one ordinary
bubble. In the exterior we retain one unaltered susceptibility
row. The weak-leg estimate uses two truncated inverse-square
kernels and one ordinary bubble.
-/

namespace IsingLattice.Charges.Shifted

noncomputable section

open Real Finset Narrow PalmEstimate Thermal Thermal.Physical
open scoped Classical

variable {t s : ℝ}

def volumeCost (p : ℕ) (x v : Site) : ℝ :=
  if v-x ∈ box p then ((p:ℝ)^4)⁻¹ else 0

def nearCost (t s : ℝ) (a x v : Site) : ℝ :=
  basic (betaC-s) a x v ^ 2 + volumeCost (radius 405 t) x v

def farCost (s : ℝ) (b y v : Site) : ℝ :=
  basic (betaC-s) b y v / chi (betaC-s)

def weakCost (s : ℝ) (a x b y v : Site) : ℝ :=
  weak (farRadius s ^ 2) a x v ^ 2 + basic (betaC-s) b y v ^ 2

def rejection (t s : ℝ) (a x b y v : Site) : ℝ :=
  nearCost t s a x v + farCost s b y v + weakCost s a x b y v

theorem near_nonneg (t s : ℝ) (a x v : Site) : 0 ≤ nearCost t s a x v := by
  unfold nearCost volumeCost
  split <;> positivity

theorem far_nonneg (h : Scale t s) (b y v : Site) : 0 ≤ farCost s b y v :=
  div_nonneg (basic_nonneg h.cut.subcritical.1 _ _ _)
    (chi_pos h.cut.subcritical.1 h.cut.subcritical.2.2).le

theorem weak_nonneg (s : ℝ) (a x b y v : Site) : 0 ≤ weakCost s a x b y v :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem rejection_nonneg (h : Scale t s) (a x b y v : Site) :
    0 ≤ rejection t s a x b y v :=
  add_nonneg (add_nonneg (near_nonneg _ _ _ _ _) (far_nonneg h _ _ _)) (weak_nonneg _ _ _ _ _ _)

theorem volume_cost_sum (H : Finset Site) (x : Site) {p : ℕ} (hp : 0 < p) :
    (∑ v ∈ H, volumeCost p x v) ≤ 81 := by
  let K := H.filter fun v => v-x ∈ box p
  have hl : K.map (Equiv.subRight x).toEmbedding ⊆ box p := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hz
    exact (mem_filter.mp hv).2
  have hm := card_le_card hl
  rw [card_map,box_card] at hm
  have hc : (K.card:ℝ) ≤ (3*(p:ℝ))^4 := by
    exact_mod_cast hm.trans (Nat.pow_le_pow_left (show 2*p+1 ≤ 3*p by omega) _)
  simp only [volumeCost,← sum_filter,sum_const,nsmul_eq_mul]
  rw [mul_inv_le_iff₀ (by positivity)]
  exact hc.trans_eq (by ring)

theorem square_sum (h : Scale t s) (H : Finset Site) (x : Site) :
    (∑ v ∈ H, G (betaC-s) (v-x)^2) ≤ T t^2 := by
  have hh := (G_sq_summable h.cut.subcritical.1 h.cut.subcritical.2.2).sum_le_tsum
    (H.map (Equiv.subRight x).toEmbedding) (fun _ _ => sq_nonneg _)
  rw [sum_map] at hh
  exact hh.trans h.time.clock

theorem small_sum (h : Scale t s) (H : Finset Site) (x : Site) :
    (∑ v ∈ H, smallLeg (farRadius s ^ 2) (v-x)^2) ≤ 2*T t^2 := by
  let K := H.filter fun v => v-x ∈ box (farRadius s ^ 2)
  have hw : farRadius s ^ 2 ≤ 2^(binCount s * 2) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (bin_cover h.cut).2 _
  have hl : K.map (Equiv.subRight x).toEmbedding ⊆ box (2^(binCount s * 2)) := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hz
    exact box_mono hw (mem_filter.mp hv).2
  have hm := (sum_le_sum_of_subset_of_nonneg hl
    (f := fun z => kernel z ^ 2) (fun _ _ _ => sq_nonneg _)).trans (inverse_dyadic _)
  rw [sum_map] at hm
  simp only [smallLeg,ite_pow,show (0:ℝ)^2 = 0 by norm_num,← sum_filter]
  refine hm.trans ?_
  push_cast
  linarith only [h.time.bins]

theorem double_square_sum {f g : Site → ℝ} {d : ℝ} {H : Finset Site}
    (hf : ∑ v ∈ H, f v^2 ≤ d) (hg : ∑ v ∈ H, g v^2 ≤ d) :
    (∑ v ∈ H, (f v+g v)^2) ≤ 4*d := by
  calc
    _ ≤ ∑ v ∈ H, (2*f v^2+2*g v^2) := sum_le_sum fun v _ => by
      linarith only [sq_nonneg (f v-g v)]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      linarith only [hf,hg]

theorem far_cost_sum (h : Scale t s) (H : Finset Site) (b y : Site) :
    (∑ v ∈ H, farCost s b y v) ≤ 2 := by
  have hβ := h.cut.subcritical.1
  have hs := h.cut.subcritical.2.2
  have hh (z : Site) : (∑ v ∈ H, G (betaC-s) (v-z)) ≤ chi (betaC-s) := by
    rw [← G_row_tsum _ z]
    exact (G_row_summable hs z).sum_le_tsum _ (fun _ _ => G_nonneg hβ _)
  unfold farCost basic
  rw [← Finset.sum_div,sum_add_distrib,div_le_iff₀ (chi_pos hβ hs)]
  linarith only [hh b,hh y]

theorem rejection_sum (h : Scale t s) (H : Finset Site) (a x b y : Site) :
    (∑ v ∈ H, rejection t s a x b y v) ≤ T t^3 := by
  have h₁ := double_square_sum (square_sum h H a) (square_sum h H x)
  have h₂ := double_square_sum (square_sum h H b) (square_sum h H y)
  have h₃ := double_square_sum (small_sum h H a) (small_sum h H x)
  have h₄ := volume_cost_sum H x h.small
  have h₅ := far_cost_sum h H b y
  simp only [rejection,nearCost,weakCost,basic,weak,sum_add_distrib]
  have hl := mul_le_mul_of_nonneg_right h.large (sq_nonneg (T t))
  have hu := h.large.trans (le_self_pow₀ h.time.one (by decide : 2 ≠ 0))
  linarith only [h₁,h₂,h₃,h₄,h₅,hl,hu]

end
end IsingLattice.Charges.Shifted
