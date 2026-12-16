import Ising4D.formal.RoughUpper
import Ising4D.formal.InfraredShell

/-!
# A fractional sum below the four-dimensional bubble exponent

The power 15/8 is chosen so that three copies of this estimate control
the 7/4 moment of χ G(X−Y) under the unrestricted pair of terminals.
This avoids a logarithmic convolution estimate near coincident labels.
-/

namespace IsingLattice.Spectral
noncomputable section
open Filter Finset Real
open scoped Topology

variable {β I : ℝ}

def powerG (β : ℝ) (v : Site) : ℝ := G β v ^ ((15:ℝ)/8)

def powerBudget (I : ℝ) := 1 + 320 * I ^ ((15:ℝ)/8) + I ^ ((7:ℝ)/8)

theorem powerG_nonneg (hβ : 0 ≤ β) (v : Site) : 0 ≤ powerG β v :=
  Real.rpow_nonneg (G_nonneg hβ v) _

theorem powerG_eq (hβ : 0 ≤ β) (v : Site) :
    powerG β v = G β v ^ ((7:ℝ)/8) * G β v := by
  rw [powerG, show (15:ℝ)/8 = 7/8 + 1 by norm_num,Real.rpow_add' (G_nonneg hβ v)
    (by norm_num),Real.rpow_one]

theorem powerG_summable (hβ : 0 ≤ β) (hs : Summable (G β)) :
    Summable (powerG β) := by
  refine Summable.of_nonneg_of_le (powerG_nonneg hβ) (fun v => ?_) hs
  rw [powerG_eq hβ]
  exact mul_le_of_le_one_left (G_nonneg hβ v)
    (Real.rpow_le_one (G_nonneg hβ _) (G_le_one hβ _) (by norm_num))

theorem fourth_increment (r : ℕ) :
    1 ≤ 4 * (((r:ℝ)+1) ^ ((1:ℝ)/4) - (r:ℝ)^((1:ℝ)/4)) *
      ((r:ℝ)+1) ^ ((3:ℝ)/4) := by
  let a := ((r:ℝ)+1) ^ ((1:ℝ)/4)
  let b := (r:ℝ)^((1:ℝ)/4)
  have h0 : 0 ≤ b := by positivity
  have h : b ≤ a := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hr : a^4 = (r:ℝ)+1 := by
    unfold a
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hr' : b^4 = (r:ℝ) := by
    unfold b
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hh : ((r:ℝ)+1) ^ ((3:ℝ)/4) = a^3 := by
    unfold a
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [hh]
  change 1 ≤ 4 * (a-b) * a^3
  have h1 : 0 ≤ (a-b)^2 * (3*a^2 + 2*a*b + b^2) := by
    have ha := h0.trans h
    positivity
  linarith only [hr,hr',h1]

theorem shell_bound (hβ : 0 ≤ β) (hir : InfraredMajorant β I) (r : ℕ) :
    ∑ x ∈ box (r+1) \ box r, powerG β x ≤
      320 * I^((15:ℝ)/8) * (((r:ℝ)+1)^((1:ℝ)/4) - (r:ℝ)^((1:ℝ)/4)) := by
  let s : ℝ := (r:ℝ)+1
  have hs : 0 < s := by positivity
  have hi := zero_le_one.trans (hir.one_le hβ)
  have hl (x : Site) (hx : x ∈ box (r+1) \ box r) :
      s^((15:ℝ)/4) * powerG β x ≤ I^((15:ℝ)/8) := by
    have h₀ : r+1 ≤ maxRadius x :=
      Nat.succ_le_of_lt (lt_of_not_ge (mt maxRadius_le.mp (mem_sdiff.mp hx).2))
    have h₁ : s ≤ 1 + (maxRadius x : ℝ) := by
      unfold s
      exact_mod_cast (show r+1 ≤ 1+maxRadius x by omega)
    have h₂ : s^2 * G β x ≤ I := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le h₁ 2) (G_nonneg hβ x)).trans (hir x)
    have hp := Real.rpow_le_rpow (by have := G_nonneg hβ x; positivity) h₂
      (by norm_num : (0:ℝ) ≤ 15/8)
    rw [Real.mul_rpow (sq_nonneg _) (G_nonneg hβ x),← Real.rpow_two,
      ← Real.rpow_mul hs.le, show (2:ℝ)*(15/8)=15/4 by norm_num] at hp
    exact hp
  apply (mul_le_mul_left (Real.rpow_pos_of_pos hs ((15:ℝ)/4))).mp
  rw [mul_sum]
  refine (sum_le_sum hl).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (box_shell_card r) (by positivity :
    0 ≤ I^((15:ℝ)/8))).trans ?_
  let d := s^((1:ℝ)/4) - (r:ℝ)^((1:ℝ)/4)
  have h : 1 ≤ 4*d*s^((3:ℝ)/4) := fourth_increment r
  have he : s^((15:ℝ)/4) = s^3 * s^((3:ℝ)/4) := by
    rw [show (15:ℝ)/4 = 3 + 3/4 by norm_num,Real.rpow_add hs,← Real.rpow_natCast s 3]
    norm_num
  rw [he]
  change 80*s^3 * I^((15:ℝ)/8) ≤ s^3 * s^((3:ℝ)/4) * (320 * I^((15:ℝ)/8) * d)
  exact (le_mul_of_one_le_right (by positivity) h).trans_eq (by ring)

theorem box_bound (hβ : 0 ≤ β) (hir : InfraredMajorant β I) (r : ℕ) :
    ∑ x ∈ box r, powerG β x ≤ 1 + 320 * I^((15:ℝ)/8) * (r:ℝ)^((1:ℝ)/4) := by
  induction r with
  | zero =>
    have he : box 0 = {0} := by
      obtain ⟨x,hx⟩ := card_eq_one.mp (show (box 0).card = 1 by simp [box_card])
      have h : (0 : Site) = x := mem_singleton.mp (hx ▸ zero_mem_box 0)
      rw [h]
      exact hx
    simp [he,powerG,G_zero hβ,Real.zero_rpow (by norm_num : (1:ℝ)/4 ≠ 0)]
  | succ r ih =>
    rw [←sum_sdiff (box_mono (Nat.le_succ r)),Nat.cast_succ]
    exact (add_le_add (shell_bound hβ hir r) ih).trans_eq (by ring)

theorem fractional_outside (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    {x : Site} (hx : x ∉ box ⌊Real.sqrt (chi β)⌋₊) :
    powerG β x ≤ (I / chi β)^((7:ℝ)/8) * G β x := by
  have hc := chi_pos hβ hs
  have h₁ : ⌊Real.sqrt (chi β)⌋₊ < maxRadius x := lt_of_not_ge (mt maxRadius_le.mp hx)
  have h₂ := (Nat.floor_lt (Real.sqrt_nonneg _)).mp h₁
  have h₃ : chi β ≤ (1+(maxRadius x:ℝ))^2 := by
    have h₄ : Real.sqrt (chi β) ≤ 1+(maxRadius x:ℝ) := by linarith only [h₂]
    exact (Real.sq_sqrt hc.le).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) h₄ _)
  have h₅ : G β x ≤ I / chi β :=
    (le_div_iff₀ hc).mpr ((mul_le_mul_of_nonneg_left h₃ (G_nonneg hβ x)).trans (hir x))
  rw [powerG_eq hβ]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (G_nonneg hβ _) h₅ (by norm_num)) (G_nonneg hβ _)

theorem fractional_sum (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I) :
    ∑' x, powerG β x ≤ powerBudget I * (chi β)^((1:ℝ)/8) := by
  let R := ⌊Real.sqrt (chi β)⌋₊
  let c := (I / chi β)^((7:ℝ)/8)
  have hc := chi_pos hβ hs
  have hi := zero_le_one.trans (hir.one_le hβ)
  have hc0 : 0 ≤ c := by positivity
  have hR : (R:ℝ)^((1:ℝ)/4) ≤ (chi β)^((1:ℝ)/8) := by
    have h := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (Real.sqrt_nonneg (chi β)))
      (by norm_num : (0:ℝ) ≤ 1/4)
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hc.le,show (1:ℝ)/2 * (1/4)=1/8 by norm_num] at h
    unfold R
    rw [Real.sqrt_eq_rpow]
    exact h
  have htail : c * chi β = I^((7:ℝ)/8) * chi β ^ ((1:ℝ)/8) := by
    rw [show c = I^((7:ℝ)/8) / chi β ^ ((7:ℝ)/8) from Real.div_rpow hi hc.le _,
      div_mul_eq_mul_div,div_eq_iff (by positivity),mul_assoc,
      ←Real.rpow_add hc,show (1:ℝ)/8+7/8=1 by norm_num,Real.rpow_one]
  have ht := (powerG_summable hβ hs).hasSum
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop (box R)] with S hS
  have hsmall := (box_bound hβ hir R).trans
    (add_le_add (Real.one_le_rpow (chi_ge_one hβ hs) (by norm_num : (0:ℝ) ≤ 1/8))
      (mul_le_mul_of_nonneg_left hR (by positivity)))
  have hlarge : ∑ x ∈ S \ box R, powerG β x ≤ c * chi β := by
    rw [←show (∑' x, G β x) = chi β from rfl]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (hs.sum_le_tsum (S \ box R) (fun x _ => G_nonneg hβ x)) hc0)
    rw [mul_sum]
    exact sum_le_sum fun x hx => fractional_outside hβ hs hir (mem_sdiff.mp hx).2
  rw [←sum_sdiff hS]
  refine (add_le_add hlarge hsmall).trans_eq ?_
  rw [htail,powerBudget]
  ring

end
end IsingLattice.Spectral
