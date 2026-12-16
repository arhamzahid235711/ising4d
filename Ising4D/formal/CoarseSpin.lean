import Ising4D.formal.MMS

/-!
# A coarse spin lower bound up to a small-exit obstruction

Use the dyadic axial lower estimate at the actual temperature. The
infrared estimate controls the axial prefix, and one MMS comparison
covers the whole box. This proof does not transfer the lower bound by
a temperature derivative or use an asymptotic for the susceptibility.
-/

namespace IsingLattice

noncomputable section

open Finset Real
open scoped Classical

/-- A dimension-four pointwise lower bound with a uniform constant. -/
def CoarseSpin (γ c : ℝ) (R : ℕ) : Prop :=
  ∀ x : Site, maxRadius x ≤ R →
    c ≤ G γ x * (1+(maxRadius x:ℝ))^2 * log (2+(maxRadius x:ℝ))

variable {γ b C c t : ℝ} {n₀ R r : ℕ}

theorem CoarseSpin.restrict (u : CoarseSpin γ c R) (hr : r ≤ R) : CoarseSpin γ c r :=
  fun x hx => u x (hx.trans hr)

theorem CoarseSpin.positive (u : CoarseSpin γ c R) (hc : 0 < c)
    (x : Site) (hx : maxRadius x ≤ R) : 0 < G γ x := by
  have hl := log_pos (by linarith [Nat.cast_nonneg (α := ℝ) (maxRadius x)] :
    (1:ℝ) < 2+maxRadius x)
  by_contra! h
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)) hl.le)) (hc.trans_le (u x hx))

theorem coarse_dyadic (r : ℕ) :
    let i := Nat.log 2 (r+1)
    4*r ≤ scale i ∧ scale i ≤ 8*(r+1) ∧
      ((i:ℝ)+1) * log 2 ≤ 2 * log (2+(r:ℝ)) := by
  let i := Nat.log 2 (r+1)
  have h₁ : 2^i ≤ r+1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
  have h₂ : r+1 < 2^(i+1) := Nat.lt_pow_succ_log_self (by norm_num) _
  rw [pow_succ] at h₂
  refine ⟨by unfold scale; change 4*r ≤ 8*2^i; omega, ?_, ?_⟩
  · exact Nat.mul_le_mul_left _ h₁
  · have h₃ : (2:ℝ)^i ≤ r+1 := by exact_mod_cast h₁
    have h₄ := log_le_log (by positivity : 0 < (2:ℝ)^i)
      (h₃.trans (show (r:ℝ)+1 ≤ 2+r by linarith))
    have h₅ := log_le_log (by norm_num : (0:ℝ)<2)
      (show (2:ℝ) ≤ 2+r from le_add_of_nonneg_right (Nat.cast_nonneg _))
    rw [log_pow] at h₄
    change ((i:ℝ)+1) * log 2 ≤ _
    linarith only [h₄,h₅]

def coarseConstant (n₀ : ℕ) (b C : ℝ) : ℝ :=
  hardyConstant b (initialAxis n₀) * log 2 / (128*C)

theorem coarseConstant_pos (hb : 0 < b) (hC : 0 < C) :
    0 < coarseConstant n₀ b C :=
  div_pos (mul_pos (hardyConstant_pos hb (initialAxis_pos _)) (log_pos (by norm_num)))
    (by positivity)

theorem SharpAxial.coarse (hd : SharpAxial n₀ b)
    (hIR : InfraredMajorant betaC C) (hγ : γ ∈ Set.Icc (betaC/2) betaC)
    (hR : ¬ AtSharpScale γ (32*(R+1))) :
    CoarseSpin γ (coarseConstant n₀ b C) R := by
  intro x hx
  let r := maxRadius x
  let i := Nat.log 2 (r+1)
  have hp := (half_pos critical_point_bounds.1).le.trans hγ.1
  have hC := zero_lt_one.trans_le (hIR.one_le critical_point_bounds.1.le)
  obtain ⟨hlo,hhi,hlog⟩ := coarse_dyadic r
  have he : ¬ AtSharpScale γ (4*scale i) := by
    intro h
    apply hR
    apply h.mono
    change r ≤ R at hx
    change scale i ≤ _ at hhi
    omega
  have ha := axial_at_scale near_axial hd hγ i he
  have hu := axial_sum_upper (hIR.lower hp hγ.2) hp i
  have hs := ha.trans (mul_le_mul_of_nonneg_left hu (axial_nonneg _ (mms_lower hp) _))
  have hx' := (mms_lower hp x (scale i) ((l1_le_of_mem_box
    (maxRadius_le.mp (le_rfl : maxRadius x ≤ r))).trans hlo)).2
  have hscale : (scale i:ℝ) ≤ 8 * (1+(r:ℝ)) := by
    rw [add_comm (1:ℝ)]
    exact_mod_cast hhi
  have hd₁ := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hscale 2)
    hx' (G_nonneg hp _) (sq_nonneg _)
  have hx₀ := G_nonneg hp x
  have hlog₀ := log_pos (by norm_num : (1:ℝ) < 2)
  have hd₂ := mul_le_mul hd₁ hlog (by positivity) (by positivity)
  rw [coarseConstant,div_le_iff₀ (by positivity : (0:ℝ) < 128*C)]
  change _ ≤ G γ x * (1+(r:ℝ))^2 * log (2+(r:ℝ)) * _
  unfold axial at hs
  apply (mul_le_mul_of_nonneg_right hs hlog₀.le).trans
  linarith only [mul_le_mul_of_nonneg_right hd₂ hC.le]

/-- One coefficient works at criticality and at the actual subcritical
temperature for every R satisfying the displayed elementary cutoff. -/
theorem DP13.coarse (hd : DP13 n₀ b) (h₀ : 1 ≤ n₀) (hb : 0 < b)
    (hIR : InfraredMajorant betaC C) :
    ∃ c : ℝ, 0 < c ∧ (∀ R, CoarseSpin betaC c R) ∧
      ∀ t : ℝ, 0 < t → t ≤ betaC/2 → ∀ R : ℕ,
        3856 * C * (32 * ((R:ℝ)+1))^2 * t < 1 → CoarseSpin (betaC-t) c R := by
  have hβ := critical_point_bounds.1
  have hC := zero_lt_one.trans_le (hIR.one_le hβ.le)
  have ha := hd.axial h₀ near_upper
  refine ⟨_,coarseConstant_pos (n₀ := n₀)
      (div_pos hb (mul_pos (by norm_num : (0:ℝ) < 1283) hβ)) hC,?_,?_⟩
  · exact fun R => ha.coarse hIR ⟨half_le_self hβ.le,le_rfl⟩ (critical_no_exit _)
  · intro t ht htβ R hR
    apply ha.coarse hIR ⟨by linarith,sub_le_self _ ht.le⟩
    apply short_radius_no_exit hIR ht (by linarith)
    push_cast
    exact hR

/-- The coarse bound supplies enough total spin mass to discard a
small central box when a mark is chosen. -/
theorem CoarseSpin.sum_lower (u : CoarseSpin γ c R) (hγ : 0 ≤ γ) (hc : 0 ≤ c) :
    c * (1+(R:ℝ))^2 ≤ spinSum γ R * log (2+(R:ℝ)) := by
  have hw (x : Site) (hx : x ∈ box R) :
      c ≤ G γ x * (1+(R:ℝ))^2 * log (2+(R:ℝ)) := by
    have hx' := maxRadius_le.mpr hx
    have hx'' := Nat.cast_le (α := ℝ) |>.mpr hx'
    have hu := log_nonneg (show (1:ℝ) ≤ 2+maxRadius x by
      linarith [Nat.cast_nonneg (α := ℝ) (maxRadius x)])
    apply (u x hx').trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add_left hx'' _) 2) (G_nonneg hγ _))
      (log_le_log (by positivity) (add_le_add_left hx'' _)) hu
      (mul_nonneg (G_nonneg hγ _) (sq_nonneg _))
  have hs := sum_le_sum hw
  rw [sum_const,nsmul_eq_mul,box_card,← sum_mul,← sum_mul] at hs
  push_cast at hs
  have hh : (1+(R:ℝ))^4 ≤ (2*R+1:ℝ)^4 :=
    pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) R]) _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (1+(R:ℝ))^2)
  unfold spinSum
  linarith only [(mul_le_mul_of_nonneg_right hh hc).trans hs]

end
end IsingLattice
