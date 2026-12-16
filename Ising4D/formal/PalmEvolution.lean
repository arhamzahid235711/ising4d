import Ising4D.formal.PalmCalculus

/-!
# The two discrete Laplace recurrences

The annular primitive error comes from integrating the marked estimate.
Only after that integration do we substitute it into the unmarked
difference and integrate again. Both operations preserve control of the
actual clock increment, including rounding of the observation radii.
-/

namespace IsingLattice.PalmEstimate

open IsingCurrent Finset
open scoped Classical
noncomputable section

variable {β a s δ d M : ℝ} {L r U : ℕ}

def scaled (β a : ℝ) (r : ℕ) (s : ℝ) : ℝ := transform β (box r) (s/a)

def accum (β a : ℝ) (r : ℕ) (s : ℝ) : ℝ := primitive β (box r) a s

def clock (β a : ℝ) (r : ℕ) : ℝ := weightSum β (box r) / a

def cost (β a δ M d : ℝ) (L r U : ℕ) : ℝ :=
  2 * (weightSum β (bandStrip L r U) / a) + δ + M*δ + 288/M + 1808*(d/a)^2

theorem clock_jump (β a : ℝ) (hr : r ≤ U) :
    clock β a U - clock β a r = weightSum β (radialBand r U) / a := by
  unfold clock weightSum radialBand
  rw [← sub_div]
  congr 1
  exact (eq_sub_iff_add_eq.mpr (sum_sdiff (box_mono hr))).symm

theorem countTV_nonneg (hm : CountTV β L r U δ) : 0 ≤ δ := by
  have h := hm (fun _ _ => 0) fun _ _ _ _ => by simp
  exact (abs_nonneg _).trans h

theorem cost_nonneg (hδ : 0 ≤ δ) (ha : 0 < a) (hM : 0 < M)
    (β d : ℝ) (L r U : ℕ) : 0 ≤ cost β a δ M d L r U := by
  have hE := weightSum_nonneg β (bandStrip L r U)
  unfold cost
  positivity

/-- Abstract integration of the marked estimate for a specified
annulus. The derivative error is uniform for all u in [0,s]. -/
theorem marker_integral (hβ : 0 ≤ β) (hG : Summable (G β)) (ha : 0 < a)
    (hs : 0 ≤ s) (r : ℕ) (A : Finset Site) (Δ b : ℝ)
    (h : ∀ u, 0 ≤ u → u ≤ s →
      |mean β (fun P => commonCount A P * expTest A (u/a) P) / a -
        Δ * scaled β a r u| ≤ b) :
    |1 - transform β A (s/a) - Δ * accum β a r s| ≤ b*s := by
  let F (u : ℝ) := 1 - transform β A (u/a) - Δ * accum β a r u
  have h0 : F 0 = 0 := by
    simp [F,accum,primitive_zero,transform_zero hβ hG]
  refine integrate_error (F := F) (G := fun u =>
    mean β (fun P => commonCount A P * expTest A (u/a) P) / a -
      Δ * scaled β a r u) hs h0 (fun u => ?_) h
  have hd := ((transform_deriv hβ hG A a u).const_sub 1).sub
    ((primitive_deriv hβ hG ha (box r) u).const_mul Δ)
  rw [neg_neg] at hd
  exact hd

theorem primitive_integral (hβ : 0 ≤ β) (hG : Summable (G β)) (ha : 0 < a)
    (hs : 0 ≤ s) (r U : ℕ) (Δ b : ℝ) (hb : 0 ≤ b)
    (h : ∀ u, 0 ≤ u → u ≤ s →
      |scaled β a r u - scaled β a U u - scaled β a r u * (Δ * accum β a r u)| ≤
        b * (1+u)^2) :
    |accum β a r s - accum β a U s - Δ * (accum β a r s)^2 / 2| ≤ b * (1+s)^3 := by
  let F (u : ℝ) := accum β a r u - accum β a U u - Δ * (accum β a r u)^2 / 2
  have h0 : F 0 = 0 := by simp [F,accum,primitive_zero]
  let G (u : ℝ) := scaled β a r u - scaled β a U u - scaled β a r u * (Δ * accum β a r u)
  have hd (u : ℝ) : HasDerivAt F (G u) u := by
    have h₁ : HasDerivAt (accum β a r) (scaled β a r u) u := primitive_deriv hβ hG ha _ _
    have h₂ : HasDerivAt (accum β a U) (scaled β a U u) u := primitive_deriv hβ hG ha _ _
    simp only [F,pow_two]
    convert (h₁.sub h₂).sub (((h₁.mul h₁).const_mul Δ).div_const 2) using 1
    unfold G
    ring
  have he (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ s) : |G u| ≤ b * (1+s)^2 :=
    (h _ hu hu').trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith : 1+u ≤ 1+s) 2) hb)
  refine le_trans (integrate_error (F := F) hs h0 hd he) ?_
  rw [pow_succ (1+s) 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (by linarith : s ≤ 1+s) (sq_nonneg _)) hb

private theorem collect_cost {e k : ℝ} (hs : 0 ≤ s) (he : 0 ≤ e) (hk : 0 ≤ k)
    (hδ : 0 ≤ δ) (hM : 0 < M) :
    (s*e + δ + 904*s^2*k) + (e + M*δ + 288/M + 904*s*k)*s ≤
      (2*e + δ + M*δ + 288/M + 1808*k)*(1+s)^2 := by
  have hu : s ≤ (1+s)^2 := by nlinarith [sq_nonneg s]
  have hv : 1 ≤ (1+s)^2 := by nlinarith [sq_nonneg s]
  have hw : s^2 ≤ (1+s)^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left hu he,
    mul_le_mul_of_nonneg_left hv hδ,
    mul_le_mul_of_nonneg_left hu (mul_nonneg hM.le hδ),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ 288/M by positivity),
    mul_le_mul_of_nonneg_left hw hk]

private theorem combine_cost {x y z b e k : ℝ} (hs : 0 ≤ s) (he : 0 ≤ e) (hk : 0 ≤ k)
    (hδ : 0 ≤ δ) (hM : 0 < M) (hx : 0 ≤ x ∧ x ≤ 1)
    (h₁ : |x-y-x*(1-z)| ≤ s*e + δ + 904*s^2*k)
    (h₂ : |1-z-b| ≤ (e+M*δ+288/M+904*s*k)*s) :
    |x-y-x*b| ≤ (2*e + δ + M*δ + 288/M + 1808*k)*(1+s)^2 := by
  rw [show x-y-x*b = (x-y-x*(1-z)) + x*(1-z-b) by ring]
  refine le_trans (abs_add _ _) (le_trans (add_le_add h₁ ?_) (collect_cost hs he hk hδ hM))
  rw [abs_mul,abs_of_nonneg hx.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hx.2).trans h₂

/-- One step of both recurrences for the actual lattice transform.
All input errors appear in cost, with no limiting notation. -/
theorem evolution_step (hβ : 0 ≤ β) (hG : Summable (G β))
    (hl : L ≤ r) (hr : r ≤ U) (hm : CountTV β L r U δ)
    (ha : 0 < a) (hs : 0 ≤ s) (hM : 0 < M)
    (hat : weightSum β (box U) ≤ a) (hda : d ≤ a)
    (hd : weightSum β (radialBand U (2*U)) ≤ d)
    (h₁ : weightSum β (radialBand L r) ≤ 2*d)
    (h₂ : weightSum β (radialBand r U) ≤ 2*d) :
    let Δ := clock β a U - clock β a r
    let b := cost β a δ M d L r U
    |scaled β a r s - scaled β a U s - scaled β a r s * (Δ * accum β a r s)| ≤
        b * (1+s)^2 ∧
    |accum β a r s - accum β a U s - Δ * (accum β a r s)^2 / 2| ≤
        b * (1+s)^3 := by
  dsimp only
  let A := radialBand r U
  let e := weightSum β (bandStrip L r U) / a
  let k := (d/a)^2
  have he : 0 ≤ e := div_nonneg (weightSum_nonneg _ _) ha.le
  have hk : 0 ≤ k := sq_nonneg _
  have hδ := countTV_nonneg hm
  have ht := fun u (hu : 0 ≤ u) =>
    normalized_step hβ hG hl hr hm ha hu hM hat hda hd h₁ h₂
  have hp (u : ℝ) (hu : 0 ≤ u) :
      |scaled β a r u - scaled β a U u - scaled β a r u *
        ((clock β a U - clock β a r) * accum β a r u)| ≤
          cost β a δ M d L r U * (1+u)^2 := by
    rw [clock_jump β a hr]
    apply combine_cost (z := transform β A (u/a)) hu he hk hδ hM
      (transform_bounds hβ hG (div_nonneg hu ha.le) _)
    · have hdif := (ht u hu).1
      rw [show u/a * weightSum β (bandStrip L r U) = u*e by unfold e; ring] at hdif
      exact hdif
    · refine marker_integral hβ hG ha hu r A _ _ (fun v hv hvu => ?_)
      exact (ht v hv).2.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvu (by norm_num)) hk))
  exact ⟨hp s hs,primitive_integral hβ hG ha hs r U _ _
    (cost_nonneg hδ ha hM _ _ _ _ _) (fun u hu _ => hp u hu)⟩

end
end IsingLattice.PalmEstimate
