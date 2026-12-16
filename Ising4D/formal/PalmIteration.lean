import Ising4D.formal.PalmTail

/-!
# Geometric lower-tail iteration

At each step a scale b grows to D b. Both activated small events
are tested on the same two Palm components. The previous probability
is retained as a factor. The exponent is an arbitrary real in (0,2).
-/

namespace IsingLattice.PalmEstimate

noncomputable section

variable {β b c C D u v σ x y : ℝ}

/-- The contraction condition can be met for each exponent below 2. -/
theorem choose_ratio (hσ : σ < 2) : ∃ D : ℝ, 4 < D ∧ 120*D^σ ≤ D^2 := by
  let w := (120:ℝ) ^ (1 / (2-σ))
  let D := max 5 w
  have hd : 4 < D := lt_of_lt_of_le (by norm_num : (4:ℝ) < 5) (le_max_left _ _)
  have hp : 0 < D := by linarith
  refine ⟨D,hd,?_⟩
  have hh : 120 ≤ D^((2:ℝ)-σ) := by
    have h : w ^ ((2:ℝ)-σ) = 120 := by
      rw [show w = (120:ℝ) ^ (1 / (2-σ)) from rfl,← Real.rpow_mul (by norm_num),
        div_mul_cancel₀ _ (by linarith : 2-σ ≠ 0), Real.rpow_one]
    exact h.symm.le.trans (Real.rpow_le_rpow (by unfold w; positivity)
      (le_max_right _ _) (by linarith))
  rwa [Real.rpow_sub hp,Real.rpow_two,le_div_iff₀ (Real.rpow_pos_of_pos hp _)] at hh

private theorem tail_trivial (hb : 0 < b) (hσ : 0 ≤ σ) (hC : b^σ ≤ C)
    (hu : 1 ≤ u) : 1 ≤ C * (u/b)^σ := by
  have hu' := zero_lt_one.trans_le hu
  rw [Real.div_rpow hu'.le hb.le,← mul_div_assoc,one_le_div (Real.rpow_pos_of_pos hb _)]
  exact hC.trans (le_mul_of_one_le_right ((Real.rpow_nonneg hb.le σ).trans hC)
    (Real.one_le_rpow hu hσ))

private theorem tail_large (hD : 0 < D) (hv : 0 < v) (hσ : 0 ≤ σ) (hC : D^σ ≤ C)
    (hu : v ≤ u) : 1 ≤ C * (u/(D*v))^σ := by
  have hu' := hv.trans_le hu
  have hp := Real.rpow_pos_of_pos (mul_pos hD hv) σ
  rw [Real.div_rpow hu'.le (mul_pos hD hv).le,← mul_div_assoc,one_le_div hp,
    Real.mul_rpow hD.le hv.le]
  exact mul_le_mul hC (Real.rpow_le_rpow hv.le hu hσ) (Real.rpow_nonneg hv.le _)
    ((Real.rpow_nonneg hD.le _).trans hC)

private theorem tail_additive (hb : 0 < b) (hu : 1 ≤ u) (hub : u ≤ b)
    (hσ : σ ≤ 2) (hc : 0 ≤ c) (hC : 2*c ≤ C) :
    c/b^2 ≤ (C/2)*(u/b)^σ := by
  have hp := zero_lt_one.trans_le hu
  have ht := div_pos hp hb
  have h₁ : 1/b^2 ≤ (u/b)^2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right (one_le_pow₀ hu) (sq_nonneg _)
  have h₂ : (u/b)^2 ≤ (u/b)^σ := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge ht ((div_le_one hb).mpr hub) hσ
  rw [show c/b^2 = c*(1/b^2) by ring]
  exact mul_le_mul (by linarith) (h₁.trans h₂) (by positivity) (by linarith)

private theorem tail_product (hD : 0 < D) (hv : 0 < v) (hu : 1 ≤ u)
    (hσ : 120*D^σ ≤ D^2) (hC : 0 ≤ C) (hx : x ≤ C*(u/v)^σ) :
    x * (60/D^2) ≤ (C/2)*(u/(D*v))^σ := by
  have hu' := zero_lt_one.trans_le hu
  have hr : (u/v)^σ = D^σ * (u/(D*v))^σ := by
    rw [← Real.mul_rpow hD.le (div_nonneg hu'.le (mul_pos hD hv).le)]
    congr 1
    field_simp
    ring
  have hc : D^σ*(60/D^2) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hD)]
    linarith
  rw [hr] at hx
  refine le_trans (mul_le_mul_of_nonneg_right hx (by positivity)) ?_
  linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ C*(u/(D*v))^σ by positivity)]

/-- Scalar iteration including the range u > v. The latter needs
only the trivial probability bound. -/
theorem tail_step (hD : 1 ≤ D) (hv : 0 < v) (hu : 1 ≤ u)
    (hσ : 0 ≤ σ) (hσ' : σ ≤ 2) (hgap : 120*D^σ ≤ D^2)
    (hc : 0 ≤ c) (hC : 2*c ≤ C) (hD' : D^σ ≤ C)
    (hx : x ≤ C*(u/v)^σ) (hy : y ≤ 1)
    (h : u ≤ v → y ≤ x * (60/D^2) + c/(D*v)^2) :
    y ≤ C*(u/(D*v))^σ := by
  have hp := zero_lt_one.trans_le hD
  by_cases hs : u ≤ v
  · have hu' := hs.trans (le_mul_of_one_le_left hv.le hD)
    have h₁ := tail_product hp hv hu hgap (show 0 ≤ C by linarith) hx
    have h₂ := tail_additive (mul_pos hp hv) hu hu' hσ' hc hC
    exact (h hs).trans ((add_le_add h₁ h₂).trans (le_of_eq (by ring)))
  · exact hy.trans (tail_large hp hv hσ hD' (le_of_not_ge hs))

def level (b D : ℝ) (i : ℕ) : ℝ := b*D^i

theorem level_succ (b D : ℝ) (i : ℕ) : level b D (i+1) = D*level b D i := by
  unfold level
  rw [pow_succ]
  ring

theorem level_pos (hb : 0 < b) (hD : 1 ≤ D) (i : ℕ) : 0 < level b D i := by
  have hp := zero_lt_one.trans_le hD
  unfold level
  positivity

/-- At each fixed macroscopic ratio the annular estimate is needed
only at the single parameter D. All conditions are on a finite list. -/
def TailMesh (β b c D : ℝ) (R r : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i < n,
    let a := weightSum β (box (R (i+1)))
    R i ≤ r i ∧ r i ≤ R (i+1) ∧ level b D (i+1) ≤ a ∧
    4*D*clock β a (r i) ≤ 9 ∧
    |transform β (radialBand (r i) (R (i+1))) (D/a) -
      annulusCurve (clock β a (r i)) D| ≤ 1/D^2 ∧
    CountTV β (R i) (r i) (R (i+1)) (c / (level b D (i+1))^2)

variable {n i U : ℕ} {R r : ℕ → ℕ}

theorem tail_levels (hβ : 0 ≤ β) (hG : Summable (G β))
    (hb : 0 < b) (hD : 1 ≤ D) (hu : 1 ≤ u)
    (hσ : 0 ≤ σ) (hσ' : σ ≤ 2) (hgap : 120*D^σ ≤ D^2)
    (hc : 0 ≤ c) (hC : 2*c ≤ C) (hD' : D^σ ≤ C) (hb' : b^σ ≤ C)
    (h : TailMesh β b c D R r n) (hi : i ≤ n) :
    small β (box (R i)) u ≤ C*(u / level b D i)^σ := by
  induction i with
  | zero =>
    rw [level,pow_zero,mul_one]
    exact (small_bounds hβ hG _ _).2.trans (tail_trivial hb hσ hb' hu)
  | succ i ih =>
    rw [level_succ]
    apply tail_step hD (level_pos hb hD i) hu hσ hσ' hgap hc hC hD' (ih (by omega))
      (small_bounds hβ hG _ _).2
    intro hu'
    obtain ⟨hl,hr,ha,hg,hm,hd⟩ := h i (by omega)
    have ha' := (level_pos hb hD (i+1)).trans_le ha
    have hp := zero_lt_one.trans_le hD
    rw [level_succ] at ha hd
    have he := annulus_small hβ hG ha' hp
      ((mul_le_mul_of_nonneg_left hu' hp.le).trans ha) hg hm
    exact (small_joint hβ hG (hl.trans hr) hd u).trans
      (add_le_add (mul_le_mul_of_nonneg_left he (small_bounds hβ hG _ _).1) le_rfl)

/-- The count includes the root regardless of the terminal choices. -/
theorem commonCount_ge_one (hβ : 0 ≤ β) (U : ℕ) (P : PalmPair)
    (h : commonLaw β 0 P ≠ 0) : 1 ≤ commonCount (box U) P := by
  have hp : (0:Site) ∈ box U ∩ commonSites P :=
    Finset.mem_inter.mpr ⟨by simp [mem_box], commonLaw_root hβ _ _ h⟩
  rw [commonCount_card]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr
    (Finset.card_pos.mpr ⟨0,hp⟩).ne'

theorem small_zero (hβ : 0 ≤ β) (U : ℕ) (hu : u < 1) : small β (box U) u = 0 := by
  unfold small mean
  trans ∑' _ : PalmPair, (0:ℝ)
  swap
  · exact tsum_zero
  refine tsum_congr fun P => ?_
  by_cases h : commonLaw β 0 P = 0
  · rw [h,zero_mul]
  · simp [below,not_le.mpr (hu.trans_le (commonCount_ge_one hβ U P h))]

/-- Pass from the last geometric level to an arbitrary cutoff and
normalisation a. For a = B_U use B_U ≤ 4·visitBubble β U. -/
theorem tail_cutoff {a : ℝ} (hβ : 0 ≤ β) (hG : Summable (G β))
    (hb : 0 < b) (hD : 1 ≤ D) (hu : 0 < u)
    (hσ : 0 ≤ σ) (hσ' : σ ≤ 2) (hgap : 120*D^σ ≤ D^2)
    (hc : 0 ≤ c) (hC : 2*c ≤ C) (hD' : D^σ ≤ C) (hb' : b^σ ≤ C)
    (h : TailMesh β b c D R r n)
    (hU : R n ≤ U) (ha : 0 < a) (ht : a ≤ D * level b D n) :
    small β (box U) u ≤ (C*D^σ)*(u/a)^σ := by
  have hC' : 0 ≤ C := by linarith
  have hp := zero_lt_one.trans_le hD
  by_cases h1 : 1 ≤ u
  · have hs := tail_levels hβ hG hb hD h1 hσ hσ' hgap hc hC hD' hb' h le_rfl
    refine le_trans ((small_mono hβ hG (box_mono hU) _).trans hs) ?_
    rw [mul_assoc,← Real.mul_rpow hp.le (div_nonneg hu.le ha.le)]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (div_nonneg hu.le (level_pos hb hD n).le) ?_ hσ) hC'
    rw [← mul_div_assoc,div_le_div_iff₀ (level_pos hb hD n) ha]
    linarith only [mul_le_mul_of_nonneg_left ht hu.le]
  · rw [small_zero hβ _ (lt_of_not_ge h1)]
    positivity

end
end IsingLattice.PalmEstimate
