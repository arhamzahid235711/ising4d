import Ising4D.formal.MomentShift
import Ising4D.formal.AmbientRow

/-!
# A fixed power weight on a reduced finite graph

A powered current keeps the full-lattice denominator even when the
initial source moves. The first estimates give the unrestricted row
and its variation. The last estimate bounds the mass of unread labels
in finite graphs with arbitrary deletions.
-/

namespace IsingLattice.Endpoint
noncomputable section
open IsingCurrent Finset

variable {β C : ℝ}

theorem heavy_near (i : Fin 4) (hβ : 0 < β) (hs : Summable (G β))
    {r : ℕ} {u : Site} (hr : SmallBall β r) (hu : (maxRadius u : ℝ) ≤ (r:ℝ)+1) :
    heavy i β u ≤ 8 / chi β := by
  have hx := pow_le_pow_left₀ (abs_nonneg _) ((coord_abs_le u i).trans hu) 16
  rw [←abs_pow,abs_of_nonneg (by positivity : 0 ≤ (u i : ℝ)^16)] at hx
  rw [heavy,div_le_div_iff₀ (axialMoment16_pos i hβ hs) (chi_pos hβ.le hs)]
  exact (mul_le_mul_of_nonneg_right hx (chi_pos hβ.le hs).le).trans
    (axialMoment_lower i hβ.le hs hr (by decide))

theorem light_near (i : Fin 4) (hβ : 0 < β) (hs : Summable (G β))
    {r : ℕ} {u : Site} (hr : SmallBall β r) (hu : (maxRadius u : ℝ) ≤ (r:ℝ)+1) :
    light i β u ≤ 8 / chi β := by
  have hx := pow_le_pow_left₀ (abs_nonneg _) ((coord_abs_le u i).trans hu) 2
  rw [sq_abs] at hx
  have hc := chi_pos hβ.le hs
  have hh := height_pos i hβ hs
  have hm : coordinatePower i 2 u ≤ 8 * height i β := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (show m2 i β ≤ height i β from
      le_add_of_nonneg_right (by norm_num)) (by norm_num : (0:ℝ) ≤ 8))
    rw [m2,←mul_div_assoc,le_div_iff₀ hc]
    exact (mul_le_mul_of_nonneg_right hx hc.le).trans (axialMoment_lower i hβ.le hs hr even_two)
  have h : 1/(10*height i β) * coordinatePower i 2 u ≤ 8/10 := by
    rw [one_div,←div_eq_inv_mul,div_le_iff₀ (by positivity : 0 < 10*height i β)]
    linarith only [hm]
  exact div_le_div_of_nonneg_right (by linarith only [h] :
    5/4 + 1/(10*height i β) * coordinatePower i 2 u ≤ 8) hc.le

theorem shift_row_mass (β : ℝ) (H : Site → ℝ) (b z : Site)
    (hs : Summable (fun x => H (x+(z-b)) * G β x)) :
    HasSum (fun y => G β (y-z) * H (y-b)) (shiftedRow β H (z-b)) := by
  refine ((Equiv.subRight z).hasSum_iff.mpr hs.hasSum).congr_fun ?_
  intro y
  change G β (y-z) * H (y-b) = H (y-z+(z-b)) * G β (y-z)
  rw [mul_comm,show y-z+(z-b)=y-b by abel]

theorem heavy_row_le (i : Fin 4) (hβ : 0 < β) (hs : Summable (G β))
    (S : Finset Site) (j : bonds S → ℝ) (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β)
    (X : Set S) (b : Site) (z : S) {r : ℕ} (hr : SmallBall β r)
    (hu : (maxRadius (z.val-b) : ℝ) ≤ (r:ℝ)+1) :
    terminalRow (spinGraph S) j X z (fun y => heavy i β (y.val-b)) ≤
      1 + 9 * shiftCost 16 (maxRadius (z.val-b)) ((r:ℝ)+1) := by
  have h := heavy_shift i hβ hs hr hu
  refine (ambient_row_le hβ.le S j hj hub X z _ (fun y => heavy_nonneg i hβ hs (y-b))
    (shift_row_mass β _ b z h.1)).trans ?_
  linarith only [(abs_le.mp h.2).2]

theorem light_row_le (i : Fin 4) (hβ : 0 < β) (hs : Summable (G β))
    (S : Finset Site) (j : bonds S → ℝ) (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β)
    (X : Set S) (b : Site) (z : S) {r : ℕ} (hr : SmallBall β r)
    (hu : (maxRadius (z.val-b) : ℝ) ≤ (r:ℝ)+1) :
    terminalRow (spinGraph S) j X z (fun y => light i β (y.val-b)) ≤
      27/20 + (9/10) * shiftCost 2 (maxRadius (z.val-b)) ((r:ℝ)+1) := by
  have h := light_shift i hβ hs hr hu
  have hm := light_mass_bound i hβ hs
  rw [(light_mass i hβ hs).tsum_eq] at hm
  refine (ambient_row_le hβ.le S j hj hub X z _ (fun y => light_nonneg i hβ hs (y-b))
    (shift_row_mass β _ b z h.1)).trans ?_
  linarith only [(abs_le.mp h.2).2,hm]

theorem powered_near_cost (hβ : 0 ≤ β) (hs : Summable (G β)) (hIR : InfraredMajorant β C)
    (S : Finset Site) (j : bonds S → ℝ) (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β)
    (X : Set S) (z : S) (H : S → ℝ)
    (P : Finset S) (R : ℕ) (hp : ∀ y ∈ P, spinDistance S z y ≤ R)
    (hw : ∀ y ∈ P, H y ≤ 8 / chi β) :
    (∑ y ∈ P, terminalWeight H X z y * correlation (spinGraph S) j (pair z y)) ≤
      (8 / chi β) * (C * (1+40*(R:ℝ)*((R:ℝ)+1))) := by
  have hc := chi_pos hβ hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (infrared_finite hβ hIR S z P R hp)
    (by positivity : 0 ≤ 8 / chi β))
  rw [mul_sum]
  refine sum_le_sum fun y hy => mul_le_mul ?_ ?_ (correlation_nonneg _ _ _ hj) (by positivity)
  · unfold terminalWeight
    split
    · positivity
    · exact hw y hy
  · exact correlation_mono _ _ _ _ hj hub

end
end IsingLattice.Endpoint
