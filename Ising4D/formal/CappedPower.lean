import Ising4D.formal.SharpEndpoint
import Ising4D.formal.BubbleClip

/-!
# One-sided control of a high moment by a bounded comparison

A comparison for min(Vᵢ¹⁶,L)/L at a high level L suffices. The cap
is removed only on the upper side. Its tail is charged to the
unrestricted endpoint law with the explicit factor q⁻¹.
-/

namespace IsingLattice.Endpoint
noncomputable section
open Filter Finset Thermal Spectral
open scoped Topology

variable {β L H δ : ℝ} {K : Kernel} {f : Site → ℝ}

def capped (f : Site → ℝ) (L : ℝ) (v : Site) := min (f v) L / L

theorem capped_bounds (hL : 0 < L) (hf : ∀ v, 0 ≤ f v) (v : Site) :
    0 ≤ capped f L v ∧ capped f L v ≤ 1 :=
  ⟨div_nonneg (le_min (hf _) hL.le) hL.le,(div_le_one hL).mpr (min_le_right _ _)⟩

theorem capped_tail (hL : 0 < L) (f : Site → ℝ) (v : Site) :
    0 ≤ f v - L * capped f L v ∧ f v - L * capped f L v ≤ (f v)^2 / L := by
  rw [capped,mul_div_cancel₀ _ hL.ne']
  refine ⟨sub_nonneg.mpr (min_le_left _ _),?_⟩
  rcases le_total L (f v) with h|h
  · rw [min_eq_right h,le_div_iff₀ hL,sq]
    exact mul_le_mul (sub_le_self _ hL.le) h hL.le (hL.le.trans h)
  · rw [min_eq_left h,sub_self]
    positivity

theorem capped_avg (hβ : 0 ≤ β) (hs : Summable (G β)) (hL : 0 < L)
    (hf : ∀ v, 0 ≤ f v) (hF : ∀ e, Summable (tested (majorant (G β)) f e))
    (hP : ∀ e, Summable (tested (majorant (G β)) (fun v => (f v)^2) e))
    (hn : ∀ a x b y, 0 ≤ K a x b y)
    (hu : ∀ a x b y, K a x b y ≤ majorant (G β) a x b y) :
    0 ≤ avg β K f - L * avg β K (capped f L) ∧
    avg β K f - L * avg β K (capped f L) ≤
      unrestrictedEndpoint β (fun v => (f v)^2) / L := by
  let H := fun v => L * capped f L v
  let P := fun v => L⁻¹ * (f v)^2
  have hH : ∀ e, Summable (tested K H e) := by
    apply tested_summable hn hu
    apply majorant_bounded (C := L) (G_nonneg hβ) hs
    intro v
    unfold H
    rw [abs_mul,abs_of_pos hL,abs_of_nonneg (capped_bounds hL hf v).1]
    exact mul_le_of_le_one_right hL.le (capped_bounds hL hf v).2
  have hp (e) : Summable (tested (majorant (G β)) P e) :=
    ((hP e).mul_left L⁻¹).congr fun _ => (mul_assoc _ _ _).symm
  have ht (v) : 0 ≤ f v-H v ∧ f v-H v ≤ P v := by
    unfold P
    rw [←div_eq_inv_mul]
    exact capped_tail hL f v
  have h1 (e) : 0 ≤ testMass K (fun v => f v-H v) e :=
    tsum_nonneg fun _ => mul_nonneg (ht _).1 (hn _ _ _ _)
  have hF' := tested_summable hn hu hF
  have h2 (e) : testMass K (fun v => f v-H v) e ≤ testMass (majorant (G β)) P e := by
    have hsum : Summable (tested K (fun v => f v-H v) e) :=
      ((hF' e).sub (hH e)).congr fun _ => (sub_mul _ _ _).symm
    exact hsum.tsum_le_tsum (fun _ => mul_le_mul (ht _).2 (hu _ _ _ _) (hn _ _ _ _)
      ((ht _).1.trans (ht _).2)) (hp e)
  rw [←avg_scale,← avg_sub β K f H hF' hH]
  have h3 : 0 ≤ directions (testMass K (fun v => f v-H v)) :=
    sum_nonneg fun _ _ => add_nonneg (h1 _) (h1 _)
  refine ⟨div_nonneg h3 (endpoint_den_pos hβ hs).le,?_⟩
  refine (div_le_div_of_nonneg_right (directions_mono h2) (endpoint_den_pos hβ hs).le).trans_eq ?_
  change avg β (majorant (G β)) P = _
  unfold P
  rw [avg_scale,←div_eq_inv_mul]
  rfl

theorem signed_cap_upper (hβ : 0 ≤ β) (hs : Summable (G β)) (hL : 0 < L)
    (hf : ∀ v, 0 ≤ f v) (hF : ∀ e, Summable (tested (majorant (G β)) f e))
    (hP : ∀ e, Summable (tested (majorant (G β)) (fun v => (f v)^2) e))
    (hH : 0 ≤ H) (h : conditionedEndpoint β (capped f L) ≤
      H * unrestrictedEndpoint β (capped f L) + δ) :
    conditionedEndpoint β f ≤ H * unrestrictedEndpoint β f +
      (L * δ + unrestrictedEndpoint β (fun v => (f v)^2) / L / q β) := by
  have hq := q_pos hβ hs
  have h0 := (capped_avg hβ hs hL hf hF hP (J_nonneg hβ) (J_majorant hβ le_rfl)).2
  have h1 : conditionedEndpoint β f - L*conditionedEndpoint β (capped f L) ≤
      unrestrictedEndpoint β (fun v => (f v)^2) / L / q β := by
    rw [conditionedEndpoint,conditionedEndpoint,← mul_div_assoc,←sub_div]
    exact div_le_div_of_nonneg_right h0 hq.le
  have h2 : 0 ≤ unrestrictedEndpoint β f - L * unrestrictedEndpoint β (capped f L) :=
    (capped_avg hβ hs hL hf hF hP (majorant_nonneg (G_nonneg hβ)) (fun _ _ _ _ => le_rfl)).1
  linarith only [h1,mul_nonneg hH h2,mul_le_mul_of_nonneg_left h hL.le]

theorem cap16_upper (i : Fin 4) (hβ : 0 ≤ β) (hs : Summable (G β)) (hL : 0 < L)
    (h : conditionedEndpoint β (capped (coordinatePower i 16) L) ≤
      (10/9)*unrestrictedEndpoint β (capped (coordinatePower i 16) L) + δ) :
    end16 i β ≤ (10/9)*unrestrictedEndpoint β (coordinatePower i 16) +
      (L*δ + unrestrictedEndpoint β (coordinatePower i 32) / L / q β) := by
  have he : (fun v => (coordinatePower i 16 v)^2) = coordinatePower i 32 := by
    ext v
    rw [coordinatePower,←pow_mul]
    rfl
  have hu := signed_cap_upper hβ hs hL (f := coordinatePower i 16)
    (fun _ => by unfold coordinatePower; positivity)
    (endpoint_polynomial_summable hβ hs zero_le_one (coordinatePower_bound i 16))
    (by rw [he]; exact endpoint_polynomial_summable hβ hs zero_le_one (coordinatePower_bound i 32))
    (by norm_num : (0:ℝ) ≤ 10/9) h
  rwa [he] at hu

end
end IsingLattice.Endpoint
