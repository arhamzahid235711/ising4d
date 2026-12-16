import Ising4D.formal.Arrivals
import Ising4D.formal.StarLaw

/-!
# Expected size of the single source component

For the bridge entering v from v−d, translate the near endpoint to
zero and exchange the labels within the first pair. Summing over
v and the terminal x then gives the full endpoint mass χ² q for
each of the eight signed directions. The root contributes another
χ before normalisation. All rearrangements use nonnegative series.
-/

namespace IsingLattice.Cylinder

noncomputable section

open IsingCurrent MeasureTheory Filter
open scoped Topology ENNReal Classical

variable {β : ℝ}

theorem J_flip (β : ℝ) (a x b y : Site) : J β a x b y = J β x a b y := by
  unfold J
  rw [IsingCurrent.pair_comm x a,IsingCurrent.pair_comm b a,IsingCurrent.pair_comm x b]
  ring

def arrivalEquiv (d : Site) : (Site × Site) ≃ (Site × Site) where
  toFun p := (d-p.1,p.2-(p.1-d))
  invFun p := (d-p.1,p.2-p.1)
  left_inv p := by ext <;> simp; abel
  right_inv p := by ext <;> simp

theorem arrival_translate (hβ : 0 ≤ β) (d : Site) (p : Site × Site) :
    J β 0 (p.1-d) p.1 p.2 = J β 0 (arrivalEquiv d p).1 d (arrivalEquiv d p).2 := by
  rw [J_flip,J_recenter hβ]
  simp only [arrivalEquiv,Equiv.coe_fn_mk,zero_sub,neg_sub,sub_sub_cancel]

theorem arrival_mass_direction (hβ : 0 ≤ β) (hs : Summable (G β)) (d : SignedStep) :
    ∑' v, ∑' x, ENNReal.ofReal (J β 0 (v-direction d) v x) =
      ENNReal.ofReal (q β * (chi β)^2) := by
  let e := direction d
  let f := fun p : Site × Site => J β 0 p.1 e p.2
  have ht : Summable f := Summable.of_nonneg_of_le (fun _ => J_nonneg hβ _ _ _ _)
    (fun _ => J_le hβ _ _ _ _) (AG.mass_majorant hs 0 e)
  have hq : q β * (chi β)^2 = ∑' p, f p :=
    (eq_div_iff (sq_pos_of_pos (chi_pos hβ hs)).ne').mp
      (q_eq_endpoint_sum hβ hs e (direction_l1 d))
  rw [hq,ENNReal.ofReal_tsum_of_nonneg (fun _ => J_nonneg hβ _ _ _ _) ht,
    ← (arrivalEquiv e).tsum_eq (fun p => ENNReal.ofReal (f p)), ENNReal.tsum_prod']
  exact tsum_congr fun v => tsum_congr fun x =>
    congrArg ENNReal.ofReal (arrival_translate hβ e (v,x))

theorem self_le_sinh (hβ : 0 ≤ β) : β ≤ Real.sinh β := by
  have h := edge_odd_sum β
  rw [← h.tsum_eq]
  have hn (k : ℕ) : 0 ≤ edgeOdd β k := by
    unfold edgeOdd
    split
    · exact div_nonneg (pow_nonneg hβ _) (Nat.cast_nonneg _)
    · exact le_rfl
  simpa [edgeOdd] using h.summable.le_tsum 1 (fun k _ => hn k)

theorem mark_factor_nonneg (hβ : 0 ≤ β) : 0 ≤ Real.sinh β * Real.cosh β :=
  mul_nonneg (hβ.trans (self_le_sinh hβ)) (Real.cosh_pos _).le

theorem arrival_mass_all (hβ : 0 ≤ β) (hs : Summable (G β)) :
    ∑' v, ∑' x, ENNReal.ofReal
        (∑ d : SignedStep, Real.sinh β * Real.cosh β * J β 0 (v-direction d) v x) =
      ENNReal.ofReal (4 * Real.sinh (2*β) * q β * (chi β)^2) := by
  let c := Real.sinh β * Real.cosh β
  let f := fun (v x : Site) (d : SignedStep) => c * J β 0 (v-direction d) v x
  have hc := mark_factor_nonneg hβ
  have hn (v x d) : 0 ≤ f v x d := mul_nonneg hc (J_nonneg hβ _ _ _ _)
  have he (v x) : ENNReal.ofReal (∑ d, f v x d) = ∑' d, ENNReal.ofReal (f v x d) := by
    rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg (fun d _ => hn v x d)]
  have hz : 4 * Real.sinh (2*β) * q β * (chi β)^2 =
      ∑ _ : SignedStep, c * (q β * (chi β)^2) := by
    rw [Real.sinh_two_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    norm_num [SignedStep,c]
    ring
  change (∑' v, ∑' x, ENNReal.ofReal (∑ d, f v x d)) = _
  simp_rw [he,ENNReal.tsum_comm (f := fun x d => ENNReal.ofReal (f _ x d))]
  rw [ENNReal.tsum_comm,hz,ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
    mul_nonneg hc (mul_nonneg (q_nonneg hβ) (sq_nonneg _))),← tsum_fintype]
  refine tsum_congr fun d => ?_
  simp_rw [f,c,ENNReal.ofReal_mul hc,ENNReal.tsum_mul_left,arrival_mass_direction hβ hs d]

theorem arrival_root_sum (hβ : 0 ≤ β) (hs : Summable (G β)) :
    ∑' v : Site, ∑' x, ENNReal.ofReal (if v = 0 then G β x else 0) =
      ENNReal.ofReal (chi β) := by
  rw [tsum_eq_single (0 : Site)]
  · simp only [if_true,chi,ENNReal.ofReal_tsum_of_nonneg (G_nonneg hβ) hs]
  · intro v hv
    simp [hv]

theorem arrival_bound_total (hβ : 0 ≤ β) (hs : Summable (G β)) :
    ENNReal.ofReal (chi β + 4 * Real.sinh (2*β) * q β * (chi β)^2) ≤
      ∑' v, ∑' x, measure β (pair 0 x) (visits 0 v) := by
  have hb : 0 ≤ 2 * β := mul_nonneg zero_le_two hβ
  have hm := mul_nonneg (mul_nonneg (show 0 ≤ (4:ℝ) by norm_num) (hb.trans (self_le_sinh hb)))
    (q_nonneg hβ)
  rw [ENNReal.ofReal_add (chi_pos hβ hs).le (mul_nonneg hm (sq_nonneg _)),
    ← arrival_root_sum hβ hs,← arrival_mass_all hβ hs,← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun v => ?_
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  have hn : 0 ≤ if v = 0 then G β x else 0 := by split <;> simp [G_nonneg hβ]
  rw [← ENNReal.ofReal_add hn (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mark_factor_nonneg hβ) (J_nonneg hβ _ _ _ _))]
  have h := arrivals_le hβ hs 0 x v
  rw [sub_zero] at h
  exact (ENNReal.ofReal_le_ofReal h).trans_eq (ofReal_measureReal (measure_ne_top _ _))

theorem star_single (β : ℝ) (a : Site) (U : Set (Counts Edge)) :
    starCurrent β a U = (∑' x, measure β (pair a x) U) / ENNReal.ofReal (chi β) := by
  rw [starCurrent,terminalSum,Measure.smul_apply,Measure.sum_apply_of_countable,
    smul_eq_mul,div_eq_mul_inv,mul_comm]

/-- Eq. (singlelower), in terms of the single-current visit probabilities. -/
theorem single_size_lower (hβ : 0 ≤ β) (hs : Summable (G β)) :
    ENNReal.ofReal (chi β) * ENNReal.ofReal ((chi β)⁻¹ + 4 * Real.sinh (2*β) * q β) ≤
      ∑' v, starCurrent β 0 (visits 0 v) := by
  have hp := chi_pos hβ hs
  have he : chi β * ((chi β)⁻¹ + 4 * Real.sinh (2*β) * q β) =
      (chi β + 4 * Real.sinh (2*β) * q β * (chi β)^2) / chi β := by
    field_simp
    ring
  simp_rw [star_single,div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right,← ENNReal.ofReal_mul hp.le,he,
    ENNReal.ofReal_div_of_pos hp,div_eq_mul_inv]
  exact mul_le_mul_right' (arrival_bound_total hβ hs) _

end
end IsingLattice.Cylinder
