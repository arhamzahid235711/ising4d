import Ising4D.formal.CappedPower
import Ising4D.formal.MMS

/-!
# A single accurate first cut controls the sixteenth moment

The terminal law throughout is the ordinary row divided by the full
susceptibility. There is no comparison of currents under a power bias.
Only the first pair of roots, 0 and a neighbour, needs the extra
accuracy, and no later window is changed.
-/

namespace IsingLattice.FreeEndpoint
noncomputable section
open Filter Finset Endpoint Thermal
open scoped Topology

variable {t I A U b : ℝ} {n₀ N : ℕ}

def capLevel (i : Fin 4) (t : ℝ) := T t ^ 34 * height i (betaC-t)^8

def highTest (i : Fin 4) (t : ℝ) := capped (coordinatePower i 16) (capLevel i t)

def HighComparison (i : Fin 4) : Prop :=
  ∀ᶠ t in 𝓝[>] 0, conditionedEndpoint (betaC-t) (highTest i t) ≤
    (10/9) * unrestrictedEndpoint (betaC-t) (highTest i t) + 1/(T t)^34

theorem high_cost {x q : ℝ} (hx : 0 < x) (hT : 1 ≤ T t) (hq : 0 < q) (hA : 0 ≤ A)
    (hU : 1 ≤ U * T t * q) :
    T t^34 * x^8 * (1/T t^34) + A * T t^32 * x^16 / (T t^34 * x^8) / q ≤
      (1+A*U) * x^8 := by
  have hp := zero_lt_one.trans_le hT
  have hq' : 1/q ≤ U*T t := (div_le_iff₀ hq).mpr hU
  have hu : 0 ≤ U := nonneg_of_mul_nonneg_left (show 0 ≤ U * T t from
    nonneg_of_mul_nonneg_left (zero_le_one.trans hU) hq) hp
  rw [add_mul,one_mul]
  apply add_le_add
  · exact le_of_eq (by field_simp)
  · rw [div_eq_mul_one_div]
    refine (mul_le_mul_of_nonneg_left hq' (by positivity)).trans ?_
    calc
      _ = A*U*x^8 / T t := by field_simp; ring
      _ ≤ _ := div_le_self (by positivity) hT

theorem high_moment (i : Fin 4) (hir : InfraredMajorant betaC I)
    (hA : 0 ≤ A) (h32 : Rough32 i A) (he : HighComparison i) :
    OneSided16 i (1+A*(48*bubbleBudget I)) := by
  filter_upwards [eventual_logSize_lower ordered_nonempty,coarse_upper hir,h32,he]
    with t ht hc hM h
  have hb := sub_pos.mpr ht.2.1
  have hs := summable_of_lt_betaC hb.le (sub_lt_self _ ht.1)
  have hq := q_pos hb.le hs
  have hh := height_pos i hb hs
  have hT := ht.2.2.1
  have hp := zero_lt_one.trans_le hT
  have hr : 0 < capLevel i t := by unfold capLevel; positivity
  have hU : 1 ≤ 48*bubbleBudget I * T t * q (betaC-t) := by
    linarith only [hc.2.2,mul_le_mul_of_nonneg_right hc.2.1 hq.le]
  refine (cap16_upper i hb.le hs hr h).trans (add_le_add le_rfl ?_)
  exact (add_le_add le_rfl (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right hM hr.le) hq.le)).trans (high_cost hh hT hq hA hU)

def AccurateFirst (t : ℝ) (s : ℕ) : Prop :=
  ∃ N : ℕ, 1 ≤ N ∧ (N:ℝ)^2 * T t^40 ≤ chi (betaC-t) ∧
    ∀ e, l1 e = 1 → ProductAt (betaC-t) e s N (1/T t^36)

theorem unread_small (hI : 0 ≤ I) (hN : 1 ≤ N) (hT : 1 ≤ T t)
    (hlarge : 481*I ≤ T t) (hχ : 0 < chi (betaC-t))
    (h : (N:ℝ)^2 * T t^40 ≤ chi (betaC-t)) :
    nearCost (betaC-t) I N ≤ 1/T t^36 := by
  have hp := zero_lt_one.trans_le hT
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hr : 1+40*(2*(N:ℝ)+1)*(2*N+1+1) ≤ 481*(N:ℝ)^2 := by nlinarith
  rw [nearCost]
  push_cast
  rw [div_le_div_iff₀ hχ (by positivity),one_mul]
  calc
    _ ≤ I*(481*(N:ℝ)^2) * T t^36 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr hI) (by positivity)
    _ = (N:ℝ)^2 * ((481*I)*T t^36) := by ring
    _ ≤ (N:ℝ)^2 * T t^37 := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hlarge (by positivity : 0 ≤ T t^36)).trans_eq
        (pow_succ' _ _).symm) (sq_nonneg _)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT
      (by norm_num : (37:ℕ) ≤ 40)) (sq_nonneg _)).trans h

theorem first_error {u d : ℝ} (hT : 1 ≤ T t) (hu : 8*U ≤ T t)
    (hq : 0 < u) (hU : 1 ≤ U * T t * u) (hd : d ≤ 1/T t^36) :
    (4*(1/T t^36)+4*d)/u ≤ 1/T t^34 := by
  have hp := zero_lt_one.trans_le hT
  have h1 : 8 ≤ T t^2*u := by
    linarith only [hU,mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ T t*u)]
  refine (div_le_div_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ)≤4))) hq.le).trans ?_
  calc
    _ = 8/(T t^2*u) * (1/T t^34) := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr h1)

theorem high_of_first (i : Fin 4) (hir : InfraredMajorant betaC I)
    (h : ∀ᶠ t in 𝓝[>] 0, ∃ s : ℕ, AccurateFirst t s ∧
      ∀ e, l1 e = 1 → qR (betaC-t) e s ≤ (10/9)*q (betaC-t)) :
    HighComparison i := by
  have hi := zero_le_one.trans (hir.one_le critical_point_bounds.1.le)
  filter_upwards [eventual_logSize_lower ordered_nonempty,coarse_upper hir,h,
    T_atTop.eventually_ge_atTop (481*I),T_atTop.eventually_ge_atTop (8*(48*bubbleBudget I))]
    with t ht hc hu h₁ h₂
  obtain ⟨s,⟨N,hN,hnear,hp⟩,hq⟩ := hu
  have hb := sub_pos.mpr ht.2.1
  have hs := summable_of_lt_betaC hb.le (sub_lt_self _ ht.1)
  have hq0 := q_pos hb.le hs
  have hU : 1 ≤ 48*bubbleBudget I * T t * q (betaC-t) := by
    linarith only [hc.2.2,mul_le_mul_of_nonneg_right hc.2.1 hq0.le]
  have hn := unread_small hi hN ht.2.2.1 h₁ (chi_pos hb.le hs) hnear
  have ht0 := zero_lt_one.trans_le ht.2.2.1
  have hh := height_pos i hb hs
  have hl : 0 < capLevel i t := by unfold capLevel; positivity
  have he (v : Site) : 0 ≤ highTest i t v ∧ highTest i t v ≤ 1 :=
    capped_bounds hl (f := coordinatePower i 16) (fun _ => by unfold coordinatePower; positivity) v
  exact (conditioned_early hb.le hs (hir.lower hb.le (sub_le_self _ ht.1.le))
    s N hN hq hp _ (fun v => (he v).1) (fun v => (he v).2)).trans
      (add_le_add le_rfl (first_error ht.2.2.1 h₂ hq0 hU hn))

end
end IsingLattice.FreeEndpoint
