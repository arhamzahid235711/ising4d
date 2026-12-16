import Ising4D.formal.MomentRadius

/-!
# Moving a root with a powered terminal

The terminal law retains its full denominator when the root moves.
If at least half the spin mass is outside the box of radius r, then
the relative loss of any even-power row is at most a constant times
the displacement divided by r+1. This controls the insertion bands
without a pointwise lower bound for the individual terminal legs.
-/

namespace IsingLattice.Endpoint
noncomputable section
open Filter Finset Thermal
open scoped Topology

variable {β C : ℝ}

def shiftCost (k : ℕ) (d R : ℝ) := d * k * 2^(k-1) / R

theorem power_shift {x u d R : ℝ} (hR : 0 < R) (hu : |u| ≤ d) (hd : d ≤ R)
    {k : ℕ} (hk : Even k) (hk' : 1 ≤ k) :
    |(x+u)^k - x^k| ≤ shiftCost k d R * (x^k + R^k) := by
  let M := max |x| R
  have h0 := (abs_nonneg _).trans hu
  have hM : R ≤ M := le_max_right _ _
  have hm : |x| ≤ M := le_max_left _ _
  have hm' := hR.trans_le hM
  have h₁ : max |x+u| |x| ≤ 2*M := by
    apply max_le
    · linarith only [abs_add_le x u,hu,hd,hM,hm]
    · linarith only [hm,hm']
  have h₂ : M^k ≤ x^k + R^k := by
    unfold M
    rcases le_total |x| R with hx|hx
    · rw [max_eq_right hx]
      exact le_add_of_nonneg_left (hk.pow_nonneg _)
    · rw [max_eq_left hx,←abs_pow,abs_of_nonneg (hk.pow_nonneg _)]
      exact le_add_of_nonneg_right (pow_nonneg hR.le _)
  have h₃ : M^(k-1)*R ≤ x^k+R^k := by
    refine (mul_le_mul_of_nonneg_left hM (pow_nonneg hm'.le (k-1))).trans ?_
    rw [←pow_succ,Nat.sub_add_cancel hk']
    exact h₂
  have h := abs_pow_sub_pow_le (x+u) x k
  rw [add_sub_cancel_left] at h
  refine h.trans ((mul_le_mul (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _))
    (pow_le_pow_left₀ ((abs_nonneg _).trans (le_max_left _ _)) h₁ (k-1))
    (by positivity) (by positivity)).trans ?_)
  rw [shiftCost,div_mul_eq_mul_div,le_div_iff₀ hR,mul_pow]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ d * k * 2^(k-1)))

def shiftedMoment (i : Fin 4) (k : ℕ) (β : ℝ) (u : Site) :=
  ∑' x, coordinatePower i k (x+u) * G β x

theorem shift_sum (i : Fin 4) (hβ : 0 ≤ β) (hs : Summable (G β))
    {r k : ℕ} {u : Site} (hu : (maxRadius u : ℝ) ≤ (r:ℝ)+1)
    (hk : Even k) (hk' : 1 ≤ k) :
    let c := shiftCost k (maxRadius u) ((r:ℝ)+1)
    HasSum (fun x => coordinatePower i k (x+u) * G β x) (shiftedMoment i k β u) ∧
    |shiftedMoment i k β u - axialMoment i k β| ≤
      c * (axialMoment i k β + ((r:ℝ)+1)^k * chi β) := by
  let R := (r:ℝ)+1
  let c := shiftCost k (maxRadius u) R
  let f := fun x => coordinatePower i k x * G β x
  let g := fun x => coordinatePower i k (x+u) * G β x
  let H := fun x => c * (f x + R^k * G β x)
  have hR : 0 < R := by positivity
  have hh : HasSum H (c * (axialMoment i k β + R^k * chi β)) :=
    ((axialMoment_summable hβ hs i k).hasSum.add (hs.hasSum.mul_left (R^k))).mul_left c
  have h (x : Site) : ‖g x - f x‖ ≤ H x := by
    dsimp [g,H,f,coordinatePower]
    rw [←sub_mul,abs_mul,abs_of_nonneg (G_nonneg hβ x),
      Int.cast_add]
    exact (mul_le_mul_of_nonneg_right
      (power_shift (x := x i) hR (coord_abs_le u i) hu hk hk') (G_nonneg hβ x)).trans_eq (by ring)
  have hd := Summable.of_norm_bounded _ hh.summable h
  have hf : Summable f := axialMoment_summable hβ hs i k
  have hg : Summable g := (hd.add hf).congr (fun x => sub_add_cancel _ _)
  refine ⟨hg.hasSum,?_⟩
  change |(∑' x, g x) - ∑' x, f x| ≤ _
  rw [←hg.tsum_sub hf,←Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm (IsingCurrent.summable_real_norm hd)).trans
    (((IsingCurrent.summable_real_norm hd).tsum_le_tsum h hh.summable).trans_eq hh.tsum_eq)

theorem shift_relative (i : Fin 4) (hβ : 0 ≤ β) (hs : Summable (G β))
    {r k : ℕ} {u : Site} (hr : SmallBall β r) (hu : (maxRadius u : ℝ) ≤ (r:ℝ)+1)
    (hk : Even k) (hk' : 1 ≤ k) :
    |shiftedMoment i k β u - axialMoment i k β| ≤
      9 * shiftCost k (maxRadius u) ((r:ℝ)+1) * axialMoment i k β := by
  have h := axialMoment_lower i hβ hs hr hk
  have h0 : 0 ≤ shiftCost k (maxRadius u) ((r:ℝ)+1) := by unfold shiftCost; positivity
  refine (shift_sum i hβ hs hu hk hk').2.trans ?_
  linarith only [mul_le_mul_of_nonneg_left h h0]

def shiftedRow (β : ℝ) (H : Site → ℝ) (u : Site) := ∑' x, H (x+u) * G β x

theorem heavy_shift (i : Fin 4) (hβ : 0 < β) (hs : Summable (G β))
    {r : ℕ} {u : Site} (hr : SmallBall β r) (hu : (maxRadius u : ℝ) ≤ (r:ℝ)+1) :
    Summable (fun x => heavy i β (x+u) * G β x) ∧
    |shiftedRow β (heavy i β) u - 1| ≤ 9 * shiftCost 16 (maxRadius u) ((r:ℝ)+1) := by
  have hk : Even 16 := by decide
  have h := (shift_sum i hβ.le hs hu hk (by decide)).1.div_const (axialMoment i 16 β)
  have hh : HasSum (fun x => heavy i β (x+u) * G β x)
      (shiftedMoment i 16 β u / axialMoment i 16 β) :=
    h.congr_fun fun x => by dsimp [heavy]; ring
  have hm := axialMoment16_pos i hβ hs
  refine ⟨hh.summable,?_⟩
  rw [shiftedRow,hh.tsum_eq,div_sub_one hm.ne',abs_div,abs_of_pos hm,div_le_iff₀ hm]
  exact shift_relative i hβ.le hs hr hu hk (by decide)

theorem light_shift (i : Fin 4) (hβ : 0 < β) (hs : Summable (G β))
    {r : ℕ} {u : Site} (hr : SmallBall β r) (hu : (maxRadius u : ℝ) ≤ (r:ℝ)+1) :
    Summable (fun x => light i β (x+u) * G β x) ∧
    |shiftedRow β (light i β) u - (5/4 + (1/(10*height i β))*m2 i β)| ≤
      (9/10) * shiftCost 2 (maxRadius u) ((r:ℝ)+1) := by
  have h := (shift_sum i hβ.le hs hu even_two (by decide)).1
  have hc := chi_pos hβ.le hs
  have hp := height_pos i hβ hs
  have hh : HasSum (fun x => light i β (x+u) * G β x)
      ((5/4 * chi β + (1/(10*height i β))*shiftedMoment i 2 β u)/chi β) := by
    have h' := ((hs.hasSum.mul_left (5/4)).add (h.mul_left (1/(10*height i β)))).div_const (chi β)
    exact h'.congr_fun fun x => by dsimp [light]; ring
  refine ⟨hh.summable,?_⟩
  have he : shiftedRow β (light i β) u - (5/4 + (1/(10*height i β))*m2 i β) =
      (shiftedMoment i 2 β u - axialMoment i 2 β) / (10 * height i β * chi β) := by
    rw [shiftedRow,hh.tsum_eq,add_div,mul_div_cancel_right₀ _ hc.ne',m2]
    ring
  have hh' : axialMoment i 2 β ≤ height i β * chi β :=
    (div_le_iff₀ hc).mp (le_add_of_nonneg_right (by norm_num))
  have h0 : 0 ≤ shiftCost 2 (maxRadius u) ((r:ℝ)+1) := by unfold shiftCost; positivity
  rw [he,abs_div,abs_of_pos (by positivity : 0 < 10 * height i β * chi β),
    div_le_iff₀ (by positivity : 0 < 10 * height i β * chi β)]
  refine (shift_relative i hβ.le hs hr hu even_two (by decide)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hh' h0]

end
end IsingLattice.Endpoint
