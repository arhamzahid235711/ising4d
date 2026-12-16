import Ising4D.formal.PalmInfinity
import Ising4D.formal.InfraredSum

/-!
# Spin estimates and the spacing of the visit clock

Two uses of the ordinary bubble remain separate. The pointwise
infrared estimate bounds an absolute clock increment per doubling.
A sliding estimate bounds the relative increment in a long annulus.
Throughout this argument the clock is the sum of squared visit
probabilities. No sharp equivalence with the spin bubble is used.
-/

namespace IsingLattice.PalmEstimate

open Finset Filter Real
open scoped Classical Topology
noncomputable section

variable {β A C K a d ε : ℝ} {L r U n : ℕ}

/-- Mean number of common sites observed up to radius r. -/
def mass (β : ℝ) (r : ℕ) : ℝ := weightSum β (box r)

theorem mass_mono (β : ℝ) : Monotone (mass β) :=
  fun _ _ h => weightSum_mono β (box_mono h)

theorem mass_band (β : ℝ) (hr : r ≤ U) :
    weightSum β (radialBand r U) = mass β U - mass β r :=
  eq_sub_iff_add_eq.mpr (sum_sdiff (box_mono hr))

theorem mass_inc (hβ : 0 ≤ β) (hG : Summable (G β)) (hr : r ≤ U) :
    mass β U - mass β r ≤ 4 * (bubble (G β) U - bubble (G β) r) := by
  rw [← mass_band β hr,weightSum_band hr]
  exact mul_le_mul_of_nonneg_left (visitBubble_increments hβ hG hr).2 (by norm_num)

theorem mass_one (hβ : 0 ≤ β) (hG : Summable (G β)) : mass β 1 ≤ 324 := by
  calc
    _ ≤ ∑ _ ∈ box 1, (2:ℝ)^2 := by
      change (∑ x ∈ box 1, visit β x^2) ≤ _
      refine sum_le_sum fun x _ => ?_
      have h := visit_bounds hβ hG x
      exact pow_le_pow_left₀ ((G_nonneg hβ x).trans h.1)
        (h.2.trans (by linarith only [G_le_one hβ x])) 2
    _ = _ := by norm_num [box_card]

theorem mass_double (hβ : 0 ≤ β) (hG : Summable (G β)) (hA : InfraredMajorant β A)
    (hr : 0 < r) : mass β (2*r) - mass β r ≤ 2500*A^2 := by
  linarith only [mass_inc hβ hG (show r ≤ 2*r by omega), hA.shell hβ hr]

theorem dyadic_cover (hL : 0 < L) (hr : 2*L ≤ r) :
    ∃ k : ℕ, r ≤ 2^k*L ∧ (k:ℝ) ≤ 2/log 2 * (log r - log L) := by
  have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
  have hr' : 2 * (L:ℝ) ≤ r := by exact_mod_cast hr
  have hr'' : 0 < (r:ℝ) := by linarith
  have hratio : (2:ℝ) ≤ r/L := (le_div_iff₀ hL').mpr hr'
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near (by linarith : (1:ℝ) ≤ r/L)
    (show (1:ℝ) < 2 by norm_num)
  refine ⟨k+1, ?_, ?_⟩
  · exact_mod_cast ((div_lt_iff₀ hL').mp hk').le
  · have h₂ := log_le_log (by norm_num) hratio
    have h₃ := log_le_log (by positivity) hk
    rw [log_pow] at h₃
    rw [← log_div hr''.ne' hL'.ne',div_mul_eq_mul_div]
    push_cast
    apply (le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr
    linarith only [h₂,h₃]

theorem doubling_sum {f : ℕ → ℝ}
    (h : ∀ m, L ≤ m → f (2*m) - f m ≤ K) (k : ℕ) :
    f (2^k*L) - f L ≤ k*K := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hl : L ≤ 2^k*L := Nat.le_mul_of_pos_left L (by positivity)
    rw [pow_succ',mul_assoc]
    push_cast
    linarith only [ih,h _ hl]

/-- The ordinary spin bubble slide inequality, written without division. -/
def Slide (β C : ℝ) : Prop :=
  ∀ ⦃L r : ℕ⦄, 2 ≤ L → 2*L ≤ r →
    (bubble (G β) r - bubble (G β) L) * log L ≤
      C * bubble (G β) L * (log r - log L)

/-- A more local sufficient criterion for the slide. -/
theorem slide_from_shell (hC : 0 ≤ C) (h : ∀ ⦃L m : ℕ⦄, 2 ≤ L → L ≤ m →
    (bubble (G β) (2*m) - bubble (G β) m) * log L ≤ C * bubble (G β) L) :
    Slide β (2/log 2*C) := by
  intro L r hL hr
  have hl : 0 < L := by omega
  have hp : (1:ℝ) ≤ L := by exact_mod_cast show 1 ≤ L by omega
  have hb : 0 ≤ bubble (G β) L := sum_nonneg (fun _ _ => sq_nonneg _)
  obtain ⟨k,hk,hk'⟩ := dyadic_cover hl hr
  have hs := doubling_sum (f := fun m => bubble (G β) m * log L)
    (K := C*bubble (G β) L)
    (fun m hm => by rw [← sub_mul]; exact h hL hm) k
  rw [← sub_mul] at hs
  refine (mul_le_mul_of_nonneg_right
    (sub_le_sub_right (bubble_mono (G β) hk) _) (log_nonneg hp)).trans (hs.trans ?_)
  exact (mul_le_mul_of_nonneg_right hk' (mul_nonneg hC hb)).trans (le_of_eq (by ring))

/-- One common constant simplifies both absolute and relative estimates. -/
def growthCost (A C : ℝ) : ℝ := max 324 (max (2500*A^2) (max (2/log 2*(2500*A^2)) (4*C)))

theorem growthCost_bounds (A C : ℝ) :
    324 ≤ growthCost A C ∧ 2500*A^2 ≤ growthCost A C ∧
    2/log 2*(2500*A^2) ≤ growthCost A C ∧ 4*C ≤ growthCost A C := by
  unfold growthCost
  simp [le_max_iff]

/-- Four inequalities sufficient for choosing integer observation radii. -/
def Growth (β K : ℝ) : Prop :=
  324 ≤ K ∧ (∀ ⦃r : ℕ⦄, 0 < r → mass β (2*r) - mass β r ≤ K) ∧
  ∀ ⦃L r : ℕ⦄, 2 ≤ L → 2*L ≤ r →
    mass β r - mass β L ≤ K*(log r - log L) ∧
    (mass β r - mass β L)*log L ≤ K*mass β L*(log r - log L)

theorem growth (hβ : 0 ≤ β) (hG : Summable (G β)) (hA : InfraredMajorant β A)
    (hC : 0 ≤ C) (h : Slide β C) : Growth β (growthCost A C) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := growthCost_bounds A C
  refine ⟨h₁, fun _ hr => (mass_double hβ hG hA hr).trans h₂, ?_⟩
  intro L r hL hr
  have hl : 0 < L := by omega
  have h₀ : 0 < (L:ℝ) := by exact_mod_cast hl
  have h' : L ≤ r := by omega
  have hg := sub_nonneg.mpr (log_le_log h₀ (Nat.cast_le.mpr h'))
  constructor
  · obtain ⟨k,hk,hk'⟩ := dyadic_cover hl hr
    have hs := doubling_sum (f := mass β)
      (fun m hm => mass_double hβ hG hA (hl.trans_le hm)) k
    refine (sub_le_sub_right (mass_mono β hk) _).trans (hs.trans ?_)
    refine (mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ 2500*A^2)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h₃ hg
  · have hp : (1:ℝ) ≤ L := by exact_mod_cast show 1 ≤ L by omega
    have hm := mul_le_mul_of_nonneg_right (mass_inc hβ hG h') (log_nonneg hp)
    have hu : 0 ≤ mass β L := weightSum_nonneg _ _
    have hb := bubble_le_clock hβ hG L
    have ht := (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 4*C)).trans
      (mul_le_mul_of_nonneg_right h₄ hu)
    refine hm.trans (le_trans ?_ (mul_le_mul_of_nonneg_right ht hg))
    linarith only [h hL hr]

end
end IsingLattice.PalmEstimate
