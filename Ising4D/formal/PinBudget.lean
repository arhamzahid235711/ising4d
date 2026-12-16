import Ising4D.formal.PinUpper
import Ising4D.formal.NarrowStep

/-!
# Four-terminal costs at fixed logarithmic offsets

The outer point may be much farther than the radius where the gap
comparison ends. The power loss for a weak leg occurs only in the
path term. The same path budget also works if the clock defining
the threshold increases by a bounded factor.
-/

namespace IsingLattice.Narrow
noncomputable section
open Filter Real Thermal PalmEstimate Charges Grid
open scoped Topology

variable {t s a b c d K : ℝ} {ε : ℝ → ℝ}

def pinCap (t : ℝ) := 1 + (4*irCost)*(T t)^8

theorem Poly.pin_cap : Poly pinCap :=
  (Poly.const zero_le_one).add ((Poly.const
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) irCost_pos.le)).mul (Poly.clock.pow 8))

theorem cap_le (hs : 0 < T s) (h : T s ≤ 4*T t) :
    0 ≤ pinRowCap irCost (threshold s) ∧ pinRowCap irCost (threshold s) ≤ pinCap t := by
  have hi := irCost_pos
  have ht := threshold_pos hs
  unfold pinRowCap pinCap
  refine ⟨by positivity, add_le_add le_rfl ?_⟩
  rw [threshold,div_div_eq_mul_div,div_le_iff₀ (by norm_num)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le h 8)
    (by positivity : 0 ≤ 4*irCost)).trans_eq (by rw [mul_pow]; ring)

def pathCharge (K : ℝ) (ε : ℝ → ℝ) (a b t : ℝ) :=
  (ε t + ε t) + pinCap t * pinCap t * (K * pathProfile (radius b t) (radius a t)) +
    1*1*(K * pathProfile (radius b t) (radius a t))

theorem Rapid.path_charge (ha : 0 < a) (hab : a < b) (hK : 0 ≤ K) (he : Rapid ε) :
    Rapid (pathCharge K ε a b) := by
  have h := (Poly.const hK).mul_rapid (Rapid.path ha hab)
  exact ((he.add he).add ((Poly.pin_cap.mul Poly.pin_cap).mul_rapid h)).add
    ((Poly.const (mul_nonneg zero_le_one zero_le_one)).mul_rapid h)

theorem pin_error_le (hs : 0 < T s) (h : T s ≤ 4*T t) (hK : 0 ≤ K)
    (he : 0 ≤ ε t) (a b : ℝ) :
    let x := pinError irCost (threshold s) K (ε t) (radius b t) (radius a t)
    0 ≤ x ∧ x ≤ pathCharge K ε a b t := by
  have hp : 0 ≤ K * pathProfile (radius b t) (radius a t) := by unfold pathProfile; positivity
  obtain ⟨hl,hu⟩ := cap_le hs h
  refine ⟨add_nonneg (add_nonneg (add_nonneg he he)
    (mul_nonneg (mul_nonneg hl hl) hp)) (mul_nonneg (by norm_num) hp),
    add_le_add (add_le_add le_rfl ?_) le_rfl⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul hu hu hl (hl.trans hu)) hp

theorem Rapid.pin_error_shifted (ha : 0 < a) (hab : a < b) (hK : 0 ≤ K) (he : Rapid ε)
    (n : ℕ) : ∀ᶠ t in 𝓝[>] 0, ∀ s, 0 < T s → T s ≤ 4*T t →
    let x := pinError irCost (threshold s) K (ε t) (radius b t) (radius a t)
    0 ≤ x ∧ x ≤ 1/T t^n := by
  filter_upwards [CutoffRange.eventually,Rapid.path_charge ha hab hK he n,he 0]
    with t ht hx hv s hs h
  have hh := ht.pos
  have hp := pin_error_le hs h hK (ε := ε) hv.1 a b
  exact ⟨hp.1,hp.2.trans ((le_div_iff₀ (by positivity)).mpr hx.2)⟩

theorem Rapid.pin_error (ha : 0 < a) (hab : a < b) (hK : 0 ≤ K) (he : Rapid ε) :
    Rapid (fun t => pinError irCost (threshold t) K (ε t) (radius b t) (radius a t)) := by
  intro n
  filter_upwards [CutoffRange.eventually,Rapid.pin_error_shifted ha hab hK he n] with t ht hh
  have hp := ht.pos
  have h := hh t hp (by linarith)
  exact ⟨h.1,(le_div_iff₀ (by positivity)).mp h.2⟩

theorem Poly.thermal : Poly (fun t => betaC-t) := by
  apply (Poly.const critical_point_bounds.1.le).bound
  filter_upwards [CutoffRange.eventually] with t ht
  exact ⟨ht.subcritical.1,ht.subcritical.2.1⟩

theorem Rapid.pin_charge (hc : 0 < c) (hcd : c < d) (he : Rapid ε) :
    Rapid (fun t => chargePinError (betaC-t) (betaC/2) 2 irCost (ε t)
        (radius d t) (radius c t)) := by
  have hr : 0 ≤ rootCost (betaC/2) :=
    Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (G_nonneg (half_pos critical_point_bounds.1).le _)
  have h := ((Rapid.gap hc hcd).mul (Poly.const hr)).add he
  exact Poly.thermal.mul_rapid ((Poly.const (by norm_num : (0:ℝ) ≤ 16)).mul_rapid (h.add h))

theorem Rapid.pin_price (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hK : 0 ≤ K) :
    Rapid (fun t => pinPriceCost (betaC-t) (betaC/2) irCost (threshold t) K 2
      (logPrice (radius b t) (radius a t)) (radius d t) (radius c t) (radius b t)) := by
  have h := Rapid.mesh ha hab
  exact (((Poly.const (by norm_num : (0:ℝ) ≤ 16)).mul Poly.thermal).mul_rapid
    (Rapid.pin_error (ha.trans hab) hbc hK h)).add
      (Rapid.pin_charge ((ha.trans hab).trans hbc) hcd h)

end
end IsingLattice.Narrow
