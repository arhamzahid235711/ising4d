import Ising4D.formal.LateLimit
import Ising4D.formal.EndpointTail

/-!
# A bounded cut estimate for the clipped square

The cut radii, gap comparisons, complementary mark upper tests and
sums of their costs remain explicit inputs. The clipped square sees no
shift when the two separated roots have the same tested coordinate.
-/

namespace IsingLattice.FreeEndpoint

noncomputable section

open Filter Endpoint Thermal
open scoped Topology

theorem clip_orthogonal (i : Fin 4) (R : ℝ) (c d : Site) (h : c i = d i) (v : Site) :
    clipSquare i R (v+(d-c)) = clipSquare i R v := by
  simp [clipSquare,coordinatePower,h]

/-- All the hypotheses at a fixed temperature. The cross sections and
the chosen roots may depend on that temperature. The scale parameter ε
absorbs the constants of the comparison and price estimates. -/
def CutData (β ε : ℝ) (i : Fin 4) (R : ℝ) : Prop :=
  ∃ (W : Windows) (B I δ t : ℝ) (c d : Site),
    0 ≤ B ∧ 0 ≤ I ∧ InfraredMajorant β I ∧ Costs β B I ε δ t W ∧
    ε ≤ 1 ∧ 1 ≤ W.n ∧ maxRadius c ≤ W.n ∧ maxRadius d ≤ W.n ∧ c i = d i ∧
    (∀ x, maxRadius x ≤ W.n → ProductsAt β δ W x) ∧
    (∀ x, maxRadius x ≤ W.n → DetourAt β t W x) ∧
    (∀ e, l1 e = 1 → qR β e W.s ≤ (1+ε/2) * q β) ∧
    MarkedAt β c d (clipSquare i R) (ε/4) (ε^2/2)

theorem clipped_of_cuts {β ε R : ℝ} (hβ : 0 ≤ β) (hs : Summable (G β))
    (i : Fin 4) (hR : 0 < R) (h : CutData β ε i R) :
    |conditionedEndpoint β (clipSquare i R) - unrestrictedEndpoint β (clipSquare i R)| ≤
      27*ε^2 := by
  obtain ⟨W,B,I,δ,t,c,d,hB,hI,hIR,H,hε,hn,hc,hd,hcd,hprod,hpath,hp,hm⟩ := h
  apply conditioned_of_marks hβ hs hB hI hIR H hε c d hn hc hd hprod hpath hp _
    _ _ (clip_orthogonal i R c d hcd) hm
  · exact fun v => div_nonneg (le_min (sq_nonneg _) hR.le) hR.le
  · exact fun v => (le_abs_self _).trans (clipSquare_bound i hR v)

theorem clipped_rate (i : Fin 4) (K : ℝ)
    (h : ∀ᶠ t in 𝓝[>] 0, ∃ ε : ℝ, 0 ≤ ε ∧ ε ≤ K * T t ^ (-(99:ℝ)/100) ∧
      CutData (betaC-t) ε i (level i t)) :
    ClippedEstimate i (27 * K^2) := by
  filter_upwards [eventual_logSize_lower ordered_nonempty,h] with t ht hdata
  obtain ⟨ht,hc,hT,_⟩ := ht
  obtain ⟨ε,h0,hk,hdata⟩ := hdata
  have hβ := sub_pos.mpr hc
  have hs := summable_of_lt_betaC hβ.le (sub_lt_self _ ht)
  have hR : 0 < level i t :=
    mul_pos (height_pos i hβ hs) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hT) _)
  apply (clipped_of_cuts hβ.le hs i hR hdata).trans
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hk 2) (by norm_num : (0:ℝ) ≤ 27)).trans
  rw [mul_pow,← Real.rpow_mul_natCast (zero_le_one.trans hT),← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT (by norm_num))
    (by positivity)

end
end IsingLattice.FreeEndpoint
