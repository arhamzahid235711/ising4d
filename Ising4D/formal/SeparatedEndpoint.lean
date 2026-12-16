import Ising4D.formal.SeparatedConvolution

/-!
# The unrestricted endpoint difference in a separated finite region

The displacement is X−Y. At a signed nearest-neighbour direction
e the convolution is therefore separated by z+e. The same bound
holds in each direction, before the average over the eight bonds.
-/

namespace IsingLattice.Spectral

noncomputable section

open Real Finset Endpoint
open scoped Classical

variable {β R K : ℝ}

def regionChange : Site × Site ≃ Site × Site where
  toFun p := (p.2,p.2-p.1)
  invFun p := (p.1-p.2,p.1)
  left_inv p := by simp
  right_inv p := by simp

theorem region_majorant (hβ : 0 ≤ β) (hs : Summable (G β)) (A : Finset Site) (e : Site) :
    testMass (majorant (G β)) (regionTest A) e =
      ∑ z ∈ A, ∑' x : Site, G β x * G β (x-(z+e)) := by
  have hb (z : Site) : |regionTest A z| ≤ 1 := by
    unfold regionTest
    split <;> norm_num
  let F := tested (majorant (G β)) (regionTest A) e
  have hf : Summable F := majorant_bounded (G_nonneg hβ) hs hb e
  have hu : Summable (fun p => F (regionChange p)) := regionChange.summable_iff.mpr hf
  change (∑' p, F p) = _
  rw [← regionChange.tsum_eq F,hu.tsum_prod]
  rw [tsum_eq_sum (s:=A)]
  · refine sum_congr rfl fun z hz => tsum_congr fun x => ?_
    simp [F,tested,majorant,regionChange,regionTest,hz,sub_add_eq_sub_sub]
  intro z hz
  simp [F,tested,majorant,regionChange,regionTest,hz]

theorem region_separated (hr : 4 ≤ R) (z e : Site)
    (hz : 3*R ≤ 4*(maxRadius z:ℝ)) (he : l1 e = 1) :
    R ≤ 2*(maxRadius (z+e):ℝ) := by
  have hl := (maxRadius_le_l1 _).trans he.le
  have hm := maxRadius_add_le (z+e) (-e)
  rw [add_neg_cancel_right,maxRadius_neg] at hm
  have hh : (maxRadius z:ℝ) ≤ (maxRadius (z+e):ℝ)+1 := by
    exact_mod_cast hm.trans (Nat.add_le_add_left hl _)
  linarith only [hr,hz,hh]

theorem region_direction (hβ : 0 ≤ β) (hs : Summable (G β)) (hr : 4 ≤ R)
    (hk : ∀ z : Site, R ≤ 2*(maxRadius z:ℝ) →
      (∑' x : Site, G β x * G β (x-z)) ≤ K)
    (A : Finset Site) (ha : ∀ z ∈ A, 3*R ≤ 4*(maxRadius z:ℝ)) :
    directions (testMass (majorant (G β)) (regionTest A)) ≤ 8*((A.card:ℝ)*K) := by
  have he (e : Site) (h : l1 e = 1) :
      testMass (majorant (G β)) (regionTest A) e ≤ (A.card:ℝ)*K := by
    rw [region_majorant hβ hs,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun z hz => hk _ (region_separated hr z e (ha z hz) h)
  rw [← directions_const]
  exact sum_le_sum fun i _ => add_le_add (he _ (l1_step i)) (he _ (by rw [l1_neg,l1_step]))

theorem separated_endpoint :
    ∃ C : ℝ, 0 < C ∧ ∀ (β R : ℝ), 0 ≤ β → β < betaC → 4 ≤ R → R^2 ≤ chi β →
      ∀ A : Finset Site, (∀ z ∈ A, 3*R ≤ 4*(maxRadius z:ℝ)) →
      unrestrictedEndpoint β (regionTest A) ≤ C*A.card*(√(chi β)/R)/chi β^2 := by
  obtain ⟨C,hC,h⟩ := separated_convolution
  refine ⟨C,hC,?_⟩
  intro β R hβ hc hr hχ A ha
  have hs := summable_of_lt_betaC hβ hc
  have hk := h β R hβ hc hr hχ
  rw [unrestrictedEndpoint]
  refine (div_le_div_of_nonneg_right (region_direction hβ hs hr hk A ha)
    (by positivity : 0 ≤ 8*chi β^2)).trans_eq ?_
  ring

end
end IsingLattice.Spectral
