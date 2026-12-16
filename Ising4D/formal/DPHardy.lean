import Ising4D.formal.DPLattice

/-!
# The full interval in the lattice Hardy inequality

The sharp length is the infimum over real radii, with the value
infinity for the empty set. Testing r ≤ L amounts to testing every
smaller real radius. This convention includes equality at the first
admissible radius.
-/

namespace IsingLattice
open Real Finset
noncomputable section

/-- The order relation r ≤ L_* from Definition 1.1 of Duminil-Copin
and Panis, phrased without choosing a value for the empty infimum. -/
def InSharpRange (β : ℝ) (r : ℕ) : Prop :=
  ∀ t : ℝ, 1 ≤ t → t < r → ∀ S : Finset Site, (0 : Site) ∈ S →
    (∀ u ∈ S, ∀ v ∈ S, (maxRadius (v-u):ℝ) ≤ 2*t) → 1/2 ≤ β * exitTotal S β

variable {β : ℝ} {r m k : ℕ}

theorem InSharpRange.excludes (h : InSharpRange β r) {l : ℕ} (hl : l < r) :
    ¬ AtSharpScale β l := by
  rintro ⟨S,hl',h0,hd,hc⟩
  refine not_le_of_gt hc (h l (by exact_mod_cast hl') (by exact_mod_cast hl) S h0 ?_)
  intro u hu v hv
  exact_mod_cast hd u hu v hv

theorem critical_in_range (r : ℕ) : InSharpRange betaC r := by
  intro t ht hr S h0 hd
  by_contra! hc
  have hh : 1 ≤ r := by exact_mod_cast (ht.trans hr.le)
  refine critical_no_exit r ⟨S,hh,h0,?_,hc⟩
  intro u hu v hv
  exact_mod_cast (hd u hu v hv).trans (mul_le_mul_of_nonneg_left hr.le (by norm_num :
    (0:ℝ) ≤ 2))

def hardyAxial : ℝ := dpConstant / (1283 * betaC)
def latticeHardy : ℝ := hardyConstant hardyAxial (initialAxis dpStart)

theorem hardyAxial_pos : 0 < hardyAxial :=
  div_pos dpConstant_pos (mul_pos (by norm_num) critical_point_bounds.1)

theorem latticeHardy_pos : 0 < latticeHardy :=
  hardyConstant_pos hardyAxial_pos (initialAxis_pos _)

theorem InSharpRange.axial (h : InSharpRange β (4*r)) (hc : β ∈ Set.Icc (betaC/2) betaC) :
    AxialInput (G β) dpStart r hardyAxial := by
  intro n hn hnr
  have hβ := (half_pos critical_point_bounds.1).le.trans hc.1
  have h₁ := dpStart_pos.trans hn
  have hp := dp_lower hβ hc.2 hn (h.excludes (by omega))
  have hq := dpDen_upper hβ (mms_upper hβ) h₁
  have hs : 0 ≤ axialPrefix (G β) (4*n+1) :=
    add_nonneg zero_le_one (sum_nonneg fun k _ => mul_nonneg (by positivity) (G_nonneg hβ _))
  have hg := G_nonneg hβ (axis n)
  unfold hardyAxial
  rw [div_le_iff₀ (mul_pos (by norm_num : (0:ℝ) < 1283) critical_point_bounds.1)]
  apply hp.trans
  exact (mul_le_mul_of_nonneg_left hq (mul_nonneg hβ hg)).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc.2 hg)
      (by positivity)).trans_eq (by ring))

/-- Lemma hardy, with n=m+k. The coefficient does not depend on
the temperature or the interval. -/
theorem annular_hardy (hc : β ∈ Set.Icc (betaC/2) betaC)
    (h : InSharpRange β (4*scale (m+k))) :
    latticeHardy * log (1 + latticeHardy * k / partialSum (axial (G β)) m ^ 2) ≤
      4 * 8^4 * (bubble (G β) (2 * 2^(m+k)) - bubble (G β) (2 * 2^m)) :=
  annular_from_dp (near_axial _ hc) (G_zero ((half_pos critical_point_bounds.1).le.trans hc.1))
    hardyAxial_pos (initialAxis_pos _) (initialAxis_le hc.1 (near_axial _ hc))
    (h.axial hc) m k le_rfl

theorem uniform_loglog (hc : β ∈ Set.Icc (betaC/2) betaC) (hk : 3 ≤ k)
    (h : InSharpRange β (4*k)) :
    log (log k) ≤ logBubbleConstant latticeHardy * bubble (G β) k :=
  loglog_bubble (near_axial _ hc) (G_zero ((half_pos critical_point_bounds.1).le.trans hc.1))
    hardyAxial_pos (initialAxis_pos _) (initialAxis_le hc.1 (near_axial _ hc))
    (h.axial hc) hk le_rfl

end
end IsingLattice
