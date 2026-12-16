import Ising4D.formal.SlidingAbsorb
import Ising4D.formal.Peierls
import Ising4D.formal.Sharpness
import Ising4D.formal.SusceptibilityLimit

/-!
# Sliding susceptibility and pointwise infrared bound on the free lattice

Below criticality, summability only bounds the initial supremum.
At criticality take limits of the finite sums on both sides.
The resulting uniform constants are independent of the temperature.
-/

namespace IsingLattice.Sliding

open Finset Filter
open scoped Classical Topology
noncomputable section

variable {β : ℝ} {r p k m : ℕ}

open PalmEstimate

def constant : ℝ := 8*localCost

theorem constant_pos : 0 < constant := mul_pos (by norm_num) localCost_pos

theorem upper_chi (hβ : 0 ≤ β) (hG : Summable (G β)) (r : ℕ) :
    Upper β r (chi β) := by
  intro k
  rcases eq_zero_or_pos (k*r) with h|h
  · simpa [normalizedSpin,h] using (chi_pos hβ hG).le
  have hu : (1:ℝ) ≤ ↑(k*r) := by exact_mod_cast h
  refine (div_le_self (show 0 ≤ spinSum β (k*r) from sum_nonneg
    (fun _ _ => G_nonneg hβ _)) (one_le_pow₀ hu)).trans ?_
  exact hG.sum_le_tsum _ (fun _ _ => G_nonneg hβ _)

theorem multiples (hβ : 0 ≤ β) (hG : Summable (G β)) (hr : 0 < r) :
    Upper β r (2*localCost*normalizedSpin β r) := by
  let f (k : ℕ) := normalizedSpin β (k*r)
  have hb : BddAbove (Set.range f) := by
    refine ⟨chi β,?_⟩
    rintro _ ⟨k,rfl⟩
    exact upper_chi hβ hG r k
  have hs : Upper β r (⨆ k, f k) := fun k => le_ciSup hb k
  have hu : (⨆ k, f k) ≤ localCost*normalizedSpin β r + (⨆ k, f k)/2 :=
    ciSup_le (hs.improve hβ hr)
  intro k
  exact (hs k).trans (by linarith only [hu])

theorem summable_slide (hβ : 0 ≤ β) (hG : Summable (G β)) : SlidingIR β constant := by
  intro r m hr hm
  let k := m/r+1
  have ht : m ≤ k*r := by
    unfold k
    rw [add_mul,one_mul,Nat.mul_comm (m/r) r]
    have h₁ := Nat.div_add_mod m r
    have h₂ := Nat.mod_lt m hr
    omega
  have hk : k*r ≤ 2*m := by
    unfold k
    rw [add_mul,one_mul]
    have h₁ := Nat.div_mul_le_self m r
    omega
  have hp : 0 < m := hr.trans hm
  have hu : normalizedSpin β m ≤ 4*normalizedSpin β (k*r) := by
    have hn : 0 ≤ spinSum β (k*r) := sum_nonneg fun _ _ => G_nonneg hβ _
    have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg (k*r)) (Nat.cast_le.mpr hk : (↑(k*r):ℝ) ≤ ↑(2*m)) 2
    rw [Nat.cast_mul 2 m, Nat.cast_ofNat] at h₁
    have ht' := hp.trans_le ht
    unfold normalizedSpin
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h₁ hn,
      mul_le_mul_of_nonneg_right (spin_sum_mono hβ ht) (sq_nonneg (↑(k*r):ℝ))]
  unfold constant
  linarith only [hu,multiples hβ hG hr k]

theorem normalized_left (hβ : 0 < β) (m : ℕ) :
    Tendsto (fun γ => normalizedSpin γ m) (𝓝[<] β) (𝓝 (normalizedSpin β m)) :=
  (tendsto_finset_sum (box m) (fun x _ => G_tendsto_left hβ x)).div_const _

theorem critical : SlidingIR betaC constant := by
  have hp := betaC_pos ordered_nonempty
  intro r m hr hm
  refine le_of_tendsto_of_tendsto (normalized_left hp m)
    ((normalized_left hp r).const_mul constant) ?_
  have ht : ∀ᶠ γ in 𝓝[<] betaC, 0 < γ :=
    (eventually_gt_nhds hp).filter_mono nhdsWithin_le_nhds
  have hc : ∀ᶠ γ in 𝓝[<] betaC, γ < betaC := self_mem_nhdsWithin
  filter_upwards [ht,hc] with γ hγ he
  exact summable_slide hγ.le (summable_of_lt_betaC hγ.le he) hr hm

/-- Dimension-four Ising case of the sliding-scale infrared estimate.
The proof uses only integer axis and diagonal reflection planes. -/
theorem actual (hβ : 0 ≤ β) (hc : β ≤ betaC) : SlidingIR β constant := by
  rcases hc.eq_or_lt with h|h
  · exact h.symm ▸ critical
  · exact summable_slide hβ (summable_of_lt_betaC hβ h)

theorem slide (hβ : 0 ≤ β) (hc : β ≤ betaC) : Slide β (slideCost constant) :=
  (actual hβ hc).slide hβ

/-- In particular the critical infrared majorant is unconditional. -/
theorem infrared : InfraredMajorant betaC (pointCost constant) :=
  critical.point (betaC_pos ordered_nonempty).le constant_pos.le

theorem infrared_at (hβ : 0 ≤ β) (hc : β ≤ betaC) :
    InfraredMajorant β (pointCost constant) :=
  infrared.lower hβ hc

end
end IsingLattice.Sliding
