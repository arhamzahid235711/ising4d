import Ising4D.formal.GridDecay
import Ising4D.formal.GridComparison

/-!
# The quantitative geometry at integer K

The meshes require D = 2^K, a common logarithmic separation from
all polynomial factors, and enough room for two arrays of K³ bands.
Each numerical charge and each projection error is then at most
exp(-K/A). The comparison is at most exp(-K/(2A)).
-/

namespace IsingLattice.Grid

noncomputable section

open Real Filter
open scoped Classical Topology

def size (K : ℕ) : ℝ := ((K^3:ℕ):ℝ)+1

variable {B C c γ : ℝ} {K D m n M : ℕ}

theorem cap_large (hK : 1 ≤ K) : 1 ≤ cap K := by
  have hh : (1:ℝ) ≤ K := by exact_mod_cast hK
  exact one_le_mul_of_one_le_of_one_le capFactor_large (one_le_pow₀ hh)

theorem residual_eq (hK : 1 ≤ K) :
    exp (-((K^3:ℕ):ℝ)*(cap K)⁻¹) = decay K := by
  have h₀ : 0 < (K:ℝ) := by exact_mod_cast hK
  have hA := capFactor_pos
  unfold decay cap
  push_cast
  congr 1
  field_simp
  ring

/-- Only M and the local bound H can still depend on the temperature.
Their product H M² must have the fixed upper bound P. -/
theorem eventual_plan (hB : 0 ≤ B) (hC : 0 ≤ C) (hc : 0 < c) (P : ℝ) :
    ∀ᶠ K : ℕ in atTop, ∀ (M : ℕ) (H : ℝ), Separation (2^K) M →
      0 ≤ H → H*(M:ℝ)^2 ≤ P →
      Nonempty (Plan B C c H (decay K/2) (decay K) (decay K/2)
        (decay K) (size K) (2^K) M (K^3)) := by
  filter_upwards [eventually_ge_atTop 1,price_decay B C c P,
    constant_decay (neutralFactor B C),half_decay (gradientCost/c)]
      with K hK hu hg hη M H u hH hP
  have hT := zero_lt_one.trans_le (cap_large hK)
  have hα := inv_nonneg.mpr hT.le
  have hα' := inv_le_one_of_one_le₀ (cap_large hK)
  have h₀ := decay_pos K
  have hp : 36 * ((K-1+1:ℕ):ℝ)^2 * markCost ≤ cap K := by
    rw [Nat.sub_add_cancel hK,cap]
    linarith only [mul_le_mul_of_nonneg_right capFactor_moment (sq_nonneg (K:ℝ))]
  have he : decay K / 2 + decay K / 2 = decay K := by ring
  refine ⟨u.plan hB hC hc hH hP hT hα hα' (inv_mul_cancel₀ hT.ne').le hp hη
    (by positivity) (he.le.trans (decay_le K)) he.le h₀.le le_rfl le_rfl
    (residual_eq hK).le hg ?_⟩
  rwa [Nat.sub_add_cancel hK]

/-- Both displacements and all volumes share one bound. No
normalisation of either projected current is required. -/
theorem eventual_comparison (hB : 0 ≤ B) (hC : 0 ≤ C) (hc : 0 < c) (P : ℝ) :
    ∀ᶠ K : ℕ in atTop, ∀ {γ : ℝ} {m n M : ℕ} {o : Site} {H : ℝ} {h : Site → ℝ},
      Mesh γ B C c (2^K) m M (K^3) → Mesh γ B C c (2^K) n M (K^3) →
      level (2^K) m (K^3) ≤ n → Separation (2^K) M →
      Summable (G γ) → (chi γ)⁻¹ ≤ H → H*(M:ℝ)^2 ≤ P →
      UniformTerminal γ o (level (2^K) n (K^3)) h H (decay K/2) →
      Comparison γ o h m n M (discount K) := by
  filter_upwards [eventual_plan hB hC hc P,discount_le] with K hp hd γ m n M o H h u v hn
    hsep hs hH hP t
  have hχ := zero_le_one.trans (chi_ge_one u.temperature.1 hs)
  obtain ⟨q⟩ := hp M H hsep ((inv_nonneg.mpr hχ).trans hH) hP
  have hη := half_pos (decay_pos K)
  have t' := UniformTerminal.constant u.temperature.1 hs o (level (2^K) n (K^3)) hH hη.le
  exact (q.comparison u v hn hη t t').restrict le_rfl le_rfl le_rfl hd

end
end IsingLattice.Grid
