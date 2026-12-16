import Ising4D.formal.GridGap

/-!
# Uniform fit and the ordinary terminal at logarithmic scales

A common threshold in log M is chosen before the temperature and
the original inner radius l. The minimum radius needed by the
uniform projection bounds is covered by increasing l internally.
-/

namespace IsingLattice.Grid

noncomputable section

open Real Filter PalmEstimate
open scoped Classical Topology

def logPrice (l M : ℕ) : ℝ := exp (-(decayRate*(logGap l M)^((1:ℝ)/4)))

variable {m₀ K₀ : ℕ} {A C ε c : ℝ}

theorem fit (hA : 0 < A) (hε : 0 < ε) (hC : 16 ≤ C) (K₀ m₀ : ℕ) :
    ∃ J₀ : ℝ, ∀ {l M : ℕ}, 1 ≤ l → l < M → J₀ ≤ log M → (log M)^ε ≤ A*logGap l M →
      let K := order (logGap l M)
      K₀ ≤ K ∧ 5 ≤ K ∧ C ≤ log (2+(M:ℝ)) ∧
      (2^K)^(8*K^3+2) * max l m₀ ≤ M ∧ Separation (2^K) M ∧
      log (2+(M:ℝ))^C ≤ ((2^K:ℕ):ℝ) ∧ discount K ≤ logPrice l M := by
  obtain ⟨J₀,hJ⟩ := eventually_atTop.mp
    (order_growth hA hε (show 0 < C by linarith) (max K₀ 5))
  refine ⟨max J₀ (max C (2*log m₀)),?_⟩
  intro l M hl hM hlarge hg
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hlarge
  obtain ⟨hC',hm⟩ := max_le_iff.mp h₂
  obtain ⟨hx,hy,hz⟩ := hJ _ h₁ _ hg
  obtain ⟨hk,hk'⟩ := max_le_iff.mp hy
  have h₀ := hl.trans hM.le
  have hM' : (0:ℝ) < M := by exact_mod_cast h₀
  have h₃ : 3 ≤ log M := by linarith only [hC,hC']
  obtain ⟨hs,hp⟩ := order_power hC h₀ h₃ hz
  have hδ : 0 ≤ logGap l M := by
    apply le_min
    · exact sub_nonneg.mpr
        (log_le_log (by exact_mod_cast hl : (0:ℝ) < l) (Nat.cast_le.mpr hM.le))
    · linarith only [h₃]
  have hu := max_room hl h₀ (m := m₀) (by linarith only [hm]) hδ (by omega)
  exact ⟨hk,hk',hC'.trans (log_le_log hM' (le_add_of_nonneg_left (by norm_num))),hu,
    hs,hp,order_discount hx⟩

/-- Uniform comparison with the constant endpoint weight at both
factors, arbitrary deletions, and arbitrary joint tests. -/
theorem Ceiling.ordinary_gap (s : Ceiling c m₀) (hA : 0 < A) (hε : 0 < ε) :
    ∃ J₀ : ℝ, ∀ {l M : ℕ} {t : ℝ} (o : Site), 0 < t → t ≤ betaC/2 →
      Cutoff t M → 1 ≤ l → l < M → J₀ ≤ log M → (log M)^ε ≤ A*logGap l M →
      Comparison (betaC-t) o (fun _ => (chi (betaC-t))⁻¹) l l M (logPrice l M) := by
  obtain ⟨K₀,hK⟩ := eventually_atTop.mp s.ordinary
  obtain ⟨J₀,hJ⟩ := fit hA hε (le_refl (16:ℝ)) K₀ m₀
  refine ⟨J₀,?_⟩
  intro l M t o ht ht' hcut hl hM hj hg
  obtain ⟨hk,_,_,hr,hs,_,hd⟩ := hJ hl hM hj hg
  have he := hK _ hk o ht ht' hcut (le_max_right l m₀) hr hs
  exact he.restrict (le_max_left _ _) ((le_max_left _ _).trans
    (level_lower hs.positive _ _)) le_rfl hd

end
end IsingLattice.Grid
