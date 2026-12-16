import Ising4D.formal.GridFit
import Ising4D.formal.DPLattice

/-!
# The three terminal classes of the annular comparison

The deterministic point is allowed at any distance beyond M, with
a lower spin bound only at the named point. A tilt is an additive
real functional, measured in the dual of the lattice sup norm. That
bound includes every Euclidean tilt with the constant enlarged by
the fixed norm equivalence in dimension four.
-/

namespace IsingLattice.Grid

noncomputable section

open Real Filter PalmEstimate
open scoped Classical Topology

def Admissible (γ : ℝ) (o : Site) (M : ℕ) (c₀ C₀ : ℝ) (h : Site → ℝ) : Prop :=
  h = (fun _ => (chi γ)⁻¹) ∨
    (∃ y : Site, M ≤ maxRadius (y-o) ∧
      c₀ ≤ G γ (y-o) * (1+(maxRadius (y-o):ℝ))^2 * log (2+(maxRadius (y-o):ℝ))^C₀ ∧
      h = fixedWeight γ o y) ∨
    (∃ l : Site →+ ℝ, Summable (tiltedMass γ l) ∧
      (∀ z : Site, |l z| * M ≤ C₀ * maxRadius z) ∧ h = tiltWeight γ l o)

variable {γ c₀ C₀ η : ℝ} {o : Site} {M R D : ℕ} {h : Site → ℝ}

theorem Admissible.uniform (a : Admissible γ o M c₀ C₀ h)
    (hγ : γ ∈ Set.Icc 0 betaC) (hs : Summable (G γ)) (hc : 0 < c₀) (hC : 0 ≤ C₀)
    (hM : 0 < M) (hD : 2 ≤ D) (hR : D^2*R ≤ M)
    (hL : C₀ ≤ log (2+(M:ℝ))) (hd : log (2+(M:ℝ))^C₀ ≤ D)
    (h₁ : gradientCost / c₀ / D ≤ η) (h₂ : C₀ * exp C₀ / D ≤ η) :
    UniformTerminal γ o R h (exp C₀ / chi γ) η := by
  have hχ := zero_lt_one.trans_le (chi_ge_one hγ.1 hs)
  have hH : 0 ≤ exp C₀ / chi γ := by positivity
  rcases a with rfl | ⟨y,hy,hp,rfl⟩ | ⟨l,hl,hm,rfl⟩
  · apply UniformTerminal.constant hγ.1 hs
    · rw [← one_div]
      exact div_le_div_of_nonneg_right (one_le_exp_iff.mpr hC) hχ.le
    · exact le_trans (by positivity) h₂
  · exact UniformTerminal.far hγ hc hC hL hy hp hD hd hR hM h₁ hH
  · have hh : 1 ≤ D := by omega
    exact UniformTerminal.tilt hγ.1 l hl o hC hm hM hh
      ((Nat.mul_le_mul_right _ (le_self_pow₀ hh (by decide : 2 ≠ 0))).trans hR)
      h₂ le_rfl

theorem lattice_ceiling : ∃ c m₀, Ceiling c m₀ :=
  ceiling_of_dp dp_lattice dpStart_pos dpConstant_pos

/-- Both the cutoff and the constants are independent of the
temperature, displacement, actual endpoint law, and reduced graphs. -/
theorem admissible_gap {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε)
    (hc : 0 < c₀) (hC : 0 ≤ C₀) :
    ∃ J₀ : ℝ, ∀ {l M : ℕ} {t : ℝ} (o : Site) (h : Site → ℝ),
      0 < t → t ≤ betaC/2 → Cutoff t M →
      1 ≤ l → l < M → J₀ ≤ log M → (log M)^ε ≤ A*logGap l M →
      Admissible (betaC-t) o M c₀ C₀ h →
      Comparison (betaC-t) o h l l M (logPrice l M) := by
  obtain ⟨c,m₀,s⟩ := lattice_ceiling
  obtain ⟨K₀,hK⟩ := eventually_atTop.mp
    ((s.compare (exp C₀)).and ((half_decay (gradientCost / c₀)).and
      (half_decay (C₀ * exp C₀))))
  obtain ⟨J₀,hJ⟩ := fit hA hε (le_max_left (16:ℝ) C₀) K₀ m₀
  refine ⟨J₀,?_⟩
  intro l M t o h ht ht' hcut hl hM hj hg ha
  let K := order (logGap l M)
  let D := 2^K
  obtain ⟨hk,hk',hlog,hr,hs,hp,hd⟩ := hJ hl hM hj hg
  obtain ⟨hcomp,h₁,h₂⟩ := hK _ hk
  have hγ : betaC-t ∈ Set.Icc 0 betaC := ⟨by linarith,sub_le_self _ ht.le⟩
  have hG := summable_of_lt_betaC hγ.1 (sub_lt_self _ ht)
  have hL := (le_max_right _ C₀).trans hlog
  have hL' : 1 ≤ log (2+(M:ℝ)) := by linarith only [(le_max_left _ _).trans hlog]
  have hp' := (rpow_le_rpow_of_exponent_le hL' (le_max_right _ C₀)).trans hp
  have hD : 2 ≤ D := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ K)
  have hR : D^2 * level D (level D (max l m₀) (K^3)) (K^3) ≤ M := by
    rw [room_eq]
    exact hr
  have hu := ha.uniform hγ hG hc hC (by omega) hD hR hL hp' h₁ h₂
  have hχ := zero_lt_one.trans_le (chi_ge_one hγ.1 hG)
  have hH : (chi (betaC-t))⁻¹ ≤ exp C₀ / chi (betaC-t) := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right (one_le_exp_iff.mpr hC) hχ.le
  have hP : exp C₀ / chi (betaC-t) * (M:ℝ)^2 ≤ exp C₀ := by
    rw [div_eq_mul_inv,mul_assoc]
    exact mul_le_of_le_one_right (exp_pos _).le (hcut.near ht ht')
  have he := hcomp ht ht' hcut (le_max_right l m₀) hr hs hH hP hu
  exact he.restrict (le_max_left _ _) ((le_max_left _ _).trans
    (level_lower hs.positive _ _)) le_rfl hd

end
end IsingLattice.Grid
