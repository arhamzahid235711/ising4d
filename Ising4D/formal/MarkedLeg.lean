import Ising4D.formal.PriceFamily
import Ising4D.formal.ChargeGrid

/-!
# A remote deterministic terminal in the retained-mark comparison

At contact centre zero the terminal x has denominator G(x).
At a later mark v, a comparison normalized there has denominator
G(v-x). The conversion factor can be arbitrarily large. The original
and shifted rows will both be summed in lattice units.
-/

namespace IsingLattice.Charges
noncomputable section

open Finset IsingCurrent CurrentSwitch Price ConnectedHit
open scoped Classical

variable {S : Finset Site} {γ ε t H η : ℝ} {M m L : ℕ}
  {x v : S} {h : S → ℝ} {j : bonds S → ℝ}

/-- A bound on the continuation and a separate bound on the rows
in the box used to test a return crossing. -/
structure MarkedLeg (S : Finset Site) (γ : ℝ) (v : S) (h : S → ℝ) (M m : ℕ) (t ε : ℝ) :
    Prop where
  out : Outgoing (spinGraph S) (fun _ => γ) v h (palmWeight S γ) (markWindow S v m) t ε
  rows : ∀ j : bonds S → ℝ, (∀ e, 0 ≤ j e) → (∀ e, j e ≤ γ) →
    ∀ z : S, spinRadius S z ≤ 2*M → terminalRow (spinGraph S) j ∅ z h ≤ t

theorem MarkedLeg.star (hγ : 0 ≤ γ) (hs : Summable (G γ)) (v : S) (hh : PalmRule S γ h)
    (M m : ℕ) (ε : ℝ) : MarkedLeg S γ v h M m 1 ε :=
  ⟨weighted_outgoing hγ hs v h hh.nonneg hh.le _ _,
    fun j hj hub z _ => terminal_cap_palm hγ hs j hj hub z h hh.le⟩

def ratioCost (γ : ℝ) (x v : Site) : ℝ := 2 + G γ (v-x) / G γ x

theorem ratioCost_ge (hγ : 0 ≤ γ) (x v : Site) : 2 ≤ ratioCost γ x v :=
  le_add_of_nonneg_right (div_nonneg (G_nonneg hγ _) (G_nonneg hγ _))

theorem ratioCost_cancel (hγ : 0 ≤ γ) (x v : Site) :
    G γ x * ratioCost γ x v ≤ 2*G γ x + G γ (v-x) := by
  by_cases hx : G γ x = 0
  · simpa [hx] using G_nonneg hγ (v-x)
  rw [ratioCost,mul_add,mul_div_cancel₀ _ hx,mul_comm]

theorem pin_dominated (hp : 0 < G γ (v.val-x.val))
    (hh : h ≤ pin x (G γ x.val)) :
    h ≤ fun y => ratioCost γ x.val v.val * pin x (G γ (v.val-x.val)) y := by
  intro y
  refine (hh y).trans ?_
  by_cases he : y = x
  · subst y
    simp only [pin,if_true]
    rw [← div_eq_mul_inv,le_div_iff₀ hp,mul_comm,← div_eq_mul_inv]
    exact le_add_of_nonneg_left (by norm_num)
  · simp [pin,he]

theorem pin_row (hγ : 0 ≤ γ) (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ γ)
    (hh : h ≤ pin x (G γ x.val))
    (hu : UniformTerminal γ 0 L (fixedWeight γ 0 x.val) H η)
    (z : S) (hz : spinRadius S z ≤ L) :
    terminalRow (spinGraph S) j ∅ z h ≤ 1+η := by
  obtain ⟨f,t,_⟩ := hu
  have hr : radiusAt S 0 z ≤ L := by simpa [radiusAt,spinRadius] using hz
  refine le_trans ?_ (t.finite_le hγ S j hj hub ∅ z hr)
  simp only [terminalRow_eq_sum,terminalWeight,Set.mem_empty_iff_false,or_self,if_false]
  refine sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_right ((hh y).trans_eq ?_) (correlation_nonneg _ _ _ hj)
  by_cases hy : y = x
  · subst y
    simp [pin,fixedWeight]
  have hh' : y.val ≠ x.val := fun e => hy (Subtype.ext e)
  simp [pin,fixedWeight,hy,hh']

theorem MarkedLeg.pin (hγ : 0 ≤ γ) (h0 : ∀ y, 0 ≤ h y)
    (hh : h ≤ Price.pin x (G γ x.val))
    (hu : UniformTerminal γ 0 L (fixedWeight γ 0 x.val) H η)
    (hL : 2*M ≤ L) (hη : η ≤ 1) (g : ReverseAt S γ x v m ε) :
    MarkedLeg S γ v h M m (ratioCost γ x.val v.val) ε := by
  refine ⟨⟨le_trans (by norm_num) (ratioCost_ge hγ _ _),h0,Price.pin x (G γ (v.val-x.val)),
    ?_,pin_dominated g.positive hh,g.pin_mass,Or.inr g.compare⟩,?_⟩
  · intro y
    unfold Price.pin
    split
    · exact inv_nonneg.mpr g.positive.le
    · exact le_rfl
  · intro k hk hub z hz
    exact (pin_row hγ hk hub hh hu z (hz.trans hL)).trans
      (le_trans (by linarith only [hη]) (ratioCost_ge hγ _ _))

end
end IsingLattice.Charges
