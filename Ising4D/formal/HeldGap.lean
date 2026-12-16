import Ising4D.formal.Held
import Ising4D.formal.PriceRestore
import Ising4D.formal.PriceProduct

/-!
# Exterior restoration followed by a normalized endpoint comparison

The exterior partition error multiplies the mass on the original graph.
The endpoint error is already in the units of the prescribed terminal.
A deleted terminal may have zero mass.
-/

namespace IsingCurrent.Price
noncomputable section

open ConnectedHit

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
  {G : Bonds E V} {J K L B : E → ℝ} {a b : V} {h h' h₀ k : V → ℝ}
  {I I' O : E → Prop} {κ ε p : ℝ}

theorem Held.restore (r : Restore G K J I κ) (hh : ∀ x, 0 ≤ h x)
    (hle : h ≤ h') (hp : amount G J h a ∅ ≤ p) :
    Held G J K a h h' I (κ * p) := by
  intro t ht F ho hf
  rw [mul_comm t]
  exact r.test_le a h h' hh hle hp ht F ho hf

theorem Held.product (g : ProductGap G J K L a b h h₀ k I O ε)
    (hK : ∀ e, 0 ≤ K e) (hh₀ : ∀ x, 0 ≤ h₀ x)
    (hm : amount G L k b ∅ ≤ 1) : Held G J K a h h₀ I ε :=
  fun ht F ho hf => g.inner hK hh₀ hm ht F ho hf

theorem Held.restore_product (r : Restore G K J I κ) (hh : ∀ x, 0 ≤ h x)
    (hle : h ≤ h') (hp : amount G J h a ∅ ≤ p)
    (g : ProductGap G K B L a b h' h₀ k I' O ε) (hB : ∀ e, 0 ≤ B e)
    (hh₀ : ∀ x, 0 ≤ h₀ x) (hm : amount G L k b ∅ ≤ 1) {D : E → Prop}
    (hd : ∀ e, D e → I e) (hd' : ∀ e, D e → I' e) :
    Held G J B a h h₀ D (κ*p + ε) :=
  Held.trans (Held.restrict (Held.restore r hh hle hp) hd)
    (Held.restrict (Held.product g hB hh₀ hm) hd')

theorem Held.zero (hK : ∀ e, 0 ≤ K e) (hh₀ : ∀ x, 0 ≤ h₀ x) (hε : 0 ≤ ε) :
    Held G J K a 0 h₀ I ε := by
  intro t ht F ho hf
  have h := test_nonneg G K a h₀ hK hh₀ (fun n => (hf n).1)
  simpa only [test,Pi.zero_apply,zero_mul,Finset.sum_const_zero] using
    add_nonneg h (mul_nonneg ht hε)

end
end IsingCurrent.Price
