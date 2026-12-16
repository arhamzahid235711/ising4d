import Ising4D.formal.PinHeld
import Ising4D.formal.MarkTransfer
import Ising4D.formal.Detnear

/-!
# Path budgets for moving one or both deterministic terminals

For a pin beyond R the infrared bound loses at most 4I/ξ in the
detour estimate. This loss multiplies only the power of the radius
ratio. At the mark itself the free finite row is always at most one.
-/

namespace IsingLattice.Charges
noncomputable section
open IsingCurrent Price ConnectedHit Detector Trail Ordered
open scoped Classical

variable {S : Finset Site} {β γ ε ξ I K B : ℝ} {R N r m M : ℕ} {z c : S}

def pinRowCap (I ξ : ℝ) := 1 + 4*I/ξ

theorem pin_row_bound (hβ : 0 ≤ β) (hir : InfraredMajorant β I)
    (hξ : 0 < ξ) (hfar : 4*m ≤ R) (hc : eligible β ξ R N (c.val-z.val))
    (a : S) (ha : radiusAt S z.val a ≤ 2*m) :
    terminalRow (spinGraph S) (fun _ => β) ∅ a (atPin β z c) ≤ pinRowCap I ξ := by
  have h : terminalRow (spinGraph S) (fun _ => β) ∅ a (atPin β z c) ≤
      G β (c.val-a.val) / G β (c.val-z.val) := by
    simpa only [terminalRow_eq_sum,terminalWeight,Set.mem_empty_iff_false,or_self,if_false,
      amount,Ordered.row,remaining_empty] using pin_amount_le hβ (fun _ => hβ) (fun _ => le_rfl)
        z c a _ le_rfl
  have hR : R < maxRadius (c.val-z.val) :=
    lt_of_not_ge (fun h => (Finset.mem_sdiff.mp hc.1).2 (maxRadius_le.mp h))
  have hd : (1+(maxRadius (c.val-z.val):ℝ))^2 ≤ 4 * (1+(maxRadius (c.val-a.val):ℝ))^2 := by
    have ht := maxRadius_triangle z.val a.val c.val
    change maxRadius (a.val-z.val) ≤ 2*m at ha
    have h' : (1+(maxRadius (c.val-z.val):ℝ)) ≤ 2*(1+(maxRadius (c.val-a.val):ℝ)) := by
      exact_mod_cast (show 1+maxRadius (c.val-z.val) ≤ 2*(1+maxRadius (c.val-a.val)) by omega)
    exact (pow_le_pow_left₀ (by positivity) h' 2).trans_eq (by ring)
  have hG := G_nonneg hβ (c.val-a.val)
  have hh : G β (c.val-a.val) * (1+(maxRadius (c.val-z.val):ℝ))^2 ≤ 4 * I := by
    linarith only [mul_le_mul_of_nonneg_left hd hG,hir (c.val-a.val)]
  refine h.trans (le_add_of_nonneg_of_le zero_le_one ?_)
  rw [le_div_iff₀ hξ]
  refine (mul_le_mul_of_nonneg_left hc.2 (div_nonneg hG (G_nonneg hβ _))).trans ?_
  have hx : G β (c.val-z.val) ≠ 0 := by
    intro hzero
    have hpos := hξ.trans_le hc.2
    rw [hzero,zero_mul] at hpos
    exact (lt_irrefl _) hpos
  rw [← mul_assoc,div_mul_cancel₀ _ hx]
  exact hh

structure PinRow (β I ξ ε : ℝ) (z : S) (m : ℕ) (h : S → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ h x
  mass : amount (spinGraph S) (fun _ => β) h z ∅ ≤ 1
  cap : ∀ a, radiusAt S z.val a ≤ 2*m →
    terminalRow (spinGraph S) (fun _ => β) ∅ a h ≤ pinRowCap I ξ
  move : Held (spinGraph S) (fun _ => β) (fun _ => β) z h
    (palmWeight S β) (insideCut S z.val m) ε

theorem PinRow.fixed (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (he : 0 ≤ ε) (hξ : 0 < ξ) (hfar : 4*m ≤ R)
    (hp : PinAt S β z.val c.val m M ε) (hc : eligible β ξ R N (c.val-z.val)) :
    PinRow β I ξ ε z m (atPin β z c) :=
  ⟨atPin_nonneg hβ z c,pin_amount_one hβ (fun _ => hβ) (fun _ => le_rfl) z c _ le_rfl,
    pin_row_bound hβ hir hξ hfar hc,pin_held_full hβ hs he hp⟩

theorem PinRow.star (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (he : 0 ≤ ε) (hξ : 0 < ξ) (z : S) (m : ℕ) :
    PinRow β I ξ ε z m (palmWeight S β) := by
  have hI := zero_le_one.trans (hir.one_le hβ)
  refine ⟨weight_nonneg_palm hβ hs,palm_row_le S hβ hs z,fun a _ => ?_,?_⟩
  · exact (terminal_cap_palm hβ hs _ (fun _ => hβ) (fun _ => le_rfl) a _ le_rfl).trans
      (le_add_of_nonneg_right (by positivity))
  intro t ht F _ _
  exact le_add_of_nonneg_right (mul_nonneg ht he)

def pinError (I ξ K ε : ℝ) (r m : ℕ) :=
  (ε+ε) + pinRowCap I ξ * pinRowCap I ξ * (K * pathProfile r m) +
    1*1*(K * pathProfile r m)

theorem PinRow.transfer {h k : S → ℝ} (ha : PinRow β I ξ ε z m h) (hb : PinRow β I ξ ε z m k)
    (hβ : 0 ≤ β) (hs : Summable (G β)) (he : 0 ≤ ε)
    (hh : PathScales γ B I K r m) (hbg : β ≤ γ) (hrm : r ≤ m)
    (f : Set S → ℝ) (hf : ∀ P, 0 ≤ f P ∧ f P ≤ 1) (hl : ReadsNear (radiusAt S z.val) r f) :
    integral (Price.remote (spinGraph S) (fun _ => β) z h k (fun _ => False)) f ≤
      integral (markedVolume S β z) f + pinError I ξ K ε r m := by
  have hz : radiusAt S z.val z ≤ r := by simp [radiusAt]
  have hu := hh.two hrm S z.val (fun _ => β) (fun _ => hβ) (fun _ => hbg) z hz ∅ ∅ h k
    ha.nonneg hb.nonneg ha.cap hb.cap
  have ht (a : S) (_ : radiusAt S z.val a ≤ 2*m) :=
    terminal_cap_palm hβ hs (fun _ => β) (fun _ => hβ) (fun _ => le_rfl) a _ le_rfl
  have hp := weight_nonneg_palm (S := S) hβ hs
  have hv := hh.two hrm S z.val (fun _ => β) (fun _ => hβ) (fun _ => hbg) z hz ∅ ∅ _ _ hp hp ht ht
  rw [markedVolume,← remote_whole]
  exact (Held.cluster_whole ha.move hb.move (fun _ => hβ) ha.nonneg hb.nonneg hp hb.mass
    (palm_row_le S hβ hs z) he (radiusAt S z.val) r m
    (fun _ h => not_lt.mp fun h' => h (Or.inl h')) f hf hl).trans
    (add_le_add le_rfl (add_le_add (add_le_add le_rfl hu) hv))

theorem pin_complement {V : Type*} [Fintype V] (μ f : Set V → ℝ) :
    integral μ (fun P => 1-f P) = (∑ P, μ P) - integral μ f := by
  simp only [integral,mul_sub,mul_one,Finset.sum_sub_distrib]

/-- A lower bound also follows for a single pin. Keep the missing
finite-volume pin mass. It need not be controlled by the detour rate. -/
theorem transfer_one_pin (hβ : 0 ≤ β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (hε : 0 ≤ ε) (hξ : 0 < ξ) (hh : PathScales γ B I K r m)
    (hbg : β ≤ γ) (hrm : r ≤ m) (hfar : 4*m ≤ R)
    (hp : PinAt S β z.val c.val m M ε) (hc : eligible β ξ R N (c.val-z.val))
    (f : Set S → ℝ) (hf : ∀ P, 0 ≤ f P ∧ f P ≤ 1) (hl : ReadsNear (radiusAt S z.val) r f) :
    integral (markedVolume S β z) f ≤
      integral (Price.remote (spinGraph S) (fun _ => β) z (atPin β z c)
        (palmWeight S β) (fun _ => False)) f +
      (pinError I ξ K ε r m + (1 - amount (spinGraph S) (fun _ => β) (atPin β z c) z ∅)) := by
  have hu := PinRow.fixed hβ hs hir hε hξ hfar hp hc
  have hv := PinRow.star hβ hs hir hε hξ z m
  have hb := hu.transfer hv hβ hs hε hh hbg hrm (fun P => 1-f P)
    (fun P => ⟨sub_nonneg.mpr (hf P).2,sub_le_self _ (hf P).1⟩)
    (fun P Q h => congrArg (fun x => 1-x) (hl P Q h))
  rw [pin_complement,pin_complement,markedVolume,← remote_whole,remote_mass,remote_mass] at hb
  rw [markedVolume,← remote_whole]
  have hv0 := Simultaneous.amount_nonneg (spinGraph S) (fun _ => β) _ z ∅
    (fun _ => hβ) hv.nonneg
  have hm := mul_le_mul_of_nonneg_right hv.mass hv0
  linarith only [hb,hm,mul_le_of_le_one_right (sub_nonneg.mpr hu.mass) hv.mass]

end
end IsingLattice.Charges
