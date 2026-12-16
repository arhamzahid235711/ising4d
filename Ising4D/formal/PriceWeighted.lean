import Ising4D.formal.PriceGap
import Ising4D.formal.PriceLocal
import Ising4D.formal.PriceRemote
import Ising4D.formal.PalmLattice

/-!
# Uniform inputs for a retained weighted mark

We permit arbitrary initial holes and bond reductions and require
agreement only in the stated neighbourhoods. Strengths γ on the full
graph control the terminal rows. A possibly larger β supplies the
uniform crossing and hit estimates.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent CurrentSwitch Finset Price Detector ConnectedHit
open scoped Classical

variable {S : Finset Site} {β γ B C : ℝ} {s M m N R : ℕ}

theorem weight_nonneg_palm (hγ : 0 ≤ γ) (hs : Summable (G γ)) (x : S) :
    0 ≤ palmWeight S γ x := by
  exact div_nonneg zero_le_one (zero_lt_one.trans_le (chi_ge_one hγ hs)).le

theorem weight_cap_palm (hγ : 0 ≤ γ) (hs : Summable (G γ)) (j : bonds S → ℝ)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ γ)
    (a : S) (h : S → ℝ) (hle : h ≤ palmWeight S γ) :
    amount (spinGraph S) j h a ∅ ≤ 1 := by
  apply le_trans _ (palm_row_le S hγ hs a)
  simp only [amount,Ordered.row,remaining_empty]
  exact sum_le_sum fun x _ => mul_le_mul (hle x)
    (correlation_mono_strengths _ _ _ _ hj hub) (correlation_nonneg _ _ _ hj)
    (weight_nonneg_palm hγ hs x)

theorem terminal_cap_palm (hγ : 0 ≤ γ) (hs : Summable (G γ)) (j : bonds S → ℝ)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ γ)
    (a : S) (h : S → ℝ) (hle : h ≤ palmWeight S γ) :
    terminalRow (spinGraph S) j ∅ a h ≤ 1 := by
  simpa only [terminalRow_eq_sum,terminalWeight,Set.mem_empty_iff_false,or_self,if_false,
    amount,Ordered.row,remaining_empty] using weight_cap_palm hγ hs j hj hub a h hle

theorem weighted_outgoing (hγ : 0 ≤ γ) (hs : Summable (G γ))
    (v : S) (h : S → ℝ) (hh : ∀ x, 0 ≤ h x) (hle : h ≤ palmWeight S γ)
    (O : bonds S → Prop) (ε : ℝ) :
    Outgoing (spinGraph S) (fun _ => γ) v h (palmWeight S γ) O 1 ε :=
  ⟨zero_le_one,hh,palmWeight S γ,weight_nonneg_palm hγ hs,
    by simpa only [one_mul] using hle,palm_row_le S hγ hs v,Or.inl rfl⟩

/-- Reversal needs only a full-graph comparison at v, in ambient units. -/
theorem weighted_reverse (hγ : 0 ≤ γ) (hs : Summable (G γ))
    (a v : S) (O : bonds S → Prop) (ε : ℝ)
    (hp : 0 < G γ (v.val - a.val))
    (hc : ∃ Y, ProductGap (spinGraph S) (fun _ => γ) (fun _ => γ) (fun _ => γ) v v
      (pin a (G γ (v.val - a.val))) (palmWeight S γ) (pin a (G γ (v.val - a.val)))
      (fun e => ¬ O e) Y ε) :
    Reversed (spinGraph S) (fun _ => γ) a v (palmWeight S γ) O (G γ (v.val-a.val)) ε :=
  ⟨hp,fun _ => hγ,weight_nonneg_palm hγ hs,palm_row_le S hγ hs v,
    spin_corr_le S _ γ (fun _ => hγ) hγ (fun _ => le_rfl) a v,hc⟩

structure MarkScale (β γ B C : ℝ) (s M m N R : ℕ) : Prop where
  origin : GapScale β B C s M
  displaced : GapScale β B C m N
  lower : 0 ≤ γ
  upper : γ ≤ β
  distant : 4*M ≤ R
  width : m ≤ M

def markWindow (S : Finset Site) (v : S) (m : ℕ) : bonds S → Prop :=
  above (spinGraph S) (radiusAt S v.val) m

def exchangeBound (B C : ℝ) (s M R : ℕ) : ℝ :=
  gapError B C s M + windowFactor B * (144*C*1) * ((M:ℝ)^2 * crossingLog M) / (1+(R:ℝ))^2

theorem MarkScale.exchange_nonneg (g : MarkScale β γ B C s M m N R) :
    0 ≤ exchangeBound B C s M R := by
  have hc := g.origin.ir_nonneg
  have hw := windowFactor_nonneg g.origin.tail_nonneg
  have hl := g.origin.large.log_one
  apply add_nonneg g.origin.error_nonneg
  positivity

theorem MarkScale.exchange (g : MarkScale β γ B C s M m N R)
    (hs : Summable (G γ)) (j k : bonds S → ℝ) (hj : ∀ e, 0 ≤ j e)
    (hjk : j ≤ k) (hub : ∀ e, k e ≤ γ)
    (hag : ∀ e, spinRadius S ((spinGraph S).left e) ≤ M → j e = k e)
    (v : S) (hv : R ≤ spinRadius S v)
    (h : S → ℝ) (hh : ∀ x, 0 ≤ h x) (hle : h ≤ palmWeight S γ) :
    remotePrice (spinGraph S) j k v h
      (fun z => spinRadius S z ≤ s) (fun z => M ≤ spinRadius S z) ≤ exchangeBound B C s M R := by
  have hjb (e) := (hjk e).trans (hub e)
  have hw := g.origin.source_weighted S j k hj (fun e => (hjb e).trans g.upper)
    (fun e => (hj e).trans (hjk e)) (fun e => (hub e).trans g.upper)
    (fun e he => hag e (by unfold belt above at he; omega))
    v (g.distant.trans hv) h hh zero_le_one
    (fun z _ => terminal_cap_palm g.lower hs j hj hjb z h hle)
  apply hw.trans
  refine add_le_add (mul_le_of_le_one_left g.origin.error_nonneg
    (weight_cap_palm g.lower hs j hj hjb v h hle)) ?_
  have hc := g.origin.ir_nonneg
  have hw' := windowFactor_nonneg g.origin.tail_nonneg
  have hl := g.origin.large.log_one
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (Nat.cast_le.mpr hv)) 2)

/-- The required two supports and their separation from the exterior. -/
theorem MarkScale.visible (g : MarkScale β γ B C s M m N R)
    (v : S) (hv : R ≤ spinRadius S v) (e : bonds S) (he : ¬markWindow S v m e) :
    M ≤ spinRadius S ((spinGraph S).left e) := by
  have h := maxRadius_triangle (0 : Site) ((spinGraph S).left e).val v.val
  rw [sub_zero,sub_zero,maxRadius_symm v.val ((spinGraph S).left e).val] at h
  change R ≤ maxRadius v.val at hv
  have hw := g.width
  have hd := g.distant
  unfold markWindow above radiusAt at he
  unfold spinRadius
  omega

end
end IsingLattice
