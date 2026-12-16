import Ising4D.formal.PinDebit

/-!
# A uniform upper price for all retained four-pin terms

The label cutoffs are fixed at the temperature under consideration.
Every admissible first cluster is tested against the cost of the
earlier sites. The dependence on the full first cluster above the
observation radius is handled by the two detour bounds.
-/

namespace IsingLattice.Charges
noncomputable section

open IsingCurrent Price ConnectedHit Detector Ordered Finset Filter
open scoped Classical FreeEndpoint

variable {S : Finset Site} {β β₀ γ ε ξ I K B τ : ℝ} {R N r d m M : ℕ} {z c b x y : S}

theorem first_pins (hβ : 0 < β) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (he : 0 ≤ ε) (hξ : 0 < ξ) (hh : PathScales γ B I K r m)
    (hbg : β ≤ γ) (hrm : r ≤ m) (hfar : 4*m ≤ R)
    (hp : PinAt S β z.val c.val m M ε) (hq : PinAt S β z.val x.val m M ε)
    (hc : eligible β ξ R N (c.val-z.val)) (hx : eligible β ξ R N (x.val-z.val)) (d : ℕ) :
    integral (pinMass β z c x) (localMark β S z d r) ≤
      markPrice β S z d r + 16*β*pinError I ξ K ε r m := by
  let f := localMark β S z d r
  have h16 : 0 < 16*β := by positivity
  have hf (P) : 0 ≤ f P / (16*β) ∧ f P / (16*β) ≤ 1 := by
    have hb := localMark_bounds hβ.le hs z d r P
    exact ⟨div_nonneg hb.1 h16.le,(div_le_one h16).mpr hb.2⟩
  have hl : ReadsNear (radiusAt S z.val) r (fun P => f P / (16*β)) :=
    fun P Q h => congrArg (· / (16*β)) (localMark_reads β z d r P Q h)
  have ha := PinRow.fixed hβ.le hs hir he hξ hfar hp hc
  have hb := PinRow.fixed hβ.le hs hir he hξ hfar hq hx
  have h := ha.transfer hb hβ.le hs he hh hbg hrm _ hf hl
  have hu (μ : Set S → ℝ) : integral μ (fun P => f P / (16*β)) = integral μ f / (16*β) := by
    simp only [integral,div_eq_mul_inv,mul_assoc,sum_mul]
  rw [hu,hu,div_le_iff₀ h16,add_mul,div_mul_cancel₀ _ h16.ne',mul_comm _ (16*β)] at h
  exact h

def pinPriceCost (β β₀ I ξ K B ε : ℝ) (d r m : ℕ) :=
  16*β*pinError I ξ K ε r m + chargePinError β β₀ B I ε d r

theorem four_pins (g : GapScale γ B I d r) (h₀ : 0 < β₀) (hb : β₀ ≤ β)
    (hbg : β ≤ γ) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (he : 0 ≤ ε) (hξ : 0 < ξ) (hh : PathScales γ B I K r m)
    (hrm : r+1 ≤ m) (hfar : 4*m ≤ R)
    (hp : PinAt S β z.val c.val m M ε) (hq : PinAt S β z.val x.val m M ε)
    (hp' : PinAt S β z.val b.val m M ε) (hq' : PinAt S β z.val y.val m M ε)
    (hc : admissible β ξ c.val b.val R N z.val)
    (hx : eligible β ξ R N (x.val-z.val)) (hy : eligible β ξ R N (y.val-z.val))
    (ht : pinPriceCost β β₀ I ξ K B ε d r m ≤ τ) :
    LabelPrice β (markPrice β S z d r + τ) S c b z x y := by
  have hβ := h₀.trans_le hb
  have hn : z ≠ b := fun h => eligible_ne hc.2 (by rw [h,sub_self])
  have hd : 0 ≤ chargePinError β β₀ B I ε d r := by
    have ht := moveError_nonneg g h₀ he
    unfold chargePinError twoMove
    positivity
  have h := integral_slack (pinMass β z c x) (pinDebit β z b y) (localMark β S z d r)
    (pinMass_nonneg hβ.le z c x) (pinMass_le hβ.le z c x) hd
    (fun P _ => pinDebit_le g h₀ hb hbg hs he hrm hp' hq' hn P)
  have hu := first_pins hβ hs hir he hξ hh hbg (by omega) hfar hp hq hc.1 hx d
  refine LabelPrice.of_pins hβ.le hs hξ hc hx hy ?_
  unfold pinPriceCost at ht
  linarith only [h,hu,ht]

theorem pins_on_box (hp : PinFamily β m M ε ξ) (hM : M ≤ R) (L N : ℕ) :
    ∀ᶠ S : Finset Site in atTop, ∀ z ∈ box L, ∀ v : Site, eligible β ξ R N (v-z) →
      PinAt S β z v m M ε := by
  have hf (z : Site) : ∀ᶠ S : Finset Site in atTop, ∀ x ∈ box N,
      eligible β ξ R N x → PinAt S β z (x+z) m M ε := by
    apply (eventually_all_finset (box N)).mpr
    intro x _
    by_cases hx : eligible β ξ R N x
    · have hR : R ≤ maxRadius x :=
        le_of_not_ge (fun h => (mem_sdiff.mp hx.1).2 (maxRadius_le.mp h))
      exact (hp z (x+z) (by rw [add_sub_cancel_right]; exact hM.trans hR)
        (by rw [add_sub_cancel_right]; exact hx.2)).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => False.elim (hx h)
  filter_upwards [(eventually_all_finset (box L)).mpr (fun z _ => hf z)]
    with S hS z hz v hv
  simpa only [sub_add_cancel] using hS z hz (v-z) (mem_sdiff.mp hv.1).1 hv

theorem uniform_labels (g : GapScale γ B I d r) (h₀ : 0 < β₀) (hb : β₀ ≤ β)
    (hbg : β ≤ γ) (hs : Summable (G β)) (hir : InfraredMajorant β I)
    (he : 0 ≤ ε) (hξ : 0 < ξ) (hh : PathScales γ B I K r m)
    (hrm : r+1 ≤ m) (hfar : 4*m ≤ R) (hM : M ≤ R)
    (hp : PinFamily β m M ε ξ) (ht : pinPriceCost β β₀ I ξ K B ε d r m ≤ τ)
    (c b : Site) (N : ℕ) :
    UniformLabels β ξ τ c b R N d r := by
  filter_upwards [pins_on_box hp hM (maxRadius c+N) N] with S hS a b' ha hb' z hz x y hx hy
  subst c b
  have h := hS z.val hz.in_box
  exact four_pins g h₀ hb hbg hs hir he hξ hh hrm hfar (h a.val hz.1)
    (h x.val hx) (h b'.val hz.2) (h y.val hy) hz hx hy ht

end
end IsingLattice.Charges
