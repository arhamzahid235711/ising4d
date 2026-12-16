import Ising4D.formal.WindowClose
import Ising4D.formal.WindowMatching

/-!
# From the physical price estimates to both response inequalities

The three remaining inputs refer to the full lattice at the specified
temperatures. The signed deficit is needed at opposite roots for the
endpoint comparison, then at three translated pairs for the flow.
-/

namespace IsingLattice.Thermal.Physical
noncomputable section
open Real Filter Narrow PalmEstimate Charges
open scoped Classical Topology

/-- One ordinary price at the warmer parameter. -/
def WarmPrice : Prop :=
  ∃ W, 0 ≤ W ∧ ∀ᶠ t in 𝓝[>] 0,
    windowPrice t t ≤ W/B t ∧
    |windowPrice t t - g (betaC-t)| ≤ W*relative t/B t

/-- One signed deficit, with cutoffs kept at the warmer parameter. -/
def SignedPrice : Prop :=
  ∃ K, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
    ∀ c y : Site, radius 350 t ≤ maxRadius (c-y) → WindowRemainder K t s c y

/-- The integrated price of the exterior event before moving to the free limit. -/
def OuterPrice : Prop :=
  ∃ K, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s → QuarticExterior K t s

variable {K L t s : ℝ} {x y : Site}

theorem WindowRemainder.mono (h : WindowRemainder K t s x y)
    (hs : 0 ≤ betaC-s) (hkl : K ≤ L) : WindowRemainder L t s x y := by
  intro u hu
  filter_upwards [h u hu] with S hS a b ha hb z hz
  exact (hS a b ha hb z hz).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hkl (sq_nonneg _)) (lossWeight_nonneg hs _ _ _ _)))

theorem WarmPrice.transmit (h : WarmPrice) :
    ∃ W, 0 < W ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      windowPrice t s ≤ W/B t ∧
      |windowPrice t s - g (betaC-t)| ≤ W*relative t/B t := by
  obtain ⟨W,hW,hw⟩ := h
  exact window_w_both 385 395 (by norm_num) (by norm_num) hW hw

theorem SignedPrice.cuts (hd : SignedPrice) (hp : WarmPrice) {i j : Fin 4}
    (hij : i ≠ j) : ∃ K, FreeEndpoint.RatioCuts i K := by
  obtain ⟨W,hW,hw⟩ := hp
  obtain ⟨D,hD,hd⟩ := hd
  apply pin_ratios hij hW hD (hw.mono fun _ h => h.1)
  filter_upwards [hd,CutoffRange.eventually] with t h ht
  exact h t ⟨ht.1,le_rfl,by linarith only [ht.pos]⟩ _ _ (poleRoot_gap j t)

theorem comparisons_of_prices (hp : WarmPrice) (hd : SignedPrice) (ho : OuterPrice) :
    Comparisons := by
  obtain ⟨W,hW,hw⟩ := hp.transmit
  obtain ⟨D,hD,hdef⟩ := hd
  obtain ⟨F,hF,houter⟩ := ho
  obtain ⟨C,hC,hresp⟩ := price_response (add_nonneg hW.le hD)
  obtain ⟨L,hL,hq⟩ := q_free
  obtain ⟨M,hM,hg⟩ := g_free_of_exterior hF hW.le
  refine ⟨matchCost C L M,matchCost_nonneg hC hL.le hM.le,?_⟩
  filter_upwards [hw,hdef,houter,hresp,hq,hg,valid_spin,price_region,price_time,
    window_total,relative_sqrt W] with t hm hr ho hc h₁ h₂ hu he ht hb hx s hs
  let a := poleRoot 0 t
  have ha : maxRadius a ≤ radius 350 t := poleRoot_size _ _
  have hy : maxRadius (-a) ≤ radius 350 t := (maxRadius_neg _).le.trans ha
  have hh : radius 350 t ≤ maxRadius (a - -a) := poleRoot_gap _ _
  have hz : Separated t a (-a) := poleRoot_separated _ _
  obtain ⟨hp',hm'⟩ := hm s hs
  have hf := h₂ s hs (ho s hs) hp' a (-a) ha hy hh
  have hd' := h₁ s hs a (-a) ha hy hh
  have hw' : windowPrice t s ≤ (W+D)/B t :=
    hp'.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hD) hu.1.le)
  have hg' := he s hs
  have hresp := hc s hs a (-a) hz hw' (fun z h =>
    (hr s hs z 0 (by rw [sub_zero]; exact (hz z h).1)).mono hg'.cut.subcritical.1
      (le_add_of_nonneg_left hW.le))
  exact hresp.step hC hL.le hM.le hg' (ht s hs) (hb s hs)
    ⟨hu.2.2.1,hu.2.2.2.1⟩ hx hm' hd' hf

end
end IsingLattice.Thermal.Physical
