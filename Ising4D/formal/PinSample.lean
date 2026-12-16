import Ising4D.formal.PinFrame
import Ising4D.formal.PinWindowFamily
import Ising4D.formal.ShiftedPole

/-!
# Simultaneous signed legs at all retained marks

The admissibility cutoff bounds the displaced mark even when the
remote terminal is arbitrary in a prescribed finite set. The same
volume threshold handles all roots, all retained marks and every
subsequent choice of the near masks.
-/

namespace IsingLattice.Thermal.Physical
noncomputable section
open Filter Finset Real Charges Grid Narrow PalmEstimate IsingCurrent Price
open scoped Classical Topology

variable {γ ξ ε : ℝ} {r P m p A : ℕ}

theorem pin_legs (g : PinFamily γ r P ε ξ)
    (hγ : 0 ≤ γ) (hs : Summable (G γ)) (hx : 0 < ξ)
    (hm : m ≤ r) (hp : P+m ≤ p) (V F : Finset Site) (A : ℕ) :
    ∀ᶠ S : Finset Site in atTop, ∀ a v : S, a.val ∈ V → v.val ∈ F →
      eligible γ ξ p A (v.val-a.val) → LegAt S γ a v r P m ε := by
  have ht : ∀ᶠ S : Finset Site in atTop, ∀ x ∈ V, ∀ y ∈ F, eligible γ ξ p A (y-x) →
      ∀ a v : S, a.val = x → v.val = y → LegAt S γ a v r P m ε := by
    refine (eventually_all_finset V).mpr fun x _ => (eventually_all_finset F).mpr fun y _ => ?_
    by_cases h : eligible γ ξ p A (y-x)
    · exact (g.leg hγ hs hx hm hp x y h).mono fun _ hh _ => hh
    · exact Eventually.of_forall fun _ hh => (h hh).elim
  exact ht.mono fun S h a v ha hv he => h a.val ha v.val hv he a v rfl rfl

theorem pin_sample_box {a v : Site} (ha : l1 a ≤ 1) (h : eligible γ ξ p A (v-a)) :
    v ∈ box (A+1) := by
  have hu : maxRadius (v-a) ≤ A := maxRadius_le.mpr (mem_sdiff.mp h.1).1
  have hv := maxRadius_add_le (v-a) a
  rw [sub_add_cancel] at hv
  exact maxRadius_le.mp (hv.trans (Nat.add_le_add hu ((maxRadius_le_l1 a).trans ha)))

theorem pin_samples :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s →
      ∀ V : Finset Site, ∀ᶠ S : Finset Site in atTop, ∀ a b x : S,
      l1 a.val ≤ 1 → l1 b.val ≤ 1 → x.val ∈ V → ∀ y : Site,
      pinSample (betaC-s) (pinGap t) (U/B t) S a b x
        (radius 420 t) (radius 410 t) (shortRadius 20 t)
        (shiftedGood (betaC-s) (1/T t^80) x.val y a.val b.val (radius 405 t) (farRadius s^2)) := by
  obtain ⟨U,hU,h⟩ := pin_inverse
  refine ⟨U,hU,?_⟩
  filter_upwards [h,price_region,CutoffRange.eventually,
    pin_window 410 420 (by norm_num) (by norm_num),
    short_order_radius (by norm_num : (5:ℝ)≤20) (by norm_num : (0:ℝ)<420) 1,
    radius_order (by norm_num : (0:ℝ)<410) (by norm_num : (410:ℝ)<420) 1,
    radius_order (by norm_num : (0:ℝ)<405) (by norm_num : (405:ℝ)<410) 2]
    with t hi hr ht hp hl hm hn s hs V
  let A := farRadius s^2
  let F := box (A+1)
  obtain ⟨hγ,_,hG⟩ := (hr s hs).cut.subcritical
  have hT := ht.pos
  have hx : 0 < 1/T t^80 := by positivity
  have hu := pin_legs (hp s hs) hγ hG hx (m := shortRadius 20 t) (p := radius 405 t)
    (by omega) (by omega) (box 1 ∪ V) F A
  filter_upwards [hi s hs F,hu] with S hI hL a b x ha hb hx y v hv
  have ha' := maxRadius_le.mp ((maxRadius_le_l1 _).trans ha)
  have hb' := maxRadius_le.mp ((maxRadius_le_l1 _).trans hb)
  have hv' := pin_sample_box ha hv.1
  exact ⟨hL a v (mem_union_left _ ha') hv' hv.1,hL b v (mem_union_left _ hb') hv' hv.2.1,
    (hL x v (mem_union.mpr (Or.inr hx)) hv' hv.2.2.1).reverse,hI v hv'⟩

end
end IsingLattice.Thermal.Physical
