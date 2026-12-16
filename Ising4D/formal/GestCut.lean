import Ising4D.formal.PriceRestoreEvent
import Ising4D.formal.PriceTail
import Ising4D.formal.CutRates

/-!
# Lattice cut costs with dense holes in the removed annulus

The graphs may have arbitrary coupling reductions, and the terminal
rows may mask absent labels. Both price terms use the retained graph.
-/

namespace IsingLattice.Gest
noncomputable section
open IsingCurrent.ConnectedHit IsingCurrent.Simultaneous IsingCurrent.Ordered
open scoped Classical

open IsingCurrent Price Detector FreeEndpoint
variable {S : Finset Site} {θ γ B I K : ℝ} {C : Cut} {l D d L r R : ℕ}
variable {j : bonds S → ℝ} {a b : S} {h k : S → ℝ}

structure Scales (θ B I K : ℝ) (C : Cut) (l D d L r R : ℕ) : Prop where
  detector : Ready θ B C
  inner : GapScale θ B I d r
  outer : GapScale θ B I (R+1) C.m
  route₁ : PathScales θ B I K l D
  route₂ : PathScales θ B I K D d
  returnPath : PathScales θ B I K C.M C.R
  order : l ≤ D ∧ D ≤ d ∧ d ≤ C.m ∧ C.R ≤ L

def upperError (B I : ℝ) (C : Cut) (d r R : ℕ) : ℝ :=
  2*crossRate B I C.m C.l +
    2*(gapError B I d r + gapError B I (R+1) C.m)

def lowerError (B I K : ℝ) (C : Cut) (l D d : ℕ) : ℝ :=
  routeError K l D d + crossRate B I C.l C.M + 2*(K*pathProfile C.M C.R)

theorem spin_radius (S : Finset Site) : radiusAt S 0 = spinRadius S := by
  funext z
  simp [radiusAt,spinRadius]

theorem erase_le (hj : ∀ e, 0 ≤ j e) (U : Set S) :
    eraseSites (spinGraph S) U j ≤ j := by
  intro e
  unfold eraseSites eraseBonds replaceOn
  split
  · exact hj _
  · exact le_rfl

theorem Scales.restore (g : Scales θ B I K C l D d L r R)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ θ)
    (U : Set S) (hu : ∀ z ∈ U, r < spinRadius S z ∧ spinRadius S z ≤ R) :
    Restore (spinGraph S) j (eraseSites (spinGraph S) U j)
      (fun e => inside (spinGraph S) (spinRadius S) d e ∨
        outside (spinGraph S) (spinRadius S) (C.m-1) e)
      (gapError B I d r + gapError B I (R+1) C.m) := by
  have hδ (e) (he : incident (spinGraph S) U e) :
      r ≤ spinRadius S ((spinGraph S).left e) ∧ spinRadius S ((spinGraph S).left e) ≤ R+1 := by
    have h := spinRadius_height S e
    rcases he with he|he <;> have := hu _ he <;> omega
  apply g.inner.restore_union g.outer S 0 0 _ _ _ _ (incident (spinGraph S) U)
    (eraseSites_nonneg _ _ _ hj) (erase_le hj U) hub
  · intro e he
    simp [eraseSites,eraseBonds,replaceOn,he]
  · rw [spin_radius]
    exact Or.inl ⟨fun _ he => not_lt.mp (fun ht => he (Or.inl ht)),
      fun e he => (hδ e he).1⟩
  · rw [spin_radius]
    refine Or.inr ⟨?_,fun e he => (hδ e he).2⟩
    intro e he
    have h : ¬spinRadius S ((spinGraph S).left e) < C.m-1+1 := fun ht => he (Or.inl ht)
    omega

theorem off_rate (g : Scales θ B I K C l D d L r R) (hj : ∀ e, 0 ≤ j e)
    (hub : ∀ e, j e ≤ θ) (a : S) (T : Set S) :
    offCost (spinGraph S) (eraseSites (spinGraph S) T j) (spinRadius S) C a ≤
      crossRate B I C.m C.l := by
  let j' := eraseSites (spinGraph S) T j
  have hn := eraseSites_nonneg (spinGraph S) T j hj
  have hu (e) := (erase_le hj T e).trans (hub e)
  have h := neutral_rate g.inner.top_nonneg g.inner.tail_nonneg g.inner.ir_nonneg
    g.inner.infrared C.m C.l g.detector.inner g.detector.middle g.detector.firstGap S
    j' j' hn hu hn hu (fun _ _ => rfl) a a a a
  rw [pair_self,correlation_zero _ _ hn,one_mul,one_mul] at h
  exact h

theorem middle_rate (g : Scales θ B I K C l D d L r R) (hj : ∀ e, 0 ≤ j e)
    (hub : ∀ e, j e ≤ θ) (a b x y : S) :
    middleCost (spinGraph S) (spinRadius S) j C a x b y ≤
      correlation (spinGraph S) j (pair a x) * correlation (spinGraph S) j (pair b y) *
        crossRate B I C.l C.M := by
  rw [middleCost,g.detector.firstSection,g.detector.lastSection]
  exact neutral_rate g.inner.top_nonneg g.inner.tail_nonneg g.inner.ir_nonneg
    g.inner.infrared C.l C.M g.detector.middle g.detector.outer g.detector.nextGap S
    j j hj hub hj hub (fun _ _ => rfl) a x b y

theorem two_cap (hγ : 0 ≤ γ) (hs : Summable (G γ))
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ γ)
    (hh : PalmRule S γ h) (hk : PalmRule S γ k) (a b : S) :
    amount (spinGraph S) j h a ∅ * amount (spinGraph S) j k b ∅ ≤ 1 :=
  mul_le_one₀ (weight_cap_palm hγ hs j hj hub a h hh.le)
    (amount_nonneg _ _ _ _ _ hj hk.nonneg) (weight_cap_palm hγ hs j hj hub b k hk.le)

theorem one_failure (g : Scales θ B I K C l D d L r R)
    (hγ : 0 ≤ γ) (hs : Summable (G γ)) (ht : γ ≤ θ)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ γ)
    (hh : PalmRule S γ h) (ha : spinRadius S a ≤ C.M) :
    oneFailure (spinGraph S) j a h (spinRadius S) C.M C.R ≤ K*pathProfile C.M C.R := by
  have he := g.returnPath.one C.MR S 0 j hj (fun e => (hub e).trans ht)
    a (by rwa [spin_radius]) ∅ h hh.nonneg
    (fun z _ => terminal_cap_palm hγ hs j hj hub z h hh.le)
  simpa only [Trail.missMass,terminalObserve_eq_sum,terminalWeight,Set.mem_empty_iff_false,
    or_self,if_false,oneFailure,spin_radius,one_mul] using he

theorem Scales.cut_upper (g : Scales θ B I K C l D d L r R)
    (hγ : 0 ≤ γ) (hs : Summable (G γ)) (ht : γ ≤ θ)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ γ) (hh : PalmRule S γ h) (hk : PalmRule S γ k)
    (a b : S) (U : Set S) (hu : ∀ z ∈ U, r < spinRadius S z ∧ spinRadius S z ≤ R) :
    Price.apart (spinGraph S) j a b h k U ≤
      Price.restricted (spinGraph S) j a b h k (spinRadius S) d C + upperError B I C d r R := by
  let H := spinGraph S
  let j' := eraseSites H U j
  have hn := eraseSites_nonneg H U j hj
  have hj' (e) := (erase_le hj U e).trans (hub e)
  have hc := g.detector.firstGap
  have hδ := crossRate_nonneg g.inner.tail_nonneg g.inner.ir_nonneg
    g.detector.inner g.detector.middle
  have hw := two_cap hγ hs hn hj' (hh.mask U a) (hk.mask U b) a b
  have hf := restricted_upper H j' a b _ _ (spinRadius S) d C (spinRadius_height S)
    (by omega) hn (hh.mask U a).nonneg (hk.mask U b).nonneg
    (off_rate g hn (fun e => (hj' e).trans ht) a)
    (off_rate g hn (fun e => (hj' e).trans ht) b)
  have hr := g.restore hj (fun e => (hub e).trans ht) U hu
  have h₀ := g.outer.large.pos
  have hd := hr.restricted_cost (C := C) a b h k (by omega) U hh.nonneg hk.nonneg
  have hκ := hr.price_nonneg
  rw [apart_erase,upperError]
  have hc' := mul_le_of_le_one_left (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hδ) hw
  have hd' := mul_le_of_le_one_left (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hκ) hw
  apply hf.trans
  linarith only [hd,hc',hd']

theorem Scales.cut_lower (g : Scales θ B I K C l D d L r R)
    (hγ : 0 ≤ γ) (hs : Summable (G γ)) (ht : γ ≤ θ)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ γ) (hh : PalmRule S γ h) (hk : PalmRule S γ k)
    (ha : spinRadius S a ≤ l) (hb : spinRadius S b ≤ l) :
    Price.restricted (spinGraph S) j a b h k (spinRadius S) d C ≤
      Price.apart (spinGraph S) j a b h k ∅ +
      between (spinGraph S) j a b h k {z | spinRadius S z ≤ l}
        {z | l < spinRadius S z ∧ spinRadius S z ≤ L} +
      lowerError B I K C l D d := by
  obtain ⟨hl,hD,hd,hL⟩ := g.order
  have hm := (hl.trans hD).trans hd
  have hM := C.ml.le.trans (C.lu.trans (C.uv.trans C.vM))
  have hR := hd.trans (hM.trans C.MR)
  have hδ := crossRate_nonneg g.inner.tail_nonneg g.inner.ir_nonneg
    g.detector.middle g.detector.outer
  have hw := two_cap hγ hs hj hub hh hk a b
  have hf := restricted_lower (spinGraph S) j a b h k (spinRadius S) d C
    (spinRadius_height S) (ha.trans hm) (hb.trans hm) hR hj hh.nonneg hk.nonneg
    (middle_rate g hj (fun e => (hub e).trans ht) a b)
  have he := extend_outer (spinGraph S) j a b h k (spinRadius S) l D d C.R L
    (ha.trans hl) hD hR hL ((hl.trans hD).trans (hR.trans hL)) hj hh.nonneg hk.nonneg
  have hv := route_error_palm g.route₁ g.route₂ hγ hs ht hj hub hl hD ha (hb.trans hl) hh hk
  have hh' := (mul_le_of_le_one_right
    (oneFailure_nonneg (spinGraph S) j a h (spinRadius S) C.M C.R hj hh.nonneg)
    (weight_cap_palm hγ hs j hj hub b k hk.le)).trans
      (one_failure g hγ hs ht hj hub hh ((ha.trans hm).trans hM))
  have hk' := (mul_le_of_le_one_left
    (oneFailure_nonneg (spinGraph S) j b k (spinRadius S) C.M C.R hj hk.nonneg)
    (weight_cap_palm hγ hs j hj hub a h hh.le)).trans
      (one_failure g hγ hs ht hj hub hk ((hb.trans hm).trans hM))
  have hset : ({z | spinRadius S z ≤ L} \ {z | spinRadius S z ≤ l}) =
      {z | l < spinRadius S z ∧ spinRadius S z ≤ L} := by
    ext z
    simp [and_comm]
  rw [hset] at he
  rw [lowerError]
  apply hf.trans
  linarith only [he,hv,hh',hk',mul_le_of_le_one_left hδ hw]

theorem Scales.gest (g : Scales θ B I K C l D d L r R)
    (hγ : 0 ≤ γ) (hs : Summable (G γ)) (ht : γ ≤ θ)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ γ) (hh : PalmRule S γ h) (hk : PalmRule S γ k)
    (ha : spinRadius S a ≤ l) (hb : spinRadius S b ≤ l)
    (U : Set S) (hu : ∀ z ∈ U, r < spinRadius S z ∧ spinRadius S z ≤ R) :
    let H := spinGraph S
    let p := spinRadius S
    let old := Price.apart H j a b h k U
    let cut := Price.restricted H j a b h k p d C
    old ≤ cut + upperError B I C d r R ∧
    cut ≤ old + (sideLoss H j a b h k U + sideLoss H j b a k h U) +
      between H j a b h k {z | p z ≤ l} {z | l < p z ∧ p z ≤ L} +
      lowerError B I K C l D d := by
  refine ⟨g.cut_upper hγ hs ht hj hub hh hk a b U hu,?_⟩
  have hcost := addcost (spinGraph S) j a b h k U hj hh.nonneg hk.nonneg
  have he := g.cut_lower hγ hs ht hj hub hh hk ha hb
  exact he.trans (add_le_add (add_le_add (sub_le_iff_le_add'.mp hcost) le_rfl) le_rfl)

end
end IsingLattice.Gest
