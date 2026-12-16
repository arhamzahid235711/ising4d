import Ising4D.formal.GestExterior
import Ising4D.formal.GestScale

/-!
# Removing the inner disconnection test for the two shifted roots

There is no earlier local survival factor for the shifted price.
A failure of the exterior detector either survives the inner test at
the outer radius of the cut or is charged to an intersection in the
larger ball. Use the upper sandwich for the latter term. All masses
retain both original row denominators.
-/

namespace IsingCurrent.Price
noncomputable section
open Detector ConnectedHit Ordered Simultaneous Finset
open scoped Classical
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
variable (G : Bonds E V) (J : E → ℝ) (a b : V) (h k : V → ℝ)
variable (r : V → ℕ) (C : Cut)

theorem restricted_exterior (d : ℕ)
    (hj : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y) :
    restricted G J a b h k r d C ≤ tested G J a b h k (opposite (Exterior G r C)) :=
  tested_mono G J a b h k hj hh hk _ _ (fun _ _ hx => hx.2)

theorem exterior_restrict (L : ℕ) (ha : r a ≤ C.R) (hL : C.R ≤ L)
    (hj : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y) :
    tested G J a b h k (opposite (Exterior G r C)) ≤
      restricted G J a b h k r C.R C + between G J a b h k ∅ {v | r v ≤ L} := by
  let inTest := Local G r C.R a b
  let inner := avoid inTest (Exterior G r C)
  let any : Event E := fun _ _ => True
  have hu := tested_union G J a b h k hj hh hk inner (avoid any inTest)
  have hm := tested_mono G J a b h k hj hh hk (opposite (Exterior G r C))
    (fun n m => inner n m ∨ avoid any inTest n m)
    (fun n m h => (em (inTest n m)).imp (fun h' => ⟨h',h⟩) (fun h' => ⟨trivial,h'⟩))
  refine (hm.trans hu).trans (add_le_add le_rfl ?_)
  rw [tested_split _ _ _ _ _ _ any inTest (fun _ _ _ => trivial)]
  have ht := tested_bound G J a b h k hj hh hk any
  have hs := sandwich_upper G J a b h k r C.R L ha hL hj hh hk
  have he := extendcost G J a b h k ∅ {v | r v ≤ L} (Set.empty_subset _) hj hh hk
  have hc : cutRow G J a b h k ∅ = amount G J h a ∅ * amount G J k b ∅ := by
    simp only [cutRow,Set.inter_empty,← sum_mul,arm_total G J h a hj]
  rw [hc,Set.diff_empty] at he
  exact (sub_le_sub ht hs).trans he

end
end IsingCurrent.Price

namespace IsingLattice.Gest
noncomputable section
open IsingCurrent.ConnectedHit IsingCurrent.Simultaneous IsingCurrent.Ordered
open IsingCurrent Price Detector FreeEndpoint Charges Depleted Cylinder
open scoped Classical
variable {S : Finset Site} {θ γ B I K : ℝ} {C : Cut} {l D d L r R : ℕ}
variable {j : bonds S → ℝ} {a b : S} {h k : S → ℝ}

theorem Scales.exterior_lower (g : Scales θ B I K C l D d L r R)
    (hγ : 0 ≤ γ) (hs : Summable (G γ)) (ht : γ ≤ θ)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ γ) (hh : PalmRule S γ h) (hk : PalmRule S γ k)
    (a b : S) :
    Price.apart (spinGraph S) j a b h k ∅ ≤
      tested (spinGraph S) j a b h k (opposite (Exterior (spinGraph S) (spinRadius S) C)) +
      upperError B I C d r R := by
  exact (g.cut_upper hγ hs ht hj hub hh hk a b ∅ (fun _ hz => False.elim hz)).trans
    (add_le_add (restricted_exterior _ _ _ _ _ _ _ _ _ hj hh.nonneg hk.nonneg) le_rfl)

theorem Scales.exterior_upper (g : Scales θ B I K C l D d L r R)
    (hK : 0 ≤ K) (hγ : 0 ≤ γ) (hs : Summable (G γ)) (ht : γ ≤ θ)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ γ) (hh : PalmRule S γ h) (hk : PalmRule S γ k)
    (ha : spinRadius S a ≤ C.m) (hb : spinRadius S b ≤ C.m)
    (A : ℕ) (hA : L ≤ A) :
    tested (spinGraph S) j a b h k (opposite (Exterior (spinGraph S) (spinRadius S) C)) ≤
      Price.apart (spinGraph S) j a b h k ∅ + lowerError B I K C l D d +
        between (spinGraph S) j a b h k ∅ {v | spinRadius S v ≤ A} := by
  have hM := C.ml.le.trans (C.lu.trans (C.uv.trans C.vM))
  have hL := g.order.2.2.2.trans hA
  apply (exterior_restrict _ _ _ _ _ _ _ _ A ((ha.trans hM).trans C.MR) hL hj
    hh.nonneg hk.nonneg).trans
  refine add_le_add ?_ le_rfl
  have hδ := crossRate_nonneg g.inner.tail_nonneg g.inner.ir_nonneg
    g.detector.middle g.detector.outer
  have hw := two_cap hγ hs hj hub hh hk a b
  have hf := restricted_lower (spinGraph S) j a b h k (spinRadius S) C.R C
    (spinRadius_height S) ha hb le_rfl hj hh.nonneg hk.nonneg
    (middle_rate g hj (fun e => (hub e).trans ht) a b)
  have hh' := (mul_le_of_le_one_right
    (oneFailure_nonneg (spinGraph S) j a h (spinRadius S) C.M C.R hj hh.nonneg)
    (weight_cap_palm hγ hs j hj hub b k hk.le)).trans
      (one_failure g hγ hs ht hj hub hh (ha.trans hM))
  have hk' := (mul_le_of_le_one_left
    (oneFailure_nonneg (spinGraph S) j b k (spinRadius S) C.M C.R hj hk.nonneg)
    (weight_cap_palm hγ hs j hj hub a h hh.le)).trans
      (one_failure g hγ hs ht hj hub hk (hb.trans hM))
  have hv : 0 ≤ routeError K l D d := by unfold routeError pathProfile; positivity
  rw [lowerError]
  apply hf.trans
  linarith only [hv,hh',hk',mul_le_of_le_one_left hδ hw]

theorem exterior_eq (S : Finset Site) (γ : ℝ) (W : Set Site) (a b : S) (C : Cut) :
    let j := eraseSites (spinGraph S) (pullback S W) (fun _ => γ)
    let f := fun z => terminalWeight (palmWeight S γ) (pullback S W) z
    exterior S γ W a b C =
      tested (spinGraph S) j a b (f a) (f b) (opposite (Exterior (spinGraph S) (spinRadius S) C)) := by
  have hj : Modified.profile (varied γ γ W) S = eraseSites (spinGraph S) (pullback S W)
      (fun _ => γ) := by
    funext e
    have h : incident latticeGraph W (Cylinder.label S e) ↔ incident (spinGraph S) (pullback S W) e := Iff.rfl
    simp [Modified.profile,varied,eraseSites,eraseBonds,replaceOn,Price.incidentPath,h]
  rw [exterior,hj]
  rfl

end
end IsingLattice.Gest
