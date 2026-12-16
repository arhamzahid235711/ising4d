import Ising4D.formal.ShiftedReject
import Ising4D.formal.PinShort

/-!
# A common admissible region for the two orders of the shifted visit

The first pin at x contributes an ordinary term and a displaced
term. The second leg is pinned only in one of the two assignments.
Both assignments retain the exclusion around x. The lower radial
cut leaves a whole neighbourhood of the later mark available.
-/

namespace IsingLattice.Charges

noncomputable section

open Filter Narrow PalmEstimate Thermal Thermal.Physical
open scoped Classical Topology

def universalKeep (t s : ℝ) (x y a : Site) (pinned : Bool) (v : Site) : Prop :=
  radius 385 t + rounded (T t/10) < maxRadius v ∧
  eligible (betaC-s) (1/T t^80) (radius 405 t) (farRadius s ^ 2) v ∧
  eligible (betaC-s) (1/T t^80) (radius 405 t) (farRadius s ^ 2) (v-a) ∧
  v-x ∉ box (radius 405 t) ∧
  (pinned = true → eligible (betaC-s) (1/T t^80) (radius 405 t) (farRadius s ^ 2) (v-y))

namespace Shifted

variable {t s : ℝ} {x y a v : Site}

def endPole (pinned : Bool) (y a : Site) : Site := if pinned then y else a

def endLeg (β : ℝ) (pinned : Bool) (y a v : Site) : ℝ :=
  G β (v-a) * if pinned then G β (v-y) / G β y else 1

structure Stage (t s : ℝ) (x y a : Site) : Prop where
  scale : Scale t s
  order : radius 400 t ≤ radius 385 t
  strip : shortRadius 10 t ≤ radius 385 t
  room : 3 * radius 385 t ≤ radius 360 t
  first : eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) x
  second : eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) y
  apart : radius 350 t ≤ maxRadius (x-y)
  root : l1 a ≤ 1

theorem stage : ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s → ∀ x y a : Site,
    eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) x →
    eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) y →
    radius 350 t ≤ maxRadius (x-y) → l1 a ≤ 1 → Stage t s x y a := by
  filter_upwards [Shifted.scale,Temperature.radius_lt (a:=385) (b:=400) (by norm_num) (by norm_num),
    short_order_radius (a:=10) (b:=385) (by norm_num) (by norm_num) 1,
    radius_order (a:=360) (b:=385) (by norm_num) (by norm_num) 3]
    with t h hr hn hq s hs x y a hx hy ha hb
  exact ⟨h s hs,hr.le,by simpa using hn,hq,hx,hy,ha,hb⟩

theorem Stage.pos (h : Stage t s x y a) : 0 < radius 385 t :=
  lt_of_lt_of_le ((Nat.zero_lt_succ _).trans_le h.scale.inner) h.order

theorem Stage.last (h : Stage t s x y a) (pinned : Bool) :
    Leg t s a (endPole pinned y a) (endLeg (betaC-s) pinned y a) := by
  unfold endLeg endPole
  cases pinned
  · simpa using ordinary h.scale h.root
  exact displaced h.scale h.root h.second

theorem Stage.away (h : Stage t s x y a) (pinned : Bool) (hv : radius 400 t < maxRadius v)
    (hx : v-x ∈ box (radius 405 t)) : radius 402 t ≤ maxRadius (v-endPole pinned y a) := by
  cases pinned
  · exact (small_origin h.scale h.root hv).le
  exact separate h.scale h.apart hx

theorem Stage.back (h : Stage t s x y a) (pinned : Bool) (hv : radius 400 t < maxRadius v)
    (hy : v-endPole pinned y a ∈ box (radius 405 t)) : radius 402 t ≤ maxRadius (v-x) := by
  cases pinned
  · exact ((not_le.mpr ((gap_order h.scale).trans_lt (small_origin h.scale h.root hv)))
      (maxRadius_le.mpr hy)).elim
  exact separate h.scale (by rw [maxRadius_symm]; exact h.apart) hy

end Shifted
end
end IsingLattice.Charges
