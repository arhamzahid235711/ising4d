import Ising4D.formal.UniversalStrip

/-!
# Excluding the first pin even in the ordinary summand

The marked bound has two summands. When the ordinary one is used,
the original pin x still has to be avoided. Its small neighbourhood
is charged using the gap to the other pin, keeping the original
normalisation. No lower bound at the displacement v−x is needed.
-/

namespace IsingLattice.Charges.Shifted

noncomputable section

open Filter Finset Narrow PalmEstimate Thermal Thermal.Physical
open scoped Classical Topology

variable {t s : ℝ} {x y a c v : Site} {f : Site → ℝ}

def relaxed (t s : ℝ) (x y a : Site) (pinned : Bool) (v : Site) :=
  maxRadius v ≤ radius 385 t + shortRadius 10 t ∨
  v-x ∈ box (radius 405 t) ∨ universalKeep t s x y a pinned v

theorem relax (pinned : Bool)
    (h₁ : good t s 0 c v) (h₂ : good t s a (endPole pinned y a) v) :
    relaxed t s x y a pinned v := by
  by_cases hr : maxRadius v ≤ radius 385 t + shortRadius 10 t
  · exact Or.inl hr
  by_cases hx : v-x ∈ box (radius 405 t)
  · exact Or.inr (Or.inl hx)
  refine Or.inr (Or.inr ⟨lt_of_not_ge hr,?_,h₂.1,hx,?_⟩)
  · simpa only [sub_zero] using h₁.1
  intro h
  subst pinned
  exact h₂.2

theorem Stage.relaxed (h : Stage t s x y a) (pinned : Bool)
    (l : Leg t s 0 c f) (hc : c = 0 ∨ c = x) (V : Finset Site)
    (hV : ∀ v ∈ V, radius 385 t < maxRadius v) :
    (∑ v ∈ V, if Shifted.relaxed t s x y a pinned v then 0
      else f v * endLeg (betaC-s) pinned y a v) ≤ 1/T t^11 := by
  have hh := h.scale
  have hv (v) (he : v ∈ V) := h.order.trans_lt (hV v he)
  refine reject hh l (h.last pinned) V hv ?_ ?_ _ (fun _ => relax pinned)
  · intro v he hn
    rcases hc with rfl|rfl
    · exact ((not_le.mpr ((gap_order hh).trans_lt (small_origin hh l.near (hv v he))))
        (maxRadius_le.mpr hn)).elim
    exact h.away pinned (hv v he) hn
  intro v he hn
  rcases hc with rfl|rfl
  · exact (small_origin hh l.near (hv v he)).le
  exact h.back pinned (hv v he) hn

theorem Stage.near (h : Stage t s x y a) (pinned : Bool)
    (hf : f v ≤ T t^10 * basic (betaC-s) 0 x v)
    (hv : radius 385 t < maxRadius v) (hn : v-x ∈ box (radius 405 t)) :
    f v * endLeg (betaC-s) pinned y a v ≤
      1/T t^20 * rejection t s 0 x a (endPole pinned y a) v := by
  have hs := h.scale
  have ht := hs.pos
  have hu := h.order.trans_lt hv
  have hβ := hs.cut.subcritical.1
  have hm := basic_nonneg hβ 0 x v
  have hb := (h.last pinned).major v
  have hw := (h.last pinned).nonneg v
  have he : basic (betaC-s) a (endPole pinned y a) v ≤ 2*irCost/(radius 402 t:ℝ)^2 :=
    (add_le_add (near_spin hs _ (small_origin hs h.root hu).le)
      (near_spin hs _ (h.away pinned hu hn))).trans_eq (by ring)
  have hc := (mul_le_mul_of_nonneg_left he (pow_nonneg ht.le 20)).trans (near_scale hs)
  have hi : 2/(radius 405 t:ℝ)^2 * basic (betaC-s) 0 x v ≤ nearCost t s 0 x v := by
    rw [nearCost,volumeCost,if_pos hn,div_eq_mul_inv,
      show ((radius 405 t:ℝ)^4)⁻¹ = (((radius 405 t:ℝ)^2)⁻¹)^2 by ring]
    linarith only [sq_nonneg (basic (betaC-s) 0 x v - ((radius 405 t:ℝ)^2)⁻¹)]
  refine (mul_le_mul hf hb hw (by positivity)).trans ?_
  refine le_trans (b := T t^20 * basic (betaC-s) a (endPole pinned y a) v *
    basic (betaC-s) 0 x v) (le_of_eq (by ring)) ?_
  refine (mul_le_mul_of_nonneg_right hc hm).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((hi.trans (le_add_of_nonneg_right (far_nonneg hs _ _ _))).trans
      (le_add_of_nonneg_right (weak_nonneg _ _ _ _ _ _))) (by positivity)

end
end IsingLattice.Charges.Shifted
