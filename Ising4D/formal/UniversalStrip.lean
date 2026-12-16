import Ising4D.formal.UniversalKeep

/-!
# Thin radial boundary in the two orders

Every pole is either within one step of the origin or beyond
three times the inner cutoff. In the boundary strip both poles
of each leg are therefore uniformly distant. Counting just the
strip, instead of the whole box, gives a rapidly decreasing cost.
-/

namespace IsingLattice.Charges.Shifted

noncomputable section

open Filter Finset Narrow PalmEstimate Thermal Thermal.Physical
open scoped Classical Topology

variable {t s : ℝ} {x y a c v : Site} {f : Site → ℝ}

def shell (t : ℝ) := radialBand (radius 385 t) (radius 385 t + shortRadius 10 t)

def shellRate (t : ℝ) := T t^20 * (2*irCost/(radius 385 t:ℝ)^2) * (2*irCost/(radius 385 t:ℝ)^2)

def shellTotal (t : ℝ) :=
  4000 * irCost^2 * T t^20 * ((shortRadius 10 t:ℝ) / radius 385 t)

theorem shell_rapid : Rapid shellTotal := by
  have hi := irCost_pos
  exact ((Poly.const (show 0 ≤ 4000*irCost^2 by positivity)).mul
    (Poly.clock.pow 20)).mul_rapid
      (Rapid.short_to_radius (by norm_num : (5:ℝ) ≤ 10) (by norm_num : (0:ℝ) < 385))

theorem Stage.shell_distance (h : Stage t s x y a) (hv : v ∈ shell t) (u : Site)
    (hu : l1 u ≤ 1 ∨ eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) u) :
    radius 385 t ≤ maxRadius (v-u) := by
  have hlo := lt_of_not_ge (fun he => (mem_sdiff.mp hv).2 (maxRadius_le.mp he))
  have hhi := maxRadius_le.mpr (mem_sdiff.mp hv).1
  rcases hu with hu|hu
  · have := (maxRadius_le_l1 _).trans hu
    have h₁ := maxRadius_triangle 0 u v
    rw [sub_zero,sub_zero] at h₁
    omega
  have hu' := lt_of_not_ge (fun he => (mem_sdiff.mp hu.1).2 (maxRadius_le.mp he))
  have h₁ := maxRadius_triangle 0 v u
  rw [sub_zero,sub_zero,maxRadius_symm u v] at h₁
  have := h.room
  have := h.strip
  omega

theorem Stage.shell_spin (h : Stage t s x y a) (hv : v ∈ shell t) (u : Site)
    (hu : l1 u ≤ 1 ∨ eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) u) :
    G (betaC-s) (v-u) ≤ irCost/(radius 385 t:ℝ)^2 := by
  have hp := h.pos
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
    ((Nat.cast_le.mpr (h.shell_distance hv u hu)).trans (le_add_of_nonneg_left zero_le_one)) 2)
    (G_nonneg h.scale.cut.subcritical.1 _)).trans (h.scale.ir _)

theorem Stage.shell_bound (h : Stage t s x y a) (pinned : Bool)
    (l : Leg t s 0 c f) (hc : c = 0 ∨ c = x) (hv : v ∈ shell t) :
    f v * endLeg (betaC-s) pinned y a v ≤ shellRate t := by
  have ht := h.scale.pos
  have hi := irCost_pos
  have hl : basic (betaC-s) 0 c v ≤ 2*irCost/(radius 385 t:ℝ)^2 := by
    rw [basic,two_mul,add_div]
    refine add_le_add (h.shell_spin hv _ (Or.inl l.near)) (h.shell_spin hv c ?_)
    rcases hc with rfl|rfl
    · exact Or.inl l.near
    exact Or.inr h.first
  have hr : basic (betaC-s) a (endPole pinned y a) v ≤ 2*irCost/(radius 385 t:ℝ)^2 := by
    rw [basic,two_mul,add_div]
    apply add_le_add (h.shell_spin hv _ (Or.inl h.root))
    apply h.shell_spin hv
    cases pinned
    · exact Or.inl h.root
    exact Or.inr h.second
  exact (leg_product l (h.last pinned) v).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hl (pow_nonneg ht.le 20)) hr
      (basic_nonneg h.scale.cut.subcritical.1 _ _ _) (by positivity))

theorem Stage.shell_sum (h : Stage t s x y a) (V : Finset Site) :
    (∑ v ∈ V, if v ∈ shell t then shellRate t else 0) ≤ shellTotal t := by
  let K := V.filter (· ∈ shell t)
  have hc : (K.card:ℝ) ≤ 1000*(shortRadius 10 t:ℝ)*(radius 385 t:ℝ)^3 :=
    (Nat.cast_le.mpr (card_le_card (show K ⊆ shell t from
      fun _ hv => (mem_filter.mp hv).2))).trans (band_card h.pos h.strip)
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hr : 0 ≤ shellRate t := by
    have := h.scale.pos
    have := irCost_pos
    unfold shellRate
    positivity
  refine (mul_le_mul_of_nonneg_right hc hr).trans_eq ?_
  have hp := h.pos
  unfold shellRate shellTotal
  field_simp
  ring

end
end IsingLattice.Charges.Shifted
