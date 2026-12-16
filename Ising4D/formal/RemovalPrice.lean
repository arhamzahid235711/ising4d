import Ising4D.formal.Removal

/-!
# Paying the rejected orientations in the original pinned law

First sum over the marked set while retaining its full incoming
normalisation. The exact finite interchange introduces a single
point visit. The spin estimate then applies to each orientation
and the clock absorbs the bounded number of possible roots.
-/

namespace IsingLattice

noncomputable section

open Finset Filter IsingCurrent Ordered Charges Narrow PalmEstimate Thermal Thermal.Physical
open scoped Classical Topology

namespace Charges.Removal

variable {S : Finset Site} {t s : ℝ}

def points (S : Finset Site) (r : ℕ) : Finset S := univ.filter fun v : S => r < maxRadius v.val

theorem exterior_sum (r : ℕ) (P : Set S) (F : Site → ℝ) :
    (∑ v ∈ (exterior r P).toFinset, F v.val) =
      ∑ v ∈ points S r, (if v ∈ P then (1:ℝ) else 0) * F v.val := by
  simp only [ite_mul,one_mul,zero_mul,← sum_filter]
  congr 1
  ext v
  simp [points,exterior,and_comm]

theorem exterior_integral (r : ℕ) (ρ : Set S → ℝ) (F : Site → ℝ) :
    integral ρ (fun P => ∑ v ∈ (exterior r P).toFinset, F v.val) =
      ∑ v ∈ points S r, integral ρ (fun P => if v ∈ P then 1 else 0) * F v.val := by
  simp only [integral,exterior_sum,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem exterior_bound (hγ : 0 ≤ betaC-s) (hs : Summable (G (betaC-s)))
    (z x y : S) (hz : z.val = 0) (a : Site) (pinned : Bool)
    (hr : ∀ H : Finset Site, (∀ v ∈ H, radius 385 t < maxRadius v) →
      (∑ v ∈ H, if universalKeep t s x.val y.val a pinned v then 0
        else G (betaC-s) v * G (betaC-s) (v-a) *
          (1 + G (betaC-s) (v-x.val) / G (betaC-s) x.val) *
          (if pinned then G (betaC-s) (v-y.val) / G (betaC-s) y.val else 1)) ≤ 1/T t^9) :
    integral (pinVisit (betaC-s) z x) (fun P =>
      ∑ v ∈ (exterior (radius 385 t) P).toFinset,
        if universalKeep t s x.val y.val a pinned v.val then 0
        else Shifted.endLeg (betaC-s) pinned y.val a v.val) ≤ 1/T t^9 := by
  let F := fun v => if universalKeep t s x.val y.val a pinned v then 0
    else Shifted.endLeg (betaC-s) pinned y.val a v
  let H := (points S (radius 385 t)).map (Function.Embedding.subtype (· ∈ S))
  have hh : ∀ v ∈ H, radius 385 t < maxRadius v := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hv
    exact (mem_filter.mp hp).2
  have hb := hr H hh
  unfold H at hb
  rw [sum_map] at hb
  rw [exterior_integral _ _ F]
  refine le_trans (sum_le_sum fun v _ => ?_) hb
  refine (mul_le_mul_of_nonneg_right (pinVisit_point hγ hs z x v hz)
    (entry_nonneg hγ t x.val y.val a pinned v.val)).trans_eq ?_
  simp only [Function.Embedding.subtype_apply,Shifted.endLeg]
  split <;> ring

theorem sum_integral {α : Type*} (U : Finset α) (ρ : Set S → ℝ)
    (F : α → Set S → ℝ) :
    integral ρ (fun P => ∑ u ∈ U, F u P) = ∑ u ∈ U, integral ρ (F u) := by
  simp only [integral,mul_sum]
  rw [sum_comm]

end Charges.Removal

namespace Thermal.Physical

theorem raw_price :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, Window t s → ∀ S : Finset Site, ∀ z a b : S, z.val = 0 →
      eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) a.val →
      eligible (betaC-s) (threshold s) (radius 360 t) (farRadius s) b.val →
      radius 350 t ≤ maxRadius (a.val-b.val) →
      integral (pinVisit (betaC-s) z a) (Removal.raw t s a.val b.val) ≤ 1/T t^7 := by
  filter_upwards [Shifted.scale,universal_discard] with t ht hu s hs S z a b hz ha hb hab
  have h := ht s hs
  have hp := h.pos
  have hγ := h.cut.subcritical.1
  have hG := h.cut.subcritical.2.2
  let F := fun (p : Bool) (c : S) (P : Set S) =>
    ∑ v ∈ (Removal.exterior (radius 385 t) P).toFinset,
      if universalKeep t s a.val b.val c.val p v.val then 0
      else Shifted.endLeg (betaC-s) p b.val c.val v.val
  unfold Removal.raw
  rw [Removal.sum_integral _ _ (fun p P => ∑ c ∈ Removal.localRoots S, F p c P)]
  refine le_trans (b := ∑ _p : Bool, ∑ _c ∈ Removal.localRoots S, 1/T t^9) ?_ ?_
  · refine sum_le_sum fun p _ => ?_
    rw [Removal.sum_integral _ _ (F p)]
    exact sum_le_sum fun c hc => Removal.exterior_bound hγ hG z a b hz c.val p
      (hu s hs a.val b.val c.val ha hb hab (mem_filter.mp hc).2 p)
  simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
  have hc : ((Removal.localRoots S).card:ℝ) ≤ 81 := by exact_mod_cast Removal.localRoots_card S
  have hx := pow_le_pow_left₀ (by norm_num) h.large 2
  have hh : 2*((Removal.localRoots S).card:ℝ) ≤ T t^2 := by linarith only [hc,hx]
  rw [mul_one_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right hh (pow_nonneg hp.le 7)).trans_eq (by ring)

end Thermal.Physical
end
end IsingLattice
