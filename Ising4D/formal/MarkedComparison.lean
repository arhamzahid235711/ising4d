import Ising4D.formal.MarkedLeg

/-!
# Relative-price comparisons with the full displaced leg cost

The factors t and u from MarkedLeg multiply both the leading
survival mass and all local comparison errors. They are left in
unnormalised units throughout the two joint comparisons.
-/

namespace IsingLattice.Charges
noncomputable section

open Finset IsingCurrent CurrentSwitch Price Detector ConnectedHit
open scoped Classical

variable {S : Finset Site} {β γ B C ε δ t u : ℝ} {d s M m N R : ℕ}
  {j k : bonds S → ℝ} {a b v : S} {h h₀ l l₀ : S → ℝ} {L T : Set S}

theorem MarkedLeg.exchange (g : MarkScale β γ B C s M m N R)
    (q : MarkSite S γ M N R j k v) (y : MarkedLeg S γ v h M m t ε) :
    remotePrice (spinGraph S) j k v h
      (fun x => spinRadius S x ≤ s) (fun x => M ≤ spinRadius S x) ≤
      t * exchangeBound B C s M R := by
  have hw := g.origin.source_weighted S j k q.lower
    (fun e => (q.j_bound e).trans g.upper) q.k_nonneg (fun e => (q.upper e).trans g.upper)
    (fun e he => q.common e (by unfold belt above at he; omega))
    v (g.distant.trans q.far) h y.out.nonneg y.out.price (y.rows j q.lower q.j_bound)
  refine hw.trans ?_
  rw [exchangeBound,mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_right
    (y.out.cap q.lower q.j_bound) g.origin.error_nonneg) ?_
  have hc := g.origin.ir_nonneg
  have hw' := windowFactor_nonneg g.origin.tail_nonneg
  have hl := g.origin.large.log_one
  have ht := y.out.price
  apply le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (Nat.cast_le.mpr q.far)) 2))
  exact le_of_eq (by ring)

theorem MarkedLeg.first (g : MarkScale β γ B C s M m N R) (hs : Summable (G γ))
    (q : MarkSite S γ M N R j k v) (hε : 0 ≤ ε)
    (y : MarkedLeg S γ v h M m t ε) (hh₀ : PalmRule S γ h₀)
    (z : ReverseAt S γ a v m ε) (hp : EarlierProduct S γ s m k a v h₀ ε) :
    First (markLaw S j a v h s m)
      (Price.earlier (spinGraph S) k a h₀ (above (spinGraph S) (spinRadius S) s))
      (markRef S γ v m) (G γ (v.val-a.val)*t) (firstBound B C ε s M m N R) := by
  have ha := weight_cap_palm g.lower hs k q.k_nonneg q.upper a h₀ hh₀.le
  exact first_of_products z y.out hε hh₀.nonneg ha (q.first_restore g) (q.outer_restore g)
    hp (fun x => spinRadius S x ≤ s) (fun x => M ≤ spinRadius S x)
    (fun e he _ => q.common e (lt_of_not_ge he).le)
    (fun _ he => Or.inl (not_lt.mp (fun h => he (Or.inl h))))
    (fun e he => Or.inl (g.visible v q.far e he))
    (le_trans (show M ≤ R by have := g.distant; omega) q.far)
    g.exchange_nonneg (y.exchange g q)

theorem MarkedLeg.second (g : MarkScale β γ B C s M m N R) (hs : Summable (G γ))
    (q : MarkSite S γ M N R j k v) (hε : 0 ≤ ε)
    (y : MarkedLeg S γ v l M m u ε) (hl₀ : PalmRule S γ l₀)
    (z : ReverseAt S γ b v m ε) (hp : LaterProduct S γ s m k b v l₀ ε)
    (L : Set S) (ha : spinRadius S a ≤ s) (hL : {x | spinRadius S x ≤ s} ⊆ L)
    (hd : ∀ x ∈ L, N < radiusAt S v.val x) :
    Second (markLaw S j a v h s m)
      (laterLaw (spinGraph S) j b v l (above (spinGraph S) (spinRadius S) s) (markWindow S v m) L)
      (amount (spinGraph S) k l₀ b) (markRef S γ v m) (G γ (v.val-b.val)*u)
      (laterBound B C ε m N) := by
  have hb := weight_cap_palm g.lower hs k q.k_nonneg q.upper b l₀ hl₀.le
  have hδ := g.displaced.error_nonneg
  exact second_of_products (h := h) z y.out hε q.lower q.k_nonneg hl₀.nonneg hb
    (spinRadius S) s L ha hL hδ hδ
    (fun D hD => (q.later_restore g D D Set.Subset.rfl (fun x hx => hd x (hD hx))).2)
    (fun D hD A hA _ => (q.later_restore g A D hA (fun x hx => hd x (hD hx))).1) hp

theorem MarkedLeg.pair (g : MarkScale β γ B C s M m N R)
    (hs : Summable (G γ)) (hε : 0 ≤ ε)
    (x : MarkedLeg S γ v h M m t ε) (y : MarkedLeg S γ v l M m u ε)
    (hh₀ : PalmRule S γ h₀) (hl₀ : PalmRule S γ l₀)
    (ha : spinRadius S a ≤ s) (hd : d ≤ s) (hL : {x | spinRadius S x ≤ s} ⊆ L)
    (w : PairInputs S γ s M m N R j k a b v h₀ l₀ L T ε) :
    pairAt (spinGraph S) j a b h l L T v ≤
      (G γ (v.val-a.val)*t) * (G γ (v.val-b.val)*u) *
        (Price.localJ (spinGraph S) k a b h₀ l₀ (spinRadius S) d *
          pairInverse (markRef S γ v m) + priceError B C ε s M m N R) := by
  have hA := x.first g hs w.site hε hh₀ w.left w.earlier
  have hB := y.second (h := h) g hs w.site hε hl₀ w.right w.later L ha hL w.clear
  have hw := weight_nonneg_palm (S := S) g.lower hs
  exact retained_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w.reads.mem w.reads.edges hd
    w.site.lower x.out.nonneg y.out.nonneg w.site.k_nonneg hh₀.nonneg hl₀.nonneg
    (weight_cap_palm g.lower hs k w.site.k_nonneg w.site.upper b l₀ hl₀.le)
    (legs_cap w.left x.out w.site.lower w.site.j_bound)
    (mul_nonneg (G_nonneg g.lower _) y.out.price) (g.later_nonneg hε)
    (Price.remote_nonneg _ _ _ _ _ _ (fun _ => g.lower) hw hw)
    (Price.remote_unit _ _ _ _ _ (fun _ => g.lower) hw (palm_row_le S g.lower hs v)) hA hB

theorem MarkedLeg.side (g : MarkScale β γ B C s M m N R)
    (hs : Summable (G γ)) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (x : MarkedLeg S γ v h M m t ε) (hl : ∀ z, 0 ≤ l z)
    (hh₀ : PalmRule S γ h₀) (hl₀ : PalmRule S γ l₀)
    (ha : spinRadius S a ≤ s) (hd : d ≤ s)
    (q : MarkSite S γ M N R j k v) (z : ReverseAt S γ a v m ε)
    (hp : EarlierProduct S γ s m k a v h₀ ε)
    (P Q : Set S) (hv : v ∈ Q) (hQ : Q ⊆ P)
    (he : ∀ A : Set S, A ⊆ {x | spinRadius S x ≤ s} →
      amount (spinGraph S) j l b A ≤ amount (spinGraph S) k l₀ b A + δ) :
    sideAt (spinGraph S) j a b h l P v ≤
      (G γ (v.val-a.val)*t) * (Price.localJ (spinGraph S) k a b h₀ l₀ (spinRadius S) d *
        singleInverse (markRef S γ v m) Q + (firstBound B C ε s M m N R + δ)) := by
  have hA := x.first g hs q hε hh₀ z hp
  have hw := weight_nonneg_palm (S := S) g.lower hs
  exact retained_side _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv hQ ha hd
    q.lower x.out.nonneg hl q.k_nonneg hh₀.nonneg hl₀.nonneg
    (weight_cap_palm g.lower hs k q.k_nonneg q.upper b l₀ hl₀.le)
    (legs_cap z x.out q.lower q.j_bound) hδ
    (Price.remote_nonneg _ _ _ _ _ _ (fun _ => g.lower) hw hw) hA he

end
end IsingLattice.Charges
