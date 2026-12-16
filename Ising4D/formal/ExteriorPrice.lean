import Ising4D.formal.ExteriorHoles
import Ising4D.formal.PriceMask
import Ising4D.formal.PinUpper

/-!
# A uniform deterministic upper price for the early hit of distant roots

The exceptional set consists of bad pole weights, the thin boundary
of the hit box, and sites close to the outer deletion. The first two
costs are deterministic. Only the third needs a Palm average.
-/

namespace IsingLattice.Gest
noncomputable section
open Finset Charges IsingCurrent Price Depleted Filter
open scoped Classical

variable {β γ B I ξ ε Z : ℝ} {H N L D r R A P M n m : ℕ}
    {a b z : Site} {S : Finset Site}

/-- A deterministic majorant on lattice sites. The same site may
be counted in more than one exceptional set. -/
def markCost (γ ξ Z : ℝ) (a b : Site) (R M L H N : ℕ) (Q : Finset Site) (v : Site) : ℝ :=
  retainedPole γ ξ a b R M v * Z +
  (if ¬admissible γ ξ a b R M v then poleWeight γ a b v else 0) +
  (if L < maxRadius v then poleWeight γ a b v else 0) +
  poleWeight γ a b v * blocked H N v Q

def baseCost (γ I ξ Z : ℝ) (R P M n A L D r : ℕ) :=
  (bubble (G γ) A - bubble (G γ) R) * Z +
    badCost γ I ξ R P M n + boundary I L D r

theorem sum_marks (hγ : 0 ≤ γ) (hs : Summable (G γ)) (hir : InfraredMajorant γ I)
    (hz : 0 ≤ Z) (h : MarkRegion ξ a b R P M n)
    (ha : maxRadius a + D ≤ L) (hb : maxRadius b + D ≤ L) (hd : 0 < D) (hr : r ≤ L)
    (ha' : maxRadius a + (L+r) ≤ A) (hb' : maxRadius b + (L+r) ≤ A) (hR : R ≤ A)
    (H N : ℕ) (Q K : Finset Site) (hk : K ⊆ box (L+r)) :
    (∑ v ∈ K, markCost γ ξ Z a b R M L H N Q v) ≤
      baseCost γ I ξ Z R P M n A L D r + maskCost γ a b H N (L+r) Q := by
  unfold markCost baseCost
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_mul,← sum_filter,← sum_filter]
  refine add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (pole_retained γ ξ R M K ha' hb' hR
      (fun _ hv => maxRadius_le.mpr (hk hv))) hz) ?_) ?_) ?_
  · exact sum_bad hγ hs hir h.gap h.apart h.outer h.cover h.threshold _
      fun _ hv => (mem_filter.mp hv).2
  · refine pole_boundary hγ hir hd hr ha hb _ ?_
    intro v hv
    have ht := mem_filter.mp hv
    exact mem_sdiff.mpr ⟨hk ht.1,fun hp => not_le.mpr ht.2 (maxRadius_le.mpr hp)⟩
  · exact sum_le_sum_of_subset_of_nonneg hk fun _ _ _ =>
      mul_nonneg (pole_nonneg hγ _ _ _) (blocked_bounds _ _ _ _).1

theorem mark_estimate (hγ : 0 ≤ γ) (hz : 0 ≤ Z) (Q : Finset Site) (x : ℝ)
    (h₀ : x ≤ pairLeg γ a b z)
    (hp : admissible γ ξ a b R M z → maxRadius z ≤ L → blocked H N z Q ≠ 1 →
      x ≤ pairLeg γ a b z * Z) :
    x ≤ markCost γ ξ Z a b R M L H N Q z := by
  have hn := pole_nonneg hγ a b z
  have hq := mul_nonneg hn (blocked_bounds H N z Q).1
  have h₁ : 0 ≤ (if L < maxRadius z then poleWeight γ a b z else 0) := ite_nonneg hn le_rfl
  change x ≤ poleWeight γ a b z at h₀
  unfold markCost retainedPole
  by_cases ha : admissible γ ξ a b R M z
  · rw [if_pos ha,if_neg (not_not.mpr ha),add_zero]
    have hu := mul_nonneg hn hz
    by_cases hl : L < maxRadius z
    · rw [if_pos hl]
      linarith only [hu,h₀,hq]
    rw [if_neg hl,add_zero]
    by_cases hw : blocked H N z Q = 1
    · rw [hw,mul_one]
      exact h₀.trans (le_add_of_nonneg_left hu)
    exact (hp ha (le_of_not_gt hl) hw).trans (le_add_of_nonneg_right hq)
  · rw [if_neg ha,if_pos ha,zero_mul,zero_add]
    linarith only [h₁,h₀,hq]

theorem mark_inside (v : S) (hv : maxRadius v.val ≤ L) (hm : m ≤ r) :
    ReadsMark S v m {x | spinRadius S x ≤ L+r} := by
  intro x hx
  have h := maxRadius_triangle 0 v.val x.val
  rw [sub_zero,sub_zero] at h
  exact h.trans (Nat.add_le_add hv (le_trans hx hm))

theorem mark_undeleted (γ : ℝ) {v : S} {Q : Finset Site} {W : Set Site}
    (hw : W ⊆ (↑Q : Set Site) \ ↑(box H)) (hv : blocked H N v.val Q ≠ 1)
    (e : bonds S) (he : radiusAt S v.val ((spinGraph S).left e) < N) :
    eraseSites (spinGraph S) (pullback S W) (fun _ => γ) e = γ := by
  have hc : ∀ x ∈ pullback S W, N < radiusAt S v.val x := by
    intro x hx
    have hh := hw hx
    exact blocked_clear hv x.val hh.1 (not_le.mp fun h => hh.2 (maxRadius_le.mp h))
  simp [eraseSites,eraseBonds,replaceOn,untouched_at_mark hc e he]

/-- A common error for all subsets of Q outside the retained shell. -/
theorem between_price (g : GapScale β B I m N)
    (hγ : 0 ≤ γ) (hs : Summable (G γ)) (ht : γ ≤ β) (hir : InfraredMajorant γ I)
    (hε : 0 ≤ ε) (hz : 0 ≤ Z) (a b : S) (h : MarkRegion ξ a.val b.val R P M n)
    (ha : maxRadius a.val + D ≤ L) (hb : maxRadius b.val + D ≤ L) (hd : 0 < D)
    (hr : r ≤ L) (hm : m ≤ r) (ha' : maxRadius a.val + (L+r) ≤ A)
    (hb' : maxRadius b.val + (L+r) ≤ A) (hR : R ≤ A)
    (hu : ∀ v : S, v.val ∈ box (L+r) → admissible γ ξ a.val b.val R M v.val →
      ReverseAt S γ a v m ε ∧ ReverseAt S γ b v m ε ∧
        pairInverse (markRef S γ v m) + 4*(ε+gapError B I m N) ≤ Z)
    (Q : Finset Site) (W : Set Site) (hw : W ⊆ (↑Q : Set Site) \ ↑(box H)) :
    let j := eraseSites (spinGraph S) (pullback S W) (fun _ => γ)
    let f := fun x => terminalWeight (palmWeight S γ) (pullback S W) x
    between (spinGraph S) j a b (f a) (f b) ∅ {x | spinRadius S x ≤ L+r} ≤
      baseCost γ I ξ Z R P M n A L D r + maskCost γ a.val b.val H N (L+r) Q := by
  intro j f
  let T := {x : S | spinRadius S x ≤ L+r}
  letI : Fintype T := @Subtype.fintype S (Membership.mem T)
    (fun x => Classical.propDecidable (x ∈ T)) (Finset.Subtype.fintype S)
  have hK := sum_marks hγ hs hir hz h ha hb hd hr ha' hb' hR H N Q
    (T.toFinset.map (embedSites S)) (by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hz
      have hx : v ∈ T := Set.mem_toFinset.mp hv
      exact maxRadius_le.mp (show maxRadius v.val ≤ L+r from hx))
  rw [sum_map] at hK
  change (∑ v ∈ T.toFinset, markCost γ ξ Z a.val b.val R M L H N Q v.val) ≤ _ at hK
  change between (spinGraph S) j a b (f a) (f b) ∅ T ≤ _
  rw [between_eq_sum]
  apply le_trans _ hK
  have hj : ∀ e, 0 ≤ j e := eraseSites_nonneg _ _ _ fun _ => hγ
  have hub : ∀ e, j e ≤ γ := by
    intro e
    unfold j eraseSites eraseBonds replaceOn
    split
    · exact hγ
    · exact le_rfl
  have hf (x : S) : PalmRule S γ (f x) := (PalmRule.full S hγ hs).mask _ _
  refine Finset.sum_le_sum (s := T.toFinset)
    (f := pairAt (spinGraph S) j a b (f a) (f b) ∅ T)
    (g := fun v => markCost γ ξ Z a.val b.val R M L H N Q v.val) fun v hv => ?_
  have hraw := raw_pair hγ hs hj hub (hf a) (hf b) a b v ∅ T
  apply mark_estimate (a := a.val) (b := b.val) (z := v.val)
    (R := R) (M := M) (L := L) (H := H) (N := N) (ξ := ξ) hγ hz Q _ hraw
  intro hv' hl hh
  have hx : v ∈ T := Set.mem_toFinset.mp hv
  obtain ⟨h₁,h₂,h₃⟩ := hu v (maxRadius_le.mp (show maxRadius v.val ≤ L+r from hx)) hv'
  exact (g.pair_local hγ hs ht hε hj hub (hf a) (hf b) (mark_undeleted γ hw hh)
    h₁ h₂ (mark_inside v hl hm)).trans
    (mul_le_mul_of_nonneg_left h₃ (pairLeg_nonneg hγ _ _ _))

end
end IsingLattice.Gest
