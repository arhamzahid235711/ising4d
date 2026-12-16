import Ising4D.formal.ChargeSum
import Ising4D.formal.Contact

/-!
# Tests of the single-vertex deletion cost in finite volumes

The second terminal receives the full susceptibility weight. The first
terminal may have any bounded weight. The Green function dominating the
cost is summable even for an infinite deterministic deletion set.
-/

namespace IsingLattice.Charges
noncomputable section

open Finset Filter IsingCurrent CurrentSwitch IsingCurrent.ConnectedHit IsingCurrent.Ordered
  Depleted Loss
open scoped Classical Topology

variable {β : ℝ} {S : Finset Site}

def finiteCost (β : ℝ) (F : Set Site) (S : Finset Site) (x : Site) : ℝ :=
  palmRow (survive S F) β x - palmRow (survive S (insert 0 F)) β x

def testedCost (β : ℝ) (F : Set Site) (h : Site → ℝ) (S : Finset Site) : ℝ :=
  ∑' x, h x * finiteCost β F S x

theorem pullback_insert (p : S) (F : Set Site) :
    pullback S (insert p.val F) = insert p (pullback S F) := by
  ext x
  simp only [pullback,Set.mem_setOf_eq,Set.mem_insert_iff]
  exact or_congr ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩ Iff.rfl

theorem finiteCost_in (β : ℝ) (F : Set Site) (p : S) (hp : p.val = 0) (x : S) :
    finiteCost β F S x.val =
      row (remaining (spinGraph S) (fun _ => β)) (palmWeight S β) x (pullback S F) -
      row (remaining (spinGraph S) (fun _ => β)) (palmWeight S β) x (insert p (pullback S F)) := by
  rw [finiteCost,← hp,row_in (survive_subset S F) β x,row_in (survive_subset S _) β x,
    exterior_survive,exterior_survive,pullback_insert]
  rfl

theorem finiteCost_out (β : ℝ) (F : Set Site) {x : Site} (hx : x ∉ S) :
    finiteCost β F S x = 0 := by
  have hn (Q : Set Site) : x ∉ survive S Q := fun he => hx (survive_subset S Q he)
  simp [finiteCost,palmRow,spinPair,hn]

theorem finiteCost_bounds (hβ : 0 ≤ β) (hs : Summable (G β)) (F : Set Site)
    (p : S) (hp : p.val = 0) (x : Site) :
    0 ≤ finiteCost β F S x ∧ finiteCost β F S x ≤ G β x := by
  by_cases hx : x ∈ S
  · let a : S := ⟨x,hx⟩
    let J := fun (_ : bonds S) => β
    let R := remaining (spinGraph S) J
    let H := palmWeight S β
    let K := pullback S F
    refine ⟨sub_nonneg.mpr (row_mono (survive_antitone S (Set.subset_insert 0 F)) hβ hs x),?_⟩
    rw [finiteCost_in β F p hp a]
    have hb : row R H a K - row R H a (insert p K) ≤
        correlation (spinGraph S) J (pair a p) * row R H p ∅ := by
      rw [row,row,row,← sum_sub_distrib,mul_sum]
      refine sum_le_sum fun y _ => ?_
      rw [← mul_sub,mul_left_comm,show R ∅ p y = correlation _ J (pair p y) from
        remaining_empty _ _ _ _]
      exact mul_le_mul_of_nonneg_left (remaining_insert_le _ _ _ _ _ _ (fun _ => hβ))
        (weight_nonneg hβ hs S y)
    refine hb.trans ((mul_le_of_le_one_right (correlation_nonneg _ _ _ (fun _ => hβ))
      (palm_row_le S hβ hs p)).trans ?_)
    simpa only [hp,sub_zero] using palm_envelope S hβ a p
  · rw [finiteCost_out β F hx]
    exact ⟨le_rfl,G_nonneg hβ _⟩

theorem testedCost_in (β : ℝ) (F : Set Site) (p : S) (hp : p.val = 0) (h : Site → ℝ) :
    testedCost β F h S =
    average (fun x : S => h x.val) (palmWeight S β)
        (remaining (spinGraph S) (fun _ => β) (pullback S F)) -
      average (fun x : S => h x.val) (palmWeight S β)
        (remaining (spinGraph S) (fun _ => β) (insert p (pullback S F))) := by
  have hsup : Function.support (fun x => h x * finiteCost β F S x) ⊆ Set.range (embedSites S) := by
    intro x hx
    by_cases he : x ∈ S
    · exact ⟨⟨x,he⟩,rfl⟩
    · exact (hx (by simp [finiteCost_out β F he])).elim
  rw [testedCost,← (embedSites S).injective.tsum_eq hsup,tsum_fintype,average,average,
    ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  change h x.val * finiteCost β F S x.val = _
  rw [finiteCost_in β F p hp x,row,row,mul_sub,mul_sum,mul_sum]
  simp only [mul_assoc]

theorem finiteCost_tendsto (hβ : 0 ≤ β) (hs : Summable (G β)) (F : Set Site) (x : Site) :
    Tendsto (fun S => finiteCost β F S x) atTop (𝓝 (addCost β x F 0)) :=
  (row_tendsto hβ hs x F).sub (row_tendsto hβ hs x (insert 0 F))

theorem testedCost_tendsto (hβ : 0 ≤ β) (hs : Summable (G β)) (F : Set Site)
    (h : Site → ℝ) {M : ℝ} (hh : ∀ x, |h x| ≤ M) :
    Tendsto (testedCost β F h) atTop (𝓝 (∑' x, h x * addCost β x F 0)) := by
  refine tendsto_tsum_of_dominated_convergence
    (f := fun S x => h x * finiteCost β F S x) (hs.mul_left M)
    (fun x => (finiteCost_tendsto hβ hs F x).const_mul _) ?_
  filter_upwards [eventually_site 0] with D hd
  intro x
  have hx := finiteCost_bounds hβ hs F (⟨0,hd⟩ : D) rfl x
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hx.1]
  exact mul_le_mul (hh x) hx.2 hx.1 ((abs_nonneg _).trans (hh x))

theorem starCost_tendsto (hβ : 0 ≤ β) (hs : Summable (G β)) (P : Finset Site) :
    Tendsto (testedCost β (earlier 0 P) (fun _ => 1 / chi β)) atTop (𝓝 (starCharge β P 0)) := by
  have ht := testedCost_tendsto hβ hs (earlier 0 P) (fun _ => 1 / chi β)
    (M := |1 / chi β|) (fun _ => le_rfl)
  rw [tsum_mul_left,one_div,inv_mul_eq_div] at ht
  simpa only [one_div] using ht

def pointWeight (a x : Site) : ℝ := if x = a then 1 else 0

theorem pointCost (β : ℝ) (F : Set Site) (x : Site) (D : Finset Site) :
    testedCost β F (pointWeight x) D = finiteCost β F D x := by
  rw [testedCost,tsum_eq_single x]
  · simp [pointWeight]
  · intro y hy; simp [pointWeight,hy]

end
end IsingLattice.Charges
