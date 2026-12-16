import Ising4D.formal.PriceSum
import Ising4D.formal.PriceRate
import Ising4D.formal.PriceMoment

/-!
# Extending a weighted disconnection window to infinity

The lead cost retains its earlier disconnection factor. Marks outside
a prescribed good set are charged at full cost. Different choices
of the good set for different fixed graphs are allowed.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent Price Detector ConnectedHit Finset Filter Trail
open scoped Classical Topology

variable {S : Finset Site} {β γ B C ε K Z : ℝ} {s M m N R d l D W : ℕ}
variable {j k : bonds S → ℝ} {a b : S} {h h₀ f f₀ : S → ℝ}

def pairRange (γ : ℝ) (a b : Site) (V : Set Site) : ℝ :=
  ∑' z, if z ∈ V then pairLeg γ a b z else 0

def pairTail (γ : ℝ) (a b : Site) (l : ℕ) : ℝ :=
  pairRange γ a b {z | l < maxRadius z}

def pairReject (γ : ℝ) (a b : Site) (l : ℕ) (V : Set Site) : ℝ :=
  pairRange γ a b ({z | l < maxRadius z} \ V)

theorem pairRange_nonneg (hγ : 0 ≤ γ) (a b : Site) (V : Set Site) : 0 ≤ pairRange γ a b V :=
  tsum_nonneg fun z => by split; exact pairLeg_nonneg hγ _ _ _; exact le_rfl

theorem pairRange_summable (hγ : 0 ≤ γ) (hs : Summable (G γ)) (a b : Site) (V : Set Site) :
    Summable (fun z => if z ∈ V then pairLeg γ a b z else 0) := by
  apply Summable.of_nonneg_of_le _ _ (G_row_summable hs a)
  · intro z
    split
    · exact pairLeg_nonneg hγ _ _ _
    · exact le_rfl
  · intro z
    split
    · exact mul_le_of_le_one_right (G_nonneg hγ _) (G_le_one hγ _)
    · exact G_nonneg hγ _

theorem pairRange_finite (hγ : 0 ≤ γ) (hs : Summable (G γ))
    (a b : Site) (V : Set Site) (S : Finset Site) :
    (∑ z : S, if z.val ∈ V then pairLeg γ a b z.val else 0) ≤ pairRange γ a b V := by
  have hh := (pairRange_summable hγ hs a b V).sum_le_tsum S (fun x _ => by
    split; exact pairLeg_nonneg hγ _ _ _; exact le_rfl)
  rw [← sum_coe_sort] at hh
  exact hh

theorem pairTail_finite (hγ : 0 ≤ γ) (hs : Summable (G γ))
    (a b : Site) (l : ℕ) (S : Finset Site) (T : Set S)
    (hT : ∀ z ∈ T, l < spinRadius S z) :
    (∑ z ∈ T.toFinset,
      pairLeg γ a b z.val) ≤ pairTail γ a b l := by
  have hh := pairRange_finite hγ hs a b {x | l < maxRadius x} S
  apply le_trans _ hh
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ T.toFinset) _)
  · refine sum_le_sum fun z hz => ?_
    rw [if_pos (show z.val ∈ {x | l < maxRadius x} from hT z (Set.mem_toFinset.mp hz))]
  · intro z _ _
    split
    · exact pairLeg_nonneg hγ _ _ _
    · exact le_rfl

theorem pairReject_finite (hγ : 0 ≤ γ) (hs : Summable (G γ))
    (a b : Site) (l : ℕ) (V : Set Site) (S : Finset Site) (T A : Set S)
    (hT : ∀ z ∈ T, l < spinRadius S z) (hA : ∀ z, z.val ∈ V → z ∈ A) :
    (∑ z ∈ T.toFinset,
      if z ∈ A then 0 else pairLeg γ a b z.val) ≤ pairReject γ a b l V := by
  apply le_trans _ (pairRange_finite hγ hs a b ({x | l < maxRadius x} \ V) S)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ T.toFinset) _)
  · refine sum_le_sum fun z hz => ?_
    by_cases ha : z ∈ A
    · rw [if_pos ha]
      split
      · exact pairLeg_nonneg hγ _ _ _
      · exact le_rfl
    rw [if_neg ha,if_pos (show z.val ∈ ({x | l < maxRadius x} \ V) from
      ⟨hT z (Set.mem_toFinset.mp hz),mt (hA z) ha⟩)]
  · intro z _ _
    split
    · exact pairLeg_nonneg hγ _ _ _
    · exact le_rfl

def routeError (K : ℝ) (l D W : ℕ) : ℝ := K * (pathProfile l D + pathProfile D W)

theorem route_error_palm (g : PathScales β B C K l D) (g' : PathScales β B C K D W)
    (hγ : 0 ≤ γ) (hs : Summable (G γ)) (hβ : γ ≤ β)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ γ)
    (hl : l ≤ D) (hd : D ≤ W) (ha : spinRadius S a ≤ l) (hb : spinRadius S b ≤ D)
    (hh : PalmRule S γ h) (hf : PalmRule S γ f) :
    detourError (spinGraph S) j a b h f (spinRadius S) l D W ≤ routeError K l D W := by
  have hz : radiusAt S 0 = spinRadius S := by funext z; simp [radiusAt,spinRadius]
  have he := detourError_rate g g' hl hd S 0 j hj (fun e => (hub e).trans hβ)
    a b (by rw [hz]; exact ha) (by rw [hz]; exact hb) ∅ ∅ h f hh.nonneg hf.nonneg
    (fun z _ => terminal_cap_palm hγ hs j hj hub z h hh.le)
    (fun z _ => terminal_cap_palm hγ hs j hj hub z f hf.le)
  have hw (k : S → ℝ) (u : S) : terminalWeight k ∅ u = k := by funext z; simp [terminalWeight]
  rw [hw,hw,hz,one_mul,one_mul] at he
  exact he

theorem MarkScale.extend (g : MarkScale β γ B C s M m N R)
    (g₁ : PathScales β B C K l D) (g₂ : PathScales β B C K D W)
    (hs : Summable (G γ)) (hε : 0 ≤ ε) (hZ : 0 ≤ Z)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ γ) (hk : ∀ e, 0 ≤ k e)
    (hh : PalmRule S γ h) (hf : PalmRule S γ f) (hh₀ : PalmRule S γ h₀) (hf₀ : PalmRule S γ f₀)
    (ha : spinRadius S a ≤ s) (hb : spinRadius S b ≤ D)
    (hd : d ≤ s) (hL : s ≤ l) (hl : l ≤ D) (hD : D ≤ W)
    (V : Set Site)
    (hp : ∀ v : S, l < spinRadius S v → v.val ∈ V →
      PairInputs S γ s M m N R j k a b v h₀ f₀ {z | spinRadius S z ≤ l}
        {z | l < spinRadius S z} ε)
    (hi : ∀ v : S, l < spinRadius S v → v.val ∈ V → pairInverse (markRef S γ v m) ≤ Z) :
    Price.localJ (spinGraph S) j a b h f (spinRadius S) W - apart (spinGraph S) j a b h f ∅ ≤
      pairTail γ a.val b.val l *
        (Price.localJ (spinGraph S) k a b h₀ f₀ (spinRadius S) d * Z + priceError B C ε s M m N R) +
      pairReject γ a.val b.val l V + routeError K l D W := by
  have hd' := route_error_palm (a := a) (b := b) (h := h) (f := f) g₁ g₂ g.lower hs g.upper hj hub hl hD (ha.trans hL) hb hh hf
  have he := g.between (j := j) (k := k) (a := a) (b := b) (h := h) (l := f)
    (h₀ := h₀) (l₀ := f₀) (T := {x | l < spinRadius S x}) (L := {x | spinRadius S x ≤ l}) hs hε hZ hj hub hk hh hf hh₀ hf₀ ha hd
    (fun _ hz => le_trans hz hL) {x : S | x.val ∈ V} hp hi
  have hp' := add_nonneg (mul_nonneg (Price.localJ_nonneg (spinGraph S) k a b h₀ f₀
    (spinRadius S) d hk hh₀.nonneg hf₀.nonneg) hZ) (g.price_nonneg hε)
  apply (extend_full (spinGraph S) j a b h f (spinRadius S) l D W ((ha.trans hL).trans hl) hD hj hh.nonneg hf.nonneg).trans
  exact add_le_add (he.trans (add_le_add
    (mul_le_mul_of_nonneg_right (pairTail_finite g.lower hs a.val b.val l S {z | l < spinRadius S z} (fun _ hz => hz)) hp')
    (pairReject_finite g.lower hs a.val b.val l V S {z | l < spinRadius S z} {z | z.val ∈ V}
      (fun _ hz => hz) (fun _ hz => hz)))) hd'

end
end IsingLattice
