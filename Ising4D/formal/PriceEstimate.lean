import Ising4D.formal.PriceRetained

/-!
# Pointwise weighted prices after restoring every deleted graph

The displayed relative error is uniform in the retained mark and
the full first observation. The remaining analytical estimates concern
the two-point products, the single inverse moment, and for the ordered
loss a one-row comparison on deterministic earlier erasures.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent Price Detector ConnectedHit Finset CurrentSwitch
open scoped Classical

variable {S : Finset Site} {β γ B C ε δ : ℝ} {s M m N R d : ℕ}
variable {j k : bonds S → ℝ} {a b v : S} {h h₀ l l₀ : S → ℝ} {L T : Set S}

theorem MarkScale.first_nonneg (g : MarkScale β γ B C s M m N R) (hε : 0 ≤ ε) :
    0 ≤ firstBound B C ε s M m N R :=
  add_nonneg (add_nonneg (add_nonneg hε hε)
    (add_nonneg g.origin.error_nonneg g.displaced.error_nonneg))
    (add_nonneg (mul_nonneg zero_le_two g.exchange_nonneg)
      (add_nonneg hε g.displaced.error_nonneg))

theorem MarkScale.later_nonneg (g : MarkScale β γ B C s M m N R) (hε : 0 ≤ ε) :
    0 ≤ laterBound B C ε m N :=
  add_nonneg (add_nonneg (add_nonneg hε hε) g.displaced.error_nonneg)
    (add_nonneg hε g.displaced.error_nonneg)

/-- Terminal data can include any further site masks. -/
structure PalmRule (S : Finset Site) (γ : ℝ) (h : S → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ h x
  le : h ≤ palmWeight S γ

theorem PalmRule.full (S : Finset Site) (hγ : 0 ≤ γ) (hs : Summable (G γ)) :
    PalmRule S γ (palmWeight S γ) :=
  ⟨weight_nonneg_palm hγ hs,le_rfl⟩

theorem PalmRule.mask (z : PalmRule S γ h) (X : Set S) (a : S) :
    PalmRule S γ (terminalWeight h X a) := by
  refine ⟨terminalWeight_nonneg z.nonneg _ _,fun x => ?_⟩
  apply le_trans _ (z.le x)
  unfold terminalWeight
  split
  · exact z.nonneg _
  · exact le_rfl

def ReadsMark (S : Finset Site) (v : S) (m : ℕ) (T : Set S) : Prop :=
  ∀ x, radiusAt S v.val x ≤ m → x ∈ T

theorem ReadsMark.mem (r : ReadsMark S v m T) : v ∈ T :=
  r v (by simp [radiusAt])

theorem ReadsMark.edges (r : ReadsMark S v m T) :
    ∀ e, incident (spinGraph S) Tᶜ e → markWindow S v m e := by
  intro e he
  exact he.imp (fun h => lt_of_not_ge fun h' => h (r _ h')) (fun h => lt_of_not_ge fun h' => h (r _ h'))

abbrev ReverseAt (S : Finset Site) (γ : ℝ) (a v : S) (m : ℕ) (ε : ℝ) : Prop :=
  Reversed (spinGraph S) (fun _ => γ) a v (palmWeight S γ)
    (markWindow S v m) (G γ (v.val-a.val)) ε

structure PairInputs (S : Finset Site) (γ : ℝ) (s M m N R : ℕ)
    (j k : bonds S → ℝ) (a b v : S) (h₀ l₀ : S → ℝ) (L T : Set S) (ε : ℝ) : Prop where
  site : MarkSite S γ M N R j k v
  earlier : EarlierProduct S γ s m k a v h₀ ε
  later : LaterProduct S γ s m k b v l₀ ε
  left : ReverseAt S γ a v m ε
  right : ReverseAt S γ b v m ε
  clear : ∀ x ∈ L, N < radiusAt S v.val x
  reads : ReadsMark S v m T

def priceError (B C ε : ℝ) (s M m N R : ℕ) : ℝ :=
  firstBound B C ε s M m N R + laterBound B C ε m N

theorem MarkScale.pair (g : MarkScale β γ B C s M m N R)
    (hs : Summable (G γ)) (hε : 0 ≤ ε)
    (hh : PalmRule S γ h) (hl : PalmRule S γ l) (hh₀ : PalmRule S γ h₀) (hl₀ : PalmRule S γ l₀)
    (ha : spinRadius S a ≤ s) (hd : d ≤ s) (hL : {x | spinRadius S x ≤ s} ⊆ L)
    (w : PairInputs S γ s M m N R j k a b v h₀ l₀ L T ε) :
    pairAt (spinGraph S) j a b h l L T v ≤
      G γ (v.val-a.val) * G γ (v.val-b.val) *
        (localJ (spinGraph S) k a b h₀ l₀ (spinRadius S) d *
          pairInverse (markRef S γ v m) + priceError B C ε s M m N R) := by
  have hA := g.first hs w.site hε hh.nonneg hh.le hh₀.nonneg hh₀.le w.left w.earlier
  have hB := g.second (h := h) hs w.site hε hl.nonneg hl.le hl₀.nonneg hl₀.le
    w.right w.later L ha hL w.clear
  have hw := weight_nonneg_palm (S := S) g.lower hs
  exact retained_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w.reads.mem w.reads.edges hd
    w.site.lower hh.nonneg hl.nonneg w.site.k_nonneg hh₀.nonneg hl₀.nonneg
    (weight_cap_palm g.lower hs k w.site.k_nonneg w.site.upper b l₀ hl₀.le)
    (weighted_legs g.lower hs j w.site.lower w.site.j_bound a v h hh.le)
    (G_nonneg g.lower _) (g.later_nonneg hε)
    (remote_nonneg _ _ _ _ _ _ (fun _ => g.lower) hw hw)
    (remote_unit _ _ _ _ _ (fun _ => g.lower) hw (palm_row_le S g.lower hs v)) hA hB

theorem MarkScale.side (g : MarkScale β γ B C s M m N R)
    (hs : Summable (G γ)) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hh : PalmRule S γ h) (hl : PalmRule S γ l) (hh₀ : PalmRule S γ h₀) (hl₀ : PalmRule S γ l₀)
    (ha : spinRadius S a ≤ s) (hd : d ≤ s)
    (q : MarkSite S γ M N R j k v) (z : ReverseAt S γ a v m ε)
    (hp : EarlierProduct S γ s m k a v h₀ ε)
    (P Q : Set S) (hv : v ∈ Q) (hQ : Q ⊆ P)
    (he : ∀ A : Set S, A ⊆ {x | spinRadius S x ≤ s} →
      amount (spinGraph S) j l b A ≤ amount (spinGraph S) k l₀ b A + δ) :
    sideAt (spinGraph S) j a b h l P v ≤
      G γ (v.val-a.val) * (localJ (spinGraph S) k a b h₀ l₀ (spinRadius S) d *
        singleInverse (markRef S γ v m) Q + (firstBound B C ε s M m N R + δ)) := by
  have hA := g.first hs q hε hh.nonneg hh.le hh₀.nonneg hh₀.le z hp
  have hw := weight_nonneg_palm (S := S) g.lower hs
  exact retained_side _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv hQ ha hd
    q.lower hh.nonneg hl.nonneg q.k_nonneg hh₀.nonneg hl₀.nonneg
    (weight_cap_palm g.lower hs k q.k_nonneg q.upper b l₀ hl₀.le)
    (weighted_legs g.lower hs j q.lower q.j_bound a v h hh.le) hδ
    (remote_nonneg _ _ _ _ _ _ (fun _ => g.lower) hw hw) hA he

end
end IsingLattice
