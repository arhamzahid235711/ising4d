import Ising4D.formal.PriceWindow

/-!
# Relative upper bounds at a weighted mark

The remaining comparison hypotheses are products of single currents.
The first compares a two-point arm jointly at the two ends. The second
requires only its exterior test, uniformly over earlier erasures. Both
use a separate reversed comparison on the full graph.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent CurrentSwitch Finset Price Detector ConnectedHit
open scoped Classical

variable {S : Finset Site} {β γ B C ε : ℝ} {s M m N R : ℕ}
variable {j k : bonds S → ℝ} {a b v : S} {h h₀ l l₀ : S → ℝ}

def firstBound (B C ε : ℝ) (s M m N R : ℕ) : ℝ :=
  ε + ε + (gapError B C s M + gapError B C m N) +
    (2 * exchangeBound B C s M R + (ε + gapError B C m N))

def laterBound (B C ε : ℝ) (m N : ℕ) : ℝ :=
  ε + ε + gapError B C m N + (ε + gapError B C m N)

def markRef (S : Finset Site) (γ : ℝ) (v : S) (m : ℕ) : Set S → ℝ :=
  remote (spinGraph S) (fun _ => γ) v (palmWeight S γ) (palmWeight S γ) (markWindow S v m)

def markLaw (S : Finset Site) (j : bonds S → ℝ) (a v : S) (h : S → ℝ)
    (s m : ℕ) : View S → ℝ :=
  markedLaw (spinGraph S) j a v h (above (spinGraph S) (spinRadius S) s) (markWindow S v m)

/-- Two-point kernel pinned at v, using its original full denominator. -/
def markWeight (S : Finset Site) (γ : ℝ) (a v : S) : S → ℝ :=
  pin v (G γ (v.val - a.val))

def EarlierProduct (S : Finset Site) (γ : ℝ) (s m : ℕ)
    (k : bonds S → ℝ) (a v : S) (h₀ : S → ℝ) (ε : ℝ) : Prop :=
  ProductGap (spinGraph S) k k (fun _ => γ) a a
    (markWeight S γ a v) h₀ (markWeight S γ a v)
    (fun e => ¬above (spinGraph S) (spinRadius S) s e) (fun e => ¬markWindow S v m e) ε

def LaterProduct (S : Finset Site) (γ : ℝ) (s m : ℕ)
    (k : bonds S → ℝ) (b v : S) (l₀ : S → ℝ) (ε : ℝ) : Prop :=
  ∀ A : Set S, A ⊆ {x | spinRadius S x ≤ s} → b ∉ A → v ∉ A →
    ProductGap (spinGraph S) (eraseSites (spinGraph S) A k)
      (eraseSites (spinGraph S) A k) (fun _ => γ) b b
      (markWeight S γ b v) (terminalWeight l₀ A b) (markWeight S γ b v)
      (fun _ => False) (fun e => ¬markWindow S v m e) ε

theorem MarkScale.first (g : MarkScale β γ B C s M m N R) (hs : Summable (G γ))
    (q : MarkSite S γ M N R j k v) (hε : 0 ≤ ε)
    (hh : ∀ x, 0 ≤ h x) (hle : h ≤ palmWeight S γ)
    (hh₀ : ∀ x, 0 ≤ h₀ x) (h₀le : h₀ ≤ palmWeight S γ)
    (z : Reversed (spinGraph S) (fun _ => γ) a v (palmWeight S γ)
      (markWindow S v m) (G γ (v.val-a.val)) ε)
    (hp : EarlierProduct S γ s m k a v h₀ ε) :
    First (markLaw S j a v h s m)
      (earlier (spinGraph S) k a h₀ (above (spinGraph S) (spinRadius S) s))
      (markRef S γ v m) (G γ (v.val-a.val)) (firstBound B C ε s M m N R) := by
  have hu := weighted_outgoing g.lower hs v h hh hle (markWindow S v m) ε
  have ha := weight_cap_palm g.lower hs k q.k_nonneg q.upper a h₀ h₀le
  have he := g.exchange hs j k q.lower q.le q.upper q.common v q.far h hh hle
  have he' := first_of_products z hu hε hh₀ ha (q.first_restore g) (q.outer_restore g)
    hp (fun x => spinRadius S x ≤ s) (fun x => M ≤ spinRadius S x)
    (fun e he _ => q.common e (lt_of_not_ge he).le)
    (fun _ he => Or.inl (not_lt.mp (fun h => he (Or.inl h))))
    (fun e he => Or.inl (g.visible v q.far e he))
    (le_trans (show M ≤ R by have := g.distant; omega) q.far)
    g.exchange_nonneg (he.trans_eq (one_mul _).symm)
  rw [mul_one] at he'
  exact he'

theorem MarkScale.second (g : MarkScale β γ B C s M m N R) (hs : Summable (G γ))
    (q : MarkSite S γ M N R j k v) (hε : 0 ≤ ε)
    (hl : ∀ x, 0 ≤ l x) (hle : l ≤ palmWeight S γ)
    (hl₀ : ∀ x, 0 ≤ l₀ x) (hl₀le : l₀ ≤ palmWeight S γ)
    (z : Reversed (spinGraph S) (fun _ => γ) b v (palmWeight S γ)
      (markWindow S v m) (G γ (v.val-b.val)) ε)
    (hp : LaterProduct S γ s m k b v l₀ ε)
    (L : Set S) (ha : spinRadius S a ≤ s) (hL : {x | spinRadius S x ≤ s} ⊆ L)
    (hd : ∀ x ∈ L, N < radiusAt S v.val x) :
    Second (markLaw S j a v h s m)
      (laterLaw (spinGraph S) j b v l (above (spinGraph S) (spinRadius S) s) (markWindow S v m) L)
      (amount (spinGraph S) k l₀ b) (markRef S γ v m) (G γ (v.val-b.val)) (laterBound B C ε m N) := by
  have hu := weighted_outgoing g.lower hs v l hl hle (markWindow S v m) ε
  have hb := weight_cap_palm g.lower hs k q.k_nonneg q.upper b l₀ hl₀le
  have hδ := g.displaced.error_nonneg
  have he := second_of_products (h := h) z hu hε q.lower q.k_nonneg hl₀ hb
    (spinRadius S) s L ha hL hδ hδ
    (fun D hD => (q.later_restore g D D Set.Subset.rfl (fun x hx => hd x (hD hx))).2)
    (fun D hD A hA _ => (q.later_restore g A D hA (fun x hx => hd x (hD hx))).1) hp
  rw [mul_one] at he
  exact he

theorem weighted_legs (hγ : 0 ≤ γ) (hs : Summable (G γ)) (j : bonds S → ℝ)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ γ)
    (a v : S) (h : S → ℝ) (hle : h ≤ palmWeight S γ) :
    legs (spinGraph S) j a v h ≤ G γ (v.val-a.val) :=
  (mul_le_of_le_one_right (correlation_nonneg _ _ _ hj)
    (weight_cap_palm hγ hs j hj hub v h hle)).trans (spin_corr_le S j γ hj hγ hub a v)

end
end IsingLattice
