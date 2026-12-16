import Ising4D.formal.PriceMask

/-!
# All pin inputs on a finite retained set

The positions and threshold are fixed before the volume is enlarged.
The deterministic comparison does not depend on the later choice of
any of the inner masks.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent Price Charges Filter
open scoped Classical

variable {S : Finset Site} {γ ε ξ : ℝ} {s m r P p l N A : ℕ} {a b v : S} {e : Site}

structure LegAt (S : Finset Site) (γ : ℝ) (a v : S) (r P m : ℕ) (ε : ℝ) : Prop where
  far : P+m < radiusAt S a.val v
  forward : PinAt S γ a.val v.val r P ε
  reverse : ReverseAt S γ a v m ε

theorem PinFamily.leg (g : PinFamily γ r P ε ξ)
    (hγ : 0 ≤ γ) (hs : Summable (G γ)) (hx : 0 < ξ)
    (hm : m ≤ r) (hp : P+m ≤ p) (o y : Site) (hy : eligible γ ξ p A (y-o)) :
    ∀ᶠ S : Finset Site in atTop,
      ∀ a v : S, a.val = o → v.val = y → LegAt S γ a v r P m ε := by
  have hd : p < maxRadius (y-o) := lt_of_not_ge fun h => (Finset.mem_sdiff.mp hy.1).2
    (maxRadius_le.mp h)
  have hf : P ≤ maxRadius (y-o) := by omega
  have hf' : P ≤ maxRadius (o-y) := by rwa [maxRadius_symm]
  have ht := g o y hf hy.2
  have hu := g y o hf' ((adequate_turn hγ y).mp hy.2)
  have hh : 0 < G γ (y-o) := pos_of_mul_pos_left (hx.trans_le hy.2) (sq_nonneg _)
  filter_upwards [ht,hu] with S h k a v ha hv
  subst o
  subst y
  exact ⟨(lt_of_le_of_lt hp hd),h,k.reverse hγ hs hm hh⟩

theorem PinFamily.legs (g : PinFamily γ r P ε ξ)
    (hγ : 0 ≤ γ) (hs : Summable (G γ)) (hx : 0 < ξ)
    (hm : m ≤ r) (hp : P+m ≤ p) (he : maxRadius e + p ≤ l) (N A : ℕ) :
    ∀ᶠ S : Finset Site in atTop, ∀ a b : S, a.val = 0 → b.val = e →
      ∀ v : S, v.val ∈ priceSet γ ξ e l N A →
        LegAt S γ a v r P m ε ∧ LegAt S γ b v r P m ε := by
  have hh : ∀ᶠ S : Finset Site in atTop, ∀ y ∈ priceSet γ ξ e l N A,
      (∀ a v : S, a.val = 0 → v.val = y → LegAt S γ a v r P m ε) ∧
      (∀ b v : S, b.val = e → v.val = y → LegAt S γ b v r P m ε) := by
    refine (eventually_all_finset _).mpr fun y hy => ?_
    obtain ⟨h₁,h₂⟩ := priceSet_eligible hy he
    exact (g.leg hγ hs hx hm hp 0 y (by rw [sub_zero]; exact h₁)).and
      (g.leg hγ hs hx hm hp e y h₂)
  filter_upwards [hh] with S h a b ha hb v hv
  obtain ⟨h₁,h₂⟩ := h v.val hv
  exact ⟨h₁ a v ha rfl,h₂ b v hb rfl⟩

theorem PinFamily.q_products (g : PinFamily γ r P ε ξ)
    (hγ : 0 ≤ γ) (hs : Summable (G γ)) (hx : 0 < ξ) (he : l1 e = 1)
    (hm : m ≤ r) (hn : s+2 ≤ r) (hr : r ≤ P) (hp : P+m ≤ p)
    (hl : 1 + p ≤ l) (N A : ℕ) :
    QProductsAt γ e s m l (priceSet γ ξ e l N A) ε := by
  have he' := (maxRadius_le_l1 e).trans he.le
  have hd := (Nat.add_le_add_right he' p).trans hl
  filter_upwards [g.legs hγ hs hx hm hp hd N A] with S h a b ha hb v _ hv
  obtain ⟨h₁,h₂⟩ := h a b ha hb v hv
  have qa := RootMask.full S hγ a (by simp [spinRadius,ha]) r
  have qb := RootMask.full S hγ b (by simpa [spinRadius,hb] using he') r
  have h0 (z : S) : terminalWeight (palmWeight S γ) ∅ z = palmWeight S γ := by
    funext x
    simp [terminalWeight]
  refine ⟨?_,?_,h₁.reverse,h₂.reverse⟩
  · intro t ht F hf hF
    have hq := h₁.forward.earlier qa hn hr h₁.far ht F hf hF
    rw [h0] at hq
    exact hq
  · have hq : LaterProduct S γ s m (fun _ => γ) b v (terminalWeight (palmWeight S γ) ∅ b) ε :=
      h₂.forward.later qb hn hr h₂.far
    rwa [h0] at hq

end
end IsingLattice
