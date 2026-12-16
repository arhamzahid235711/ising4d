import Ising4D.formal.RemoteSum
import Ising4D.formal.ChargeRestore

/-!
# A common set of good marks for all incident bonds

The two prices at an incident bond can be compared to one radial spin
sum. A loss bounded by a fixed constant handles each translation by one
step. This also gives a simultaneous eligibility test for all roots.
-/

namespace IsingLattice.Narrow
noncomputable section

open IsingCurrent Price Charges Finset Filter
open scoped Classical

variable {β γ K ξ ε : ℝ} {a v : Site} {s m r P l A : ℕ}

structure RootBound (γ K : ℝ) : Prop where
  temp : 0 < γ
  one : 1 ≤ K
  ratio : ∀ a, l1 a ≤ 1 → (G γ a)⁻¹ ≤ K

theorem root_bound (hβ : 0 < β) (hub : β ≤ γ) : RootBound γ (rootCost β) := by
  have h := root_cost hβ hub (a:=0) (by simp [l1])
  rw [G_zero (hβ.le.trans hub),inv_one] at h
  exact ⟨hβ.trans_le hub,h,fun _ => root_cost hβ hub⟩

theorem RootBound.pos (h : RootBound γ K) : 0 < K := zero_lt_one.trans_le h.one

theorem RootBound.upper (h : RootBound γ K) (ha : l1 a ≤ 1) (v : Site) :
    G γ (v-a) ≤ K * G γ v := by
  have ht := G_chain h.temp.le a v
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.ratio a ha) (G_nonneg h.temp.le v))
  rwa [le_inv_mul_iff₀ (near_pos h.temp ha)]

theorem RootBound.lower (h : RootBound γ K) (ha : l1 a ≤ 1) (v : Site) :
    G γ v ≤ K * G γ (v-a) := by
  have ht := G_chain h.temp.le (-a) (v-a)
  rw [G_neg h.temp.le,sub_neg_eq_add,sub_add_cancel] at ht
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.ratio a ha) (G_nonneg h.temp.le _))
  rwa [le_inv_mul_iff₀ (near_pos h.temp ha)]

theorem RootBound.eligible (h : RootBound γ K) (ha : l1 a ≤ 1)
    (hl : l+1 < maxRadius v) (hA : maxRadius v ≤ A)
    (hv : adequate γ (4*K*ξ) v) :
    Charges.eligible γ ξ l (A+1) (v-a) := by
  have hx := (maxRadius_le_l1 a).trans ha
  have h₁ := maxRadius_add_le (v-a) a
  have h₂ := maxRadius_add_le v (-a)
  rw [sub_add_cancel] at h₁
  rw [← sub_eq_add_neg,maxRadius_neg] at h₂
  refine ⟨mem_sdiff.mpr ⟨maxRadius_le.mp (by omega),fun h => ?_⟩,?_⟩
  · have ht := maxRadius_le.mpr h
    omega
  have hr : (1+(maxRadius v:ℝ))^2 ≤ (2*(1+(maxRadius (v-a):ℝ)))^2 := by
    gcongr
    have he : (maxRadius v:ℝ) ≤ (maxRadius (v-a):ℝ)+1 := by exact_mod_cast (show
        maxRadius v ≤ maxRadius (v-a)+1 by omega)
    linarith [Nat.cast_nonneg (α:=ℝ) (maxRadius (v-a))]
  apply le_of_mul_le_mul_left _ (show 0 < 4*K from mul_pos (by norm_num) h.pos)
  exact hv.trans ((mul_le_mul (h.lower ha v) hr (by positivity)
    (mul_nonneg h.pos.le (G_nonneg h.temp.le _))).trans_eq (by ring))

theorem RootBound.pins (h : RootBound γ K) (g : PinFamily γ r P ε ξ)
    (hs : Summable (G γ)) (hx : 0 < ξ)
    (hm : m ≤ r) (hp : P+m ≤ l) (A : ℕ) :
    ∀ᶠ S : Finset Site in atTop, ∀ a v : S, l1 a.val ≤ 1 →
      l+1 < spinRadius S v → spinRadius S v ≤ A → adequate γ (4*K*ξ) v.val →
      LegAt S γ a v r P m ε := by
  have hh : ∀ᶠ S : Finset Site in atTop, ∀ x ∈ box 1, ∀ y ∈ box A,
      l1 x ≤ 1 → l+1 < maxRadius y → adequate γ (4*K*ξ) y →
      ∀ a v : S, a.val = x → v.val = y → LegAt S γ a v r P m ε := by
    refine (eventually_all_finset _).mpr fun x _ => (eventually_all_finset _).mpr fun y hy => ?_
    by_cases ht : l1 x ≤ 1 ∧ l+1 < maxRadius y ∧ adequate γ (4*K*ξ) y
    · have he := h.eligible ht.1 ht.2.1 (maxRadius_le.mpr hy) ht.2.2
      exact (g.leg h.temp.le hs hx hm hp x y he).mono fun _ h' _ _ _ => h'
    exact Eventually.of_forall fun _ ha hb hc => (ht ⟨ha,hb,hc⟩).elim
  filter_upwards [hh] with S hS a v ha hl hA hv
  exact hS _ (maxRadius_le.mp ((maxRadius_le_l1 _).trans ha)) _
    (maxRadius_le.mp hA) ha hl hv a v rfl rfl

theorem RootBound.pair (h : RootBound γ K) {b : Site} (ha : l1 a ≤ 1) (hb : l1 b ≤ 1)
    (v : Site) : pairLeg γ a b v ≤ K^2 * G γ v ^ 2 := by
  rw [← mul_pow,sq]
  exact mul_le_mul (h.upper ha v) (h.upper hb v) (G_nonneg h.temp.le _)
    (mul_nonneg h.pos.le (G_nonneg h.temp.le _))

end
end IsingLattice.Narrow
