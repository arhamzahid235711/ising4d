import Ising4D.formal.PricePin

/-!
# The four pin comparisons after earlier masks

All coupling changes and earlier erased vertices lie inside the
comparison cut about the actual root. A margin of two lattice steps
allows one step for the displaced centre and one for incident edges.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent Price Detector Charges Filter
open scoped Classical

variable {S : Finset Site} {γ ε : ℝ} {s m r P : ℕ} {a b v : S}
variable {k : bonds S → ℝ} {X : Set S}

structure RootMask (S : Finset Site) (γ : ℝ) (a : S) (k : bonds S → ℝ)
    (X : Set S) (r : ℕ) : Prop where
  near : spinRadius S a ≤ 1
  lower : ∀ e, 0 ≤ k e
  upper : ∀ e, k e ≤ γ
  free : ∀ e, ¬insideCut S a.val r e → k e = γ
  inside : X ⊆ hitRegion S a.val r
  alive : a ∉ X

theorem RootMask.full (S : Finset Site) (hγ : 0 ≤ γ) (a : S)
    (ha : spinRadius S a ≤ 1) (r : ℕ) :
    RootMask S γ a (fun _ => γ) ∅ r :=
  ⟨ha,fun _ => hγ,fun _ => le_rfl,fun _ _ => rfl,Set.empty_subset _,by simp⟩

theorem near_center (ha : spinRadius S a ≤ 1) (x : S) :
    radiusAt S a.val x ≤ 1 + spinRadius S x := by
  have h := maxRadius_triangle a.val 0 x.val
  rw [zero_sub,maxRadius_neg,sub_zero] at h
  exact h.trans (Nat.add_le_add_right ha _)

theorem RootMask.insert (q : RootMask S γ a k X r)
    (hs : s+2 ≤ r) (A : Set S) (ha : A ⊆ {x | spinRadius S x ≤ s}) (hx : a ∉ A) :
    RootMask S γ a (eraseSites (spinGraph S) A k) (X ∪ A) r := by
  have hr (x : S) (h : x ∈ A) : radiusAt S a.val x + 1 ≤ r := by
    have hu : spinRadius S x ≤ s := ha h
    have ht := near_center q.near x
    omega
  refine ⟨q.near,eraseSites_nonneg _ _ _ q.lower,?_,?_,?_,by simp [q.alive,hx]⟩
  · intro e
    by_cases h : incident (spinGraph S) A e
    · simpa [eraseSites,eraseBonds,replaceOn,h] using (q.lower e).trans (q.upper e)
    · simpa [eraseSites,eraseBonds,replaceOn,h] using q.upper e
  · intro e he
    have hi : ¬incident (spinGraph S) A e := by
      intro h
      apply he
      rcases h with h|h
      · exact (Nat.le_succ _).trans (hr _ h)
      exact (radiusAt_height S a.val e).1.trans (hr _ h)
    simp [eraseSites,eraseBonds,replaceOn,hi,q.free e he]
  · intro x h
    exact h.elim (fun he => q.inside he) (fun he => (Nat.le_succ _).trans (hr _ he))

theorem weight_union (h : S → ℝ) (A X : Set S) (a : S) :
    terminalWeight (terminalWeight h X a) A a = terminalWeight h (X ∪ A) a := by
  funext y
  simp only [terminalWeight,Set.mem_union]
  split_ifs <;> first | rfl | tauto

theorem mark_outside (h : P+m < radiusAt S a.val v)
    (e : bonds S) (he : ¬markWindow S v m e) : outsideCut S a.val P e := by
  let x := (spinGraph S).left e
  have hv := maxRadius_triangle a.val x.val v.val
  rw [maxRadius_symm v.val x.val] at hv
  have hx : radiusAt S v.val x ≤ m := not_lt.mp (fun h => he (Or.inl h))
  change P < radiusAt S a.val x
  unfold radiusAt at *
  omega


theorem PinAt.earlier (g : PinAt S γ a.val v.val r P ε)
    (q : RootMask S γ a k X r) (hs : s+2 ≤ r) (hr : r ≤ P)
    (hv : P+m < radiusAt S a.val v) :
    EarlierProduct S γ s m k a v (terminalWeight (palmWeight S γ) X a) ε := by
  have hvx : v ∉ X := fun h => not_le.mpr hv ((show radiusAt S a.val v ≤ r from
    q.inside h).trans (hr.trans (Nat.le_add_right P m)))
  have ht := @g a a v rfl rfl (by simp [radiusAt]) k X q.lower q.upper q.free q.inside q.alive hvx
  intro t hp F hf hF
  apply ht hp F _ hF
  intro n z n' z' hn hz
  apply hf n z n' z' _ (fun e he => hz e (mark_outside hv e he))
  intro e he
  have h : spinRadius S ((spinGraph S).left e) ≤ s := not_lt.mp (fun h => he (Or.inl h))
  exact hn e ((near_center q.near _).trans (by omega))

theorem PinAt.later (g : PinAt S γ b.val v.val r P ε)
    (q : RootMask S γ b k X r) (hs : s+2 ≤ r) (hr : r ≤ P)
    (hv : P+m < radiusAt S b.val v) :
    LaterProduct S γ s m k b v (terminalWeight (palmWeight S γ) X b) ε := by
  intro A ha hb _
  rw [weight_union]
  intro t hp F hf hF
  exact g.earlier (q.insert hs A ha hb) hs hr hv hp F
    (fun n z n' z' _ hz => hf n z n' z' (fun _ h => h.elim) hz) hF

theorem PinAt.reverse (g : PinAt S γ v.val a.val r P ε)
    (hγ : 0 ≤ γ) (hs : Summable (G γ)) (hm : m ≤ r)
    (hp : 0 < G γ (v.val-a.val)) :
    ReverseAt S γ a v m ε := by
  have ht := @g v v a rfl rfl (by simp [radiusAt]) (fun _ => γ) ∅ (fun _ => hγ)
    (fun _ => le_rfl) (fun _ _ => rfl) (Set.empty_subset _) (by simp) (by simp)
  have he : terminalWeight (palmWeight S γ) ∅ v = palmWeight S γ := by
    funext x
    simp [terminalWeight]
  rw [he,← neg_sub v.val a.val,G_neg hγ] at ht
  apply weighted_reverse hγ hs a v _ _ hp
  refine ⟨outsideCut S v.val P,?_⟩
  intro t ht' F hf hF
  apply ht ht' F _ hF
  intro n z n' z' hn hz
  exact hf n z n' z' (fun e h => hn e ((not_lt.mp (fun u => h (Or.inl u))).trans hm)) hz

end
end IsingLattice
