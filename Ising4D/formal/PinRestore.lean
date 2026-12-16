import Ising4D.formal.PinIncident

/-!
# Restoring all exterior holes before changing a pin

This comparison holds for each fixed field of holes and incident
strength. No random-domain law appears after restoration. The original
masked mass multiplies the partition error, so the proof also applies
when one of the original rows vanishes.
-/

namespace IsingLattice.Charges
noncomputable section
open IsingCurrent Price ConnectedHit Detector
open scoped Classical

variable {S : Finset Site} {β β₀ γ u B C ε : ℝ} {r d m M : ℕ} {z x a : S}

def cutHoles (z : S) (F : Set S) (r : ℕ) := F ∩ hitRegion S z.val r

theorem cutHoles_inside (z : S) (F : Set S) (hr : r ≤ m) :
    cutHoles z F r ⊆ hitRegion S z.val m :=
  fun _ h => (show radiusAt S z.val _ ≤ r from h.2).trans hr

theorem incidentStrength_free (β u : ℝ) (z : S) (F : Set S) (hr : r+1 ≤ m)
    (e : bonds S) (he : ¬insideCut S z.val m e) :
    incidentStrength β u z (cutHoles z F r) e = β := by
  have hl : m < radiusAt S z.val ((spinGraph S).left e) := lt_of_not_ge he
  have h := (radiusAt_height S z.val e).1
  have h1 : r < radiusAt S z.val ((spinGraph S).left e) := by omega
  have h2 : r < radiusAt S z.val ((spinGraph S).right e) := by omega
  have ht : ¬incident (spinGraph S) (cutHoles z F r) e := by
    rintro (h|h)
    · exact (not_le.mpr h1) h.2
    · exact (not_le.mpr h2) h.2
  have hz : ¬incident (spinGraph S) {z} e := by
    simp only [incident,Set.mem_singleton_iff]
    rintro (h|h)
    · rw [h] at h1
      simp [radiusAt] at h1
    · rw [h] at h2
      simp [radiusAt] at h2
  simp [incidentStrength,eraseSites,eraseBonds,replaceOn,ht,incidentPath,hz]

theorem incidentStrength_mono (hβ : 0 ≤ β) (hu : 0 ≤ u)
    (z : S) {F T : Set S} (ht : T ⊆ F) :
    incidentStrength β u z F ≤ incidentStrength β u z T := by
  intro e
  by_cases he : incident (spinGraph S) F e
  · have hz : incidentStrength β u z F e = 0 := by
      simp [incidentStrength,eraseSites,eraseBonds,replaceOn,he]
    rw [hz]
    exact incidentStrength_nonneg hβ hu z T e
  have hn : ¬incident (spinGraph S) T e := fun h => he (h.imp (@ht _) (@ht _))
  simp [incidentStrength,eraseSites,eraseBonds,replaceOn,he,hn]

theorem incidentStrength_agree (β u : ℝ) (z : S) (F : Set S) (e : bonds S)
    (he : radiusAt S z.val ((spinGraph S).left e) < r) :
    incidentStrength β u z F e = incidentStrength β u z (cutHoles z F r) e := by
  have hl : (spinGraph S).left e ∈ hitRegion S z.val r := he.le
  have hr : (spinGraph S).right e ∈ hitRegion S z.val r :=
    (radiusAt_height S z.val e).2.trans (Nat.succ_le_of_lt he)
  have ht : incident (spinGraph S) (cutHoles z F r) e ↔ incident (spinGraph S) F e := by
    simp [incident,cutHoles,hl,hr]
  simp only [incidentStrength,eraseSites,eraseBonds,replaceOn,ht]

theorem incidentStrength_restore (g : GapScale γ B C d r)
    (hβ : 0 ≤ β) (hub : β ≤ γ) (hu : u ∈ Set.Icc 0 β) (z : S) (F : Set S) :
    Restore (spinGraph S) (incidentStrength β u z (cutHoles z F r)) (incidentStrength β u z F)
      (insideCut S z.val d) (gapError B C d r) :=
  g.restore S z.val _ _ _ (fun e => r ≤ radiusAt S z.val ((spinGraph S).left e))
    (incidentStrength_nonneg hβ hu.1 z F) (incidentStrength_mono hβ hu.1 z Set.inter_subset_left)
    (fun e => (incidentStrength_le hβ hu.2 z _ e).trans hub)
    (fun e he => incidentStrength_agree β u z F e (lt_of_not_ge he))
    (Or.inl ⟨fun _ he => he,fun _ he => he⟩)

def moveError (β₀ B C ε : ℝ) (d r : ℕ) := gapError B C d r * rootCost β₀ + ε

theorem moveError_nonneg (g : GapScale γ B C d r) (h₀ : 0 < β₀) (he : 0 ≤ ε) :
    0 ≤ moveError β₀ B C ε d r := by
  have hgap := (incidentStrength_restore (S := {0}) g g.top_nonneg le_rfl
    (Set.left_mem_Icc.mpr g.top_nonneg) ⟨0,by simp⟩ ∅).price_nonneg
  have hc : 0 ≤ rootCost β₀ := Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (G_nonneg h₀.le _)
  exact add_nonneg (mul_nonneg hgap hc) he

theorem pin_restore (g : GapScale γ B C d r) (h₀ : 0 < β₀) (hb : β₀ ≤ β)
    (hbg : β ≤ γ) (hs : Summable (G β)) (he : 0 ≤ ε)
    (hr : r+1 ≤ m) (hp : PinAt S β z.val x.val m M ε)
    (hu : u ∈ Set.Icc 0 β) (F : Set S) (ha : l1 (a.val-z.val) ≤ 1) :
    Held (spinGraph S) (incidentStrength β u z F) (incidentStrength β u z (cutHoles z F r)) a
      (terminalWeight (atPin β z x) F a) (terminalWeight (palmWeight S β) (cutHoles z F r) a)
      (insideCut S z.val d) (moveError β₀ B C ε d r) := by
  have hβ := h₀.le.trans hb
  have hn := atPin_nonneg hβ z x
  have ht : radiusAt S z.val a ≤ m := (maxRadius_le_l1 _).trans (ha.trans (by omega))
  have hnear := pin_amount_near h₀ hb (incidentStrength_nonneg hβ hu.1 z F)
    (incidentStrength_le hβ hu.2 z F) z x a ha _ (mask_le hn F a)
  intro t hpos f ho hf
  refine Held.trans (Held.restore (incidentStrength_restore g hβ hbg hu z F)
    (terminalWeight_nonneg hn F a) (show terminalWeight (atPin β z x) F a ≤
      terminalWeight (atPin β z x) (cutHoles z F r) a from
        fun y => terminalWeight_antitone hn a y Set.inter_subset_left) hnear)
    (Held.restrict (pin_held hβ hs he hp (incidentStrength_nonneg hβ hu.1 z _)
      (incidentStrength_le hβ hu.2 z _) (incidentStrength_free β u z F hr)
      ht (cutHoles_inside z F (by omega))) ?_) hpos f ho hf
  exact fun e h => (show radiusAt S z.val ((spinGraph S).left e) ≤ d from h).trans
    (g.lt.le.trans (by omega))

end
end IsingLattice.Charges
