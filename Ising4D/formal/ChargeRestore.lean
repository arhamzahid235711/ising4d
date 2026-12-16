import Ising4D.formal.ChargeHeld
import Ising4D.formal.HeldGap
import Ising4D.formal.PriceGap
import Ising4D.formal.SpinAxial

/-!
# Restoring all holes beyond a box

The outer reduction may be dense. Its first affected left endpoint
has radius at least r when the holes are outside the closed r-box.
A root moved by one edge still uses the original terminal denominator.
The cost of that displacement is uniform for all β ≥ β₀ > 0.
-/

namespace IsingLattice.Charges
noncomputable section

open Finset Filter IsingCurrent CurrentSwitch ConnectedHit Detector Cylinder Depleted
open scoped Classical Topology

variable {S : Finset Site} {β γ u β₀ B C : ℝ} {x : Site} {F T : Set Site} {d r m M : ℕ}

def rootCost (β₀ : ℝ) : ℝ := ∑ z ∈ box 1, (G β₀ z)⁻¹

theorem near_pos (hβ : 0 < β) {a : Site} (ha : l1 a ≤ 1) : 0 < G β a := by
  by_cases hz : l1 a = 0
  · have he : a = 0 := by
      funext i
      have hi : (a i).natAbs ≤ l1 a := single_le_sum
        (f := fun j => (a j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
      change a i = 0
      omega
    rw [he,G_zero hβ.le]
    exact zero_lt_one
  rcases (l1_one a).mp (show l1 a = 1 by omega) with ⟨i,rfl|rfl⟩
  · exact G_step_pos hβ i
  rw [G_neg hβ.le]
  exact G_step_pos hβ i

theorem root_cost (h₀ : 0 < β₀) (hβ : β₀ ≤ β) {a : Site} (ha : l1 a ≤ 1) :
    (G β a)⁻¹ ≤ rootCost β₀ := by
  have hp := near_pos h₀ ha
  rw [← one_div]
  refine (one_div_le_one_div_of_le hp (G_mono h₀.le hβ a)).trans ?_
  · rw [one_div]
    exact single_le_sum (f := fun z => (G β₀ z)⁻¹)
      (fun _ _ => inv_nonneg.mpr (G_nonneg h₀.le _))
      (maxRadius_le.mp ((maxRadius_le_l1 a).trans ha))

theorem remote_eq (β : ℝ) (x : Site) : remote β x = fixedWeight β 0 x := by
  funext y
  by_cases hy : y = x <;> simp [remote,pointWeight,fixedWeight,hy]

theorem remote_amount (hβ : 0 ≤ β) (S : Finset Site) (hx : x ∈ S) (a : S) :
    (∑ y : S, remote β x y.val * correlation (spinGraph S) (fun _ => β) (pair a y)) ≤
      G β (x-a.val) / G β x := by
  let y : S := ⟨x,hx⟩
  rw [sum_eq_single y]
  · have hw : remote β x y.val = 1 / G β x := by simp [remote,pointWeight,y]
    rw [hw,one_div,inv_mul_eq_div]
    apply div_le_div_of_nonneg_right _ (G_nonneg hβ _)
    rw [palm_spin_pair]
    exact finiteCorr_pair_le _ hβ le_rfl _ _
  · intro z _ h
    have hh : z.val ≠ x := fun he => h (Subtype.ext he)
    simp [remote,pointWeight,hh]
  · simp

theorem masked_remote (h₀ : 0 < β₀) (hβ : β₀ ≤ β) (hu : u ∈ Set.Icc 0 β)
    (F : Set Site) (hx : x ∈ S) (a : S) (ha : l1 a.val ≤ 1) :
    amount (spinGraph S) (Modified.profile (varied β u F) S) (masked S F a (remote β x)) a ∅ ≤
      rootCost β₀ := by
  have hγ := h₀.trans_le hβ
  refine (masked_amount hγ.le hu F a _ (remote_nonneg hγ.le x)).trans
    ((remote_amount hγ.le S hx a).trans (le_trans ?_ (root_cost h₀ hβ ha)))
  have hp := near_pos hγ ha
  rw [← one_div,le_div_iff₀ hp,div_mul_eq_mul_div]
  have ht := G_chain hγ.le a.val x
  rw [mul_comm] at ht
  exact (div_le_div_of_nonneg_right ht (G_nonneg hγ.le _)).trans (div_self_le_one _)

theorem remote_at_zero (hβ : 0 ≤ β) (hx : x ∈ S) (p : S) (hp : p.val = 0) :
    amount (spinGraph S) (fun _ => β) (masked S ∅ p (remote β x)) p ∅ ≤ 1 := by
  have he : masked S ∅ p (remote β x) = fun y : S => remote β x y.val := by
    funext y
    simp [masked,terminalWeight,pullback]
  rw [he,amount,Ordered.row]
  simp only [remaining_empty]
  refine (remote_amount hβ S hx p).trans ?_
  rw [hp,sub_zero]
  exact div_self_le_one _

theorem varied_antitone (hβ : 0 ≤ β) (hu : 0 ≤ u) (ht : T ⊆ F) :
    varied β u F ≤ varied β u T := by
  intro e
  by_cases he : incident latticeGraph F e
  · have hz : varied β u F e = 0 := by simp [varied,eraseSites,eraseBonds,replaceOn,he]
    rw [hz]
    exact varied_nonneg hβ hu _ _
  have hn : ¬incident latticeGraph T e := fun h => he (h.imp (@ht _) (@ht _))
  simp [varied,eraseSites,eraseBonds,replaceOn,he,hn]

theorem inside_agree (β u : ℝ) (F : Set Site) (e : bonds S)
    (he : maxRadius e.val.1 < r) :
    varied β u F (label S e) = varied β u (F ∩ ↑(box r)) (label S e) := by
  have h2 : maxRadius e.val.2 ≤ maxRadius e.val.1 + 1 := (spinRadius_height S e).2
  have hl := maxRadius_le.mp he.le
  have hr := maxRadius_le.mp (show maxRadius e.val.2 ≤ r by omega)
  have hi : incident latticeGraph (F ∩ ↑(box r)) (label S e) ↔ incident latticeGraph F (label S e) := by
    change (e.val.1 ∈ F ∩ ↑(box r) ∨ e.val.2 ∈ F ∩ ↑(box r)) ↔ _
    simp [hl,hr,incident,latticeGraph,Cylinder.label]
  simp only [varied,eraseSites,eraseBonds,replaceOn,hi]

theorem view_inside (S : Finset Site) (hd : d ≤ m) (e : bonds S) (he : view S d e) :
    insideCut S 0 m e := by
  have hx : maxRadius e.val.1 ≤ d := not_lt.mp fun h => he (Or.inl h)
  simpa only [insideCut,radiusAt,sub_zero] using hx.trans hd

theorem restore_holes (g : GapScale γ B C d r) (hβ : 0 ≤ β) (hub : β ≤ γ)
    (hu : u ∈ Set.Icc 0 β) (S : Finset Site) (F : Set Site) :
    Price.Restore (spinGraph S) (Modified.profile (varied β u (F ∩ ↑(box r))) S)
      (Modified.profile (varied β u F) S) (view S d) (gapError B C d r) := by
  let O := fun e : bonds S => r ≤ maxRadius e.val.1
  refine g.restore S 0 _ _ _ O (Modified.profile_nonneg (varied_nonneg hβ hu.1 F) S)
    (fun e => varied_antitone hβ hu.1 Set.inter_subset_left (label S e))
    (fun _ => (varied_le hβ hu.2 _ _).trans hub)
    (fun e he => inside_agree β u F e (lt_of_not_ge he)) (Or.inl ⟨?_,?_⟩)
  · exact view_inside S le_rfl
  · intro e he
    simpa only [radiusAt,sub_zero] using he

theorem outer_agree (β u : ℝ) (F : Set Site) (hr : r+1 ≤ m)
    (e : bonds S) (he : m < maxRadius e.val.1) :
    varied β u (F ∩ ↑(box r)) (label S e) = β := by
  have h1 : maxRadius e.val.1 ≤ maxRadius e.val.2 + 1 := (spinRadius_height S e).1
  have hl : r < maxRadius e.val.1 := by omega
  have ht : r < maxRadius e.val.2 := by omega
  have hn : ¬incident latticeGraph (F ∩ ↑(box r)) (label S e) := by
    rintro (h|h)
    · exact (not_le.mpr hl) (maxRadius_le.mpr h.2)
    · exact (not_le.mpr ht) (maxRadius_le.mpr h.2)
  have hz : ¬incident latticeGraph {0} (label S e) := by
    rintro (h|h)
    · change e.val.1 = 0 at h
      simp [h] at hl
    · change e.val.2 = 0 at h
      simp [h] at ht
  simp [varied,eraseSites,eraseBonds,replaceOn,Price.incidentPath,hn,hz]

theorem varied_ends (hβ : 0 ≤ β) (hu : u ∈ Set.Icc 0 β) (S : Finset Site)
    (F : Set Site) (hr : r+1 ≤ m) (M : ℕ) :
    TwoEnds S 0 m M β (Modified.profile (varied β u (F ∩ ↑(box r))) S) (fun _ => β)
      (Modified.profile (varied β u (F ∩ ↑(box r))) S) (pullback S (F ∩ ↑(box r))) ∅ := by
  have hlo (e : bonds S) (he : m < radiusAt S 0 ((spinGraph S).left e)) :
      Modified.profile (varied β u (F ∩ ↑(box r))) S e = β :=
    outer_agree β u F hr e (by simpa only [radiusAt,sub_zero] using he)
  have hl (e : bonds S) : Modified.profile (varied β u (F ∩ ↑(box r))) S e ≤ β :=
    varied_le hβ hu.2 _ _
  refine ⟨⟨Modified.profile_nonneg (varied_nonneg hβ hu.1 _) S,le_rfl,hl,hl,le_rfl,
    fun _ _ => rfl,hlo,?_,Set.empty_subset _⟩,fun e he => hlo e (lt_of_not_ge he),fun _ _ => rfl⟩
  intro a ha
  change radiusAt S 0 a ≤ m
  rw [radiusAt,sub_zero]
  exact (maxRadius_le.mpr ha.2).trans (by omega)

end
end IsingLattice.Charges
