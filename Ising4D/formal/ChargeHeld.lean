import Ising4D.formal.Held
import Ising4D.formal.ChargeIntegral

/-!
# From a pair of one-arm estimates to the upper price

Keep the full terminal denominator G(x) in the remote row. The
comparison first acts on that row with the other weighted current
integrated into the test. It then acts on the weighted row. The
weighted measures on either graph have mass at most one.
-/

namespace IsingLattice.Charges
noncomputable section

open Finset Filter IsingCurrent CurrentSwitch ConnectedHit Detector Cylinder Depleted
open scoped Classical Topology

variable {S : Finset Site} {β u δ ε : ℝ} {x : Site} {F T : Set Site} {d : ℕ}

def remote (β : ℝ) (x y : Site) : ℝ := pointWeight x y / G β x

def masked (S : Finset Site) (F : Set Site) (a : S) (h : Site → ℝ) : S → ℝ :=
  terminalWeight (fun v => h v.val) (pullback S F) a

def view (S : Finset Site) (d : ℕ) : bonds S → Prop :=
  fun e => ¬above (spinGraph S) (spinRadius S) d e

def heldRow (β u : ℝ) (S : Finset Site) (F T : Set Site) (d : ℕ)
    (a : S) (h : Site → ℝ) (δ : ℝ) : Prop :=
  Price.Held (spinGraph S) (Modified.profile (varied β u F) S)
    (Modified.profile (varied β u T) S) a (masked S F a h) (masked S T a (star β)) (view S d) δ

def Trial (β u : ℝ) (S : Finset Site) (F T : Set Site) (d : ℕ)
    (x : Site) (δ ε : ℝ) : Prop :=
  ∀ a : S, l1 a.val ≤ 1 →
    heldRow β u S F T d a (remote β x) δ ∧ heldRow β u S F T d a (star β) ε

theorem remote_nonneg (hβ : 0 ≤ β) (x y : Site) : 0 ≤ remote β x y := by
  unfold remote pointWeight
  exact div_nonneg (by split <;> simp) (G_nonneg hβ _)

theorem remote_bound (hβ : 0 ≤ β) (x y : Site) : |remote β x y| ≤ 1 / G β x := by
  rw [abs_of_nonneg (remote_nonneg hβ x y)]
  exact div_le_div_of_nonneg_right (by unfold pointWeight; split <;> simp) (G_nonneg hβ _)

theorem masked_amount (hβ : 0 ≤ β) (hu : u ∈ Set.Icc 0 β) (F : Set Site) (a : S)
    (h : Site → ℝ) (hh : ∀ x, 0 ≤ h x) :
    amount (spinGraph S) (Modified.profile (varied β u F) S) (masked S F a h) a ∅ ≤
      ∑ y : S, h y.val * correlation (spinGraph S) (fun _ => β) (pair a y) := by
  have hn := Modified.profile_nonneg (varied_nonneg hβ hu.1 F) S
  have hl : Modified.profile (varied β u F) S ≤ (fun _ => β) := fun _ => varied_le hβ hu.2 F _
  refine sum_le_sum fun y _ => ?_
  rw [remaining_empty]
  apply mul_le_mul _ (correlation_mono_strengths _ _ _ _ hn hl) (correlation_nonneg _ _ _ hn) (hh _)
  unfold masked terminalWeight
  split
  · exact hh _
  · exact le_rfl

theorem masked_star (hβ : 0 ≤ β) (hs : Summable (G β)) (hu : u ∈ Set.Icc 0 β)
    (F : Set Site) (a : S) :
    amount (spinGraph S) (Modified.profile (varied β u F) S) (masked S F a (star β)) a ∅ ≤ 1 := by
  refine (masked_amount hβ hu F a _ (star_nonneg hβ hs)).trans ?_
  have h := palm_row_le S hβ hs a
  simp only [Ordered.row,remaining_empty] at h
  exact h

theorem windowPrice_mask (β u : ℝ) (F : Set Site) (d : ℕ)
    (p a b : S) (hp : p.val = 0) (h k : Site → ℝ) :
    windowPrice β u F d a.val b.val h k S =
      Price.localJ (spinGraph S) (Modified.profile (varied β u F) S) a b
        (masked S F a h) (masked S F b k) (spinRadius S) d := by
  rw [windowPrice_eq β u F d p a b hp h k,varies_in β u F p hp]
  rfl

theorem windowPrice_comm (β u : ℝ) (F : Set Site) (d : ℕ)
    (p a b : S) (hp : p.val = 0) (h k : Site → ℝ) :
    windowPrice β u F d a.val b.val h k S = windowPrice β u F d b.val a.val k h S := by
  rw [windowPrice_mask β u F d p a b hp h k,windowPrice_mask β u F d p b a hp k h,
    Price.localJ_flip]

theorem price_held (hβ : 0 ≤ β) (hs : Summable (G β)) (hu : u ∈ Set.Icc 0 β)
    (hε : 0 ≤ ε) (p a b : S) (hp : p.val = 0)
    (ha : heldRow β u S F T d a (remote β x) δ) (hb : heldRow β u S F T d b (star β) ε) :
    windowPrice β u F d a.val b.val (remote β x) (star β) S ≤
      windowPrice β u T d a.val b.val (star β) (star β) S + (δ+ε) := by
  have h0 := fun (y : S) => star_nonneg hβ hs y.val
  rw [windowPrice_mask β u F d p a b hp,windowPrice_mask β u T d p a b hp]
  exact Price.Held.localJ_le ha hb
    (Modified.profile_nonneg (varied_nonneg hβ hu.1 F) S)
    (Modified.profile_nonneg (varied_nonneg hβ hu.1 T) S)
    (terminalWeight_nonneg h0 _ _) (terminalWeight_nonneg h0 _ _) (terminalWeight_nonneg h0 _ _)
    (masked_star hβ hs hu T a) (masked_star hβ hs hu F b) (masked_star hβ hs hu T b)
    hε _ _ (fun _ h => h) (fun _ h => h)

set_option maxRecDepth 4096 in
theorem incident_ends {e : Edge} (he : e ∈ incidentEdges 0) :
    l1 e.val.1 ≤ 1 ∧ l1 e.val.2 ≤ 1 := by
  have h0 : l1 0 = 0 := by simp [l1]
  have hn := (nearest _ _).mpr (Or.inl e.property)
  have hm := (mem_incidentEdges _ _).mp he
  change (0 : Site) = e.val.1 ∨ (0 : Site) = e.val.2 at hm
  rcases hm with h|h
  · rw [← h,sub_zero] at hn
    simp [← h,hn,h0]
  · rw [← h,zero_sub,l1_neg] at hn
    simp [← h,hn,h0]

set_option maxRecDepth 4096 in
theorem density_held (hβ : 0 ≤ β) (hs : Summable (G β)) (hu : u ∈ Set.Icc 0 β)
    (hε : 0 ≤ ε) (p : S) (hp : p.val = 0) (hw : incidentEdges 0 ⊆ window S)
    (ht : Trial β u S F T d x δ ε) :
    density β F d (remote β x) (star β) S u ≤
      density β T d (star β) (star β) S u + 16*(δ+ε) := by
  have hn : 16*(δ+ε) = ∑ _ ∈ incidentEdges 0, ((δ+ε)+(δ+ε)) := by
    rw [sum_const,incident_card,nsmul_eq_mul]
    ring
  rw [density,density,atOrigin,atOrigin,hn,← sum_add_distrib]
  refine sum_le_sum fun e he => ?_
  obtain ⟨h1,h2⟩ := (mem_bonds.mp (mem_window.mp (hw he))).1
  let a : S := ⟨e.val.1,h1⟩
  let b : S := ⟨e.val.2,h2⟩
  obtain ⟨ha,hb⟩ := incident_ends he
  have hL := price_held hβ hs hu hε p a b hp (ht a ha).1 (ht b hb).2
  have hR := price_held hβ hs hu hε p b a hp (ht b hb).1 (ht a ha).2
  rw [windowPrice_comm β u F d p b a hp,windowPrice_comm β u T d p b a hp] at hR
  exact (add_le_add hL hR).trans_eq (add_add_add_comm _ _ _ _)

end
end IsingLattice.Charges
