import Ising4D.formal.EdgeSum
import Ising4D.formal.FirstExit
import Mathlib.Tactic.Abel

/-!
# A Simon–Lieb inequality for the free nearest-neighbour Ising lattice

Apply the odd-edge first-exit bound in an arbitrary ambient volume.
Erasing the exterior of a fixed inner box gives exactly the free
correlation in that box. The opposite orientation of each undirected
bond is counted by translating its right endpoint. The resulting
finite kernel can be passed to the infinite-volume bound without
assuming summability.
-/

namespace IsingLattice.Simon
noncomputable section
open Filter Finset IsingCurrent CurrentSwitch
open scoped Classical

variable {D S : Finset Site} {β : ℝ}

def exterior (S D : Finset Site) : Set S := {x | x.val ∉ D}

def spinSub (h : D ⊆ S) : Inclusion (spinGraph D) (spinGraph S) where
  edges := (volumeInclusion h).edges
  vertices := ⟨fun x => ⟨x.val, h x.property⟩, fun _ _ he =>
    Subtype.ext (congrArg (fun x : S => x.val) he)⟩
  left _ := rfl
  right _ := rfl

theorem erase_eq_pad (h : D ⊆ S) (β : ℝ) :
    pad (spinSub h).edges (fun _ => β) =
      eraseSites (spinGraph S) (exterior S D) (fun _ => β) := by
  apply pad_eq
  · intro e
    have hi : ¬incident (spinGraph S) (exterior S D) ((spinSub h).edges e) := by
      change ¬(e.val.1 ∉ D ∨ e.val.2 ∉ D)
      exact not_or.mpr ⟨not_not.mpr (mem_bonds.mp e.property).1.1,
        not_not.mpr (mem_bonds.mp e.property).1.2⟩
    simp [eraseSites, eraseBonds, replaceOn, hi]
  · intro e he
    have hi : incident (spinGraph S) (exterior S D) e := by
      change e.val.1 ∉ D ∨ e.val.2 ∉ D
      by_contra! hn
      exact he ⟨⟨e.val,mem_bonds.mpr ⟨hn, (mem_bonds.mp e.property).2⟩⟩,rfl⟩
    simp [eraseSites, eraseBonds, replaceOn, hi]

theorem remaining_eq (h : D ⊆ S) (β : ℝ) (x u : S) (hx : x.val ∈ D) (hu : u.val ∈ D) :
    remaining (spinGraph S) (fun _ => β) (exterior S D) x u =
      finiteCorr D β (pair x.val u.val) := by
  have hn : ¬ (x ∈ exterior S D ∨ u ∈ exterior S D) :=
    not_or.mpr ⟨not_not.mpr hx, not_not.mpr hu⟩
  let X : D := ⟨x.val,hx⟩
  let U : D := ⟨u.val,hu⟩
  have hp := (spinSub h).correlation_pad (fun _ => β) (pair X U)
  rw [erase_eq_pad, pad_pair] at hp
  rw [remaining, if_neg hn]
  exact hp.trans (finiteCorr_embed_pair D β X U).symm

def shell (r : ℕ) : Finset Site := box (r+1) \ box r

theorem origin_mem (r : ℕ) : (0 : Site) ∈ box r := by
  rw [mem_box]
  intro i
  simp

theorem neighbour_mem {r : ℕ} {a b : Site} (ha : a ∈ box r) (he : l1 (b-a) = 1) :
    b ∈ box (r+1) := by
  rw [mem_box] at *
  intro i
  have hi := ha i
  have hd : ((b-a) i).natAbs ≤ 1 := by
    rw [← he]
    exact single_le_sum (f := fun j => ((b-a) j).natAbs)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
  simp only [Pi.sub_apply] at hd
  omega

/-- The near endpoint is charged only on the inner shell. -/
def charge (β : ℝ) (r : ℕ) (u : Site) : ℝ :=
  if u ∈ shell r then Real.tanh β * finiteCorr (box (r+1)) β (pair 0 u) else 0

theorem charge_nonneg (hβ : 0 ≤ β) (r : ℕ) (u : Site) :
    0 ≤ charge β r u := by
  unfold charge
  split
  · exact mul_nonneg (bond_tanh_nonneg β hβ) (finiteCorr_nonneg _ hβ _)
  · exact le_rfl

theorem charge_le (hβ : 0 ≤ β) (r : ℕ) (u : Site) :
    charge β r u ≤ Real.tanh β * G β u := by
  unfold charge
  split
  · exact mul_le_mul_of_nonneg_left (finiteCorr_le _ hβ _) (bond_tanh_nonneg β hβ)
  · exact mul_nonneg (bond_tanh_nonneg β hβ) (G_nonneg hβ _)

theorem charge_exit (hβ : 0 ≤ β) {r : ℕ} (h : box (r+1) ⊆ S) (x a u v : S)
    (hx : x.val = 0) (he : l1 (v.val-u.val) = 1) :
    Real.tanh β * exitCost (spinGraph S) (fun _ => β)
      (exterior S (box (r+1))) x a u v ≤ charge β r u.val * G β (a.val-v.val) := by
  have h0 := mul_nonneg (charge_nonneg hβ r u.val) (G_nonneg hβ (a.val-v.val))
  unfold exitCost
  split
  · rename_i hv
    by_cases hu : u.val ∈ box (r+1)
    · have hs : u.val ∈ shell r :=
        mem_sdiff.mpr ⟨hu, fun h' => hv (neighbour_mem h' he)⟩
      have hx' : x.val ∈ box (r+1) := hx.symm ▸ origin_mem _
      rw [remaining_eq h β x u hx' hu, ← finiteCorr_embed_pair, hx, charge, if_pos hs]
      rw [mul_comm (finiteCorr S _ _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (finiteCorr_pair_le S hβ le_rfl _ _)
        (mul_nonneg (bond_tanh_nonneg β hβ) (finiteCorr_nonneg _ hβ _))
    · rw [remaining_of_deleted _ _ _ _ _ (Or.inr hu), mul_zero, mul_zero]
      exact h0
  · rw [mul_zero]
    exact h0

/-- A translation cannot increase the sum of a nonnegative test
supported on a finite window. -/
theorem sum_shift_le (S D : Finset Site) (d : Site) (f : Site → ℝ) (hn : ∀ v, 0 ≤ f v)
    (hs : ∀ v ∉ D, f v = 0) : ∑ a ∈ S, f (a+d) ≤ ∑ v ∈ D, f v := by
  have he : ∑ a ∈ S, f (a+d) = ∑ v ∈ S.map (shift d), f v :=
    (sum_map S (shift d) f).symm
  rw [he]
  refine le_trans (sum_le_sum_of_subset_of_nonneg
    (subset_union_left (s₁ := S.map (shift d)) (s₂ := D)) (fun i _ _ => hn i)) ?_
  exact (sum_subset subset_union_right (fun i _ hi => hs i hi)).symm.le

def kernel (β : ℝ) (r : ℕ) (y : Site) : ℝ :=
  ∑ i : Fin 4, ∑ u ∈ shell r, charge β r u *
    (G β (y - (u+step i)) + G β (y - (u-step i)))

theorem kernel_nonneg (hβ : 0 ≤ β) (r : ℕ) (y : Site) :
    0 ≤ kernel β r y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (charge_nonneg hβ _ _) (add_nonneg (G_nonneg hβ _) (G_nonneg hβ _))

theorem bonds_le_kernel (hβ : 0 ≤ β) (r : ℕ) (S : Finset Site) (y : Site) :
    (∑ e : bonds S, (charge β r e.val.1 * G β (y - e.val.2) +
        charge β r e.val.2 * G β (y - e.val.1))) ≤ kernel β r y := by
  rw [sum_bonds S (fun u v => (charge β r u * G β (y-v) + charge β r v * G β (y-u))),
    sum_comm]
  apply sum_le_sum
  intro i _
  let f := fun d u : Site => charge β r u * G β (y-(u+d))
  have hn (d u : Site) : 0 ≤ f d u :=
    mul_nonneg (charge_nonneg hβ _ _) (G_nonneg hβ _)
  have hs (d u : Site) (hu : u ∉ shell r) : f d u = 0 := by simp [f, charge, hu]
  calc
    _ ≤ ∑ a ∈ S, (f (step i) (a+0) + f (-step i) (a+step i)) := by
      refine sum_le_sum fun a _ => ?_
      split
      · simp [f]
      · exact add_nonneg (hn _ _) (hn _ _)
    _ = _ + _ := sum_add_distrib
    _ ≤ (∑ u ∈ shell r, f (step i) u) + ∑ u ∈ shell r, f (-step i) u :=
      add_le_add (sum_shift_le _ _ _ _ (hn _) (hs _)) (sum_shift_le _ _ _ _ (hn _) (hs _))
    _ = _ := by simp only [f, sub_eq_add_neg, mul_add, sum_add_distrib]

theorem finite_exit (hβ : 0 ≤ β) {r : ℕ} (h : box (r+1) ⊆ S)
    (x a : S) (hx : x.val = 0) (ha : a.val ∉ box (r+1)) :
    finiteCorr S β (pair x.val a.val) ≤ kernel β r a.val := by
  have h0 : x ∉ exterior S (box (r+1)) := by
    change ¬ x.val ∉ box (r+1)
    rw [hx]
    exact not_not.mpr (origin_mem _)
  have h1 := first_exit (spinGraph S) (fun _ => β) (exterior S (box (r+1))) x a
    (fun _ => hβ)
  rw [remaining_of_deleted _ _ _ _ _ (Or.inr ha), sub_zero, if_neg h0, zero_add] at h1
  rw [finiteCorr_embed_pair]
  refine h1.trans (le_trans (sum_le_sum ?_) (bonds_le_kernel hβ r S a.val))
  intro e _
  have he : l1 (e.val.2-e.val.1) = 1 :=
    (nearest _ _).mpr (Or.inl (mem_bonds.mp e.property).2)
  have he' : l1 (e.val.1-e.val.2) = 1 := by rw [← neg_sub, l1_neg, he]
  rw [mul_add]
  exact add_le_add (charge_exit hβ h x a _ _ hx he) (charge_exit hβ h x a _ _ hx he')

/-- No summability or strict subcriticality hypothesis. Bounding the
contribution from the interior by one makes the kernel independent
of the tested terminal. -/
theorem simon_lieb (hβ : 0 ≤ β) (r : ℕ) (y : Site) :
    G β y ≤ (if y ∈ box (r+1) then 1 else 0) + kernel β r y := by
  split
  · exact (G_le_one hβ y).trans (le_add_of_nonneg_right (kernel_nonneg hβ r y))
  · rename_i hy
    rw [zero_add]
    apply le_of_tendsto (finiteCorr_tendsto hβ (pair 0 y))
    filter_upwards [eventually_ge_atTop (box (r+1)), eventually_site y] with S h ha
    exact finite_exit hβ h ⟨0, h (origin_mem _)⟩ ⟨y,ha⟩ rfl hy

end
end IsingLattice.Simon
