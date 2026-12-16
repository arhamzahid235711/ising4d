import Ising4D.formal.ChargeVolume
import Ising4D.formal.FiniteModification
import Ising4D.formal.CurrentParity
import Ising4D.formal.LatticeCollar

/-!
# Fixed-radius disconnection on a depleted graph with incident bonds varied

An arbitrary deletion set changes both the interior and the exterior
profile. The detector reads only the box of radius d. Missing labels
are tested before forming the parity mask.
-/

namespace IsingLattice.Charges
noncomputable section

open Finset Filter IsingCurrent CurrentSwitch IsingCurrent.Detector Cylinder Depleted
open scoped Classical Topology

variable {β u : ℝ} {S : Finset Site}

def varied (β u : ℝ) (F : Set Site) : Edge → ℝ :=
  eraseSites latticeGraph F (Price.incidentPath latticeGraph β 0 u)

theorem varied_nonneg (hβ : 0 ≤ β) (hu : 0 ≤ u) (F : Set Site) (e : Edge) :
    0 ≤ varied β u F e :=
  eraseSites_nonneg _ _ _ (Price.incidentPath_nonneg _ _ _ hβ hu) e

theorem varied_le (hβ : 0 ≤ β) (hu : u ≤ β) (F : Set Site) (e : Edge) :
    varied β u F e ≤ β := by
  unfold varied eraseSites eraseBonds replaceOn Price.incidentPath
  split
  · exact hβ
  split
  · exact hu
  · exact le_rfl

theorem varies_in (β u : ℝ) (F : Set Site) (p : S) (hp : p.val = 0) :
    Modified.profile (varied β u F) S =
      eraseSites (spinGraph S) (pullback S F) (Price.incidentPath (spinGraph S) β p u) := by
  funext e
  have hz : incident latticeGraph {0} (label S e) ↔ incident (spinGraph S) {p} e := by
    simp only [incident,Set.mem_singleton_iff]
    rw [← hp]
    exact or_congr ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
      ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  have hf : incident latticeGraph F (label S e) ↔ incident (spinGraph S) (pullback S F) e :=
    Iff.rfl
  simp only [Modified.profile,varied,eraseSites,eraseBonds,replaceOn,Price.incidentPath,hz,hf,Pi.zero_apply]

theorem outside_iff (e : bonds S) (d : ℕ) :
    e.val ∉ bonds (box d) ↔ above (spinGraph S) (spinRadius S) d e := by
  have hf := (mem_bonds.mp e.property).2
  simp only [mem_bonds,hf,and_true,← maxRadius_le,above,spinRadius,spinGraph]
  omega

theorem joins_in (N : Counts (bonds S)) (a b : S) (d : ℕ) :
    Joins (graph S) N (fun e => e.val ∉ bonds (box d)) a.val b.val ↔
      Joins (spinGraph S) N (above (spinGraph S) (spinRadius S) d) a b := by
  constructor
  · intro h T ht
    let U := fun x => ∃ v : S, v.val = x ∧ T v
    have he (x : S) : U x.val ↔ T x := by
      simp [U,Subtype.val_injective.eq_iff]
    rw [← he,← he]
    refine h U (fun e he' ho => ?_)
    exact (he ((spinGraph S).left e)).trans
      ((ht e he' (mt (outside_iff e d).mpr ho)).trans (he ((spinGraph S).right e)).symm)
  exact fun h T ht => h (fun x => T x.val) fun e he ho => ht e he (mt (outside_iff e d).mp ho)

theorem detector_embed (J : bonds S → ℝ) (a x b y : S) (d : ℕ) :
    eventMass (graph S) J (pair a.val x.val) (pair b.val y.val)
      (fun N => ¬ Joins (graph S) N (fun e => e.val ∉ bonds (box d)) a.val b.val) =
    eventMass (spinGraph S) J (pair a x) (pair b y)
      (fun N => ¬ Joins (spinGraph S) N (above (spinGraph S) (spinRadius S) d) a b) := by
  let i := spinInclusion S
  have he {α : Type} [Zero α] (n : bonds S → α) : pad i.edges n = n :=
    funext fun e => pad_image i.edges n e
  have hp := i.pairW_pad J J (pair a x) (pair b y)
    (onTotal (fun N => ¬ Joins (graph S) N (fun e => e.val ∉ bonds (box d)) a.val b.val)
      (fun _ _ => 1))
  simpa only [he,pad_pair,eventMass,joins_in] using hp

def windowTerm (β u : ℝ) (F : Set Site) (d : ℕ) (a x b y : Site) (S : Finset Site) : ℝ :=
  if (a ∈ S ∧ x ∈ S ∧ b ∈ S ∧ y ∈ S) ∧ ¬ ((a ∈ F ∨ x ∈ F) ∨ (b ∈ F ∨ y ∈ F)) then
    eventMass (graph S) (Modified.profile (varied β u F) S) (pair a x) (pair b y)
      (fun N => ¬ Joins (graph S) N (fun e => e.val ∉ bonds (box d)) a b)
  else 0

def freeWindowTerm (β u : ℝ) (F : Set Site) (d : ℕ) (a x b y : Site) : ℝ :=
  if (a ∈ F ∨ x ∈ F) ∨ (b ∈ F ∨ y ∈ F) then 0 else
  Modified.joint (varied β u F) (varied β u F) (window (box d))
    (pair a x) (pair b y) (onTotal (fun N =>
      ¬ Joined (windowGraph (window (box d))) N a b)
        (fun _ _ => 1))

theorem windowTerm_tendsto (hβ : 0 ≤ β) (hu : 0 ≤ u) (F : Set Site)
    (d : ℕ) (a x b y : Site) :
    Tendsto (windowTerm β u F d a x b y) atTop (𝓝 (freeWindowTerm β u F d a x b y)) := by
  by_cases hm : (a ∈ F ∨ x ∈ F) ∨ (b ∈ F ∨ y ∈ F)
  · rw [freeWindowTerm,if_pos hm]
    refine tendsto_const_nhds.congr (fun S => ?_)
    simp [windowTerm,hm]
  rw [freeWindowTerm,if_neg hm]
  have hj := varied_nonneg hβ hu F
  refine (Modified.joint_tendsto hj hj (pair a x) (pair b y) _
    (onTotal_one_bound _)).congr' ?_
  filter_upwards [eventually_site a,eventually_site x,eventually_site b,eventually_site y]
    with D ha hx hb hy
  rw [windowTerm,if_pos ⟨⟨ha,hx,hb,hy⟩,hm⟩]
  refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
  simp only [onTotal,readCounts_add,joined_readCounts]

theorem windowTerm_bounds (hβ : 0 ≤ β) (hu : u ∈ Set.Icc 0 β)
    (F : Set Site) (d : ℕ) (a x b y : Site) (S : Finset Site) :
    0 ≤ windowTerm β u F d a x b y S ∧
      windowTerm β u F d a x b y S ≤ G β (x-a) * G β (y-b) := by
  let J := Modified.profile (varied β u F) S
  have hn : ∀ e, 0 ≤ J e := fun _ => varied_nonneg hβ hu.1 F _
  have hl : J ≤ (fun _ => β) := fun _ => varied_le hβ hu.2 F _
  have hv (a x : Site) : correlation (graph S) J (pair a x) ≤ G β (x-a) :=
    (correlation_mono_strengths _ _ _ _ hn hl).trans (finiteCorr_pair_le S hβ le_rfl _ _)
  unfold windowTerm
  split
  · refine ⟨eventMass_nonneg _ _ _ _ _ hn,?_⟩
    refine le_trans (eventMass_mono _ _ _ _ (Q := fun _ => True) hn
      (fun _ _ _ _ _ => trivial)) ?_
    rw [eventMass_true]
    exact mul_le_mul (hv a x) (hv b y) (correlation_nonneg _ _ _ hn) (G_nonneg hβ _)
  · exact ⟨le_rfl,mul_nonneg (G_nonneg hβ _) (G_nonneg hβ _)⟩

end
end IsingLattice.Charges
