import Ising4D.formal.PairCylinder
import Ising4D.formal.ClusterInclusion
import Ising4D.formal.BondCovariance

/-!
# Disconnection seen in a finite window of the free current

The finite system is placed on the full lattice vertex type by zero
extension of the source bits. This is essential to the order of limits.
The observation window D stays fixed while the ambient finite set S
increases. A missing bond of D carries count zero.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent CurrentSwitch Finset Filter
open scoped Topology Classical

namespace Cylinder

theorem readCounts_add (H : Finset Edge) (S : Finset Site) (n m : Counts (bonds S)) :
    readCounts H S n + readCounts H S m = readCounts H S (n+m) := by
  funext e
  simp only [readCounts,Pi.add_apply,pad_add]

/-- This equivalence also covers partially absent windows. -/
theorem joined_readCounts (D S : Finset Site) (N : Counts (bonds S)) (a b : Site) :
    Joined (windowGraph (window D)) (readCounts (window D) S N) a b ↔
      Joins (graph S) N (fun e => e.val ∉ bonds D) a b := by
  constructor
  · intro hp U hu
    apply hp U
    intro f hf _
    by_cases hr : f.val ∈ Set.range (label S)
    · obtain ⟨e,he⟩ := hr
      have he' : label S e ∈ window D := he.symm ▸ f.property
      have hN : 0 < N e := by
        change 0 < pad (label S) N f.val at hf
        rwa [← he,pad_image] at hf
      have h := hu e hN (not_not.mpr (mem_window.mp he'))
      change U f.val.val.1 ↔ U f.val.val.2
      rw [← he]
      exact h
    · change 0 < pad (label S) N f.val at hf
      rw [pad_out _ _ _ hr] at hf
      exact (lt_irrefl _ hf).elim
  · intro hp U hu
    apply hp U
    intro e he hi
    let f : window D := ⟨label S e,mem_window.mpr (not_not.mp hi)⟩
    apply hu f _ (by simp)
    change 0 < pad (label S) N (label S e)
    rwa [pad_image]

end Cylinder

open Cylinder

/-- The two-point pairs still carry their spin correlations. -/
def finiteLocalJ (β : ℝ) (D : Finset Site) (a x b y : Site) (S : Finset Site) : ℝ :=
  eventMass (graph S) (fun _ => β) (pair a x) (pair b y)
    (fun N => ¬ Joins (graph S) N (fun e => e.val ∉ bonds D) a b)

def localJ (β : ℝ) (D : Finset Site) (a x b y : Site) : ℝ :=
  pairTest β (window D) (pair a x) (pair b y)
    (onTotal (fun N => ¬ Joined (windowGraph (window D)) N a b) (fun _ _ => 1))

variable {β : ℝ}

theorem finiteLocalJ_tendsto (hβ : 0 ≤ β) (D : Finset Site) (a x b y : Site) :
    Tendsto (finiteLocalJ β D a x b y) atTop (𝓝 (localJ β D a x b y)) := by
  refine (finitePair_tendsto hβ (window D) (pair a x) (pair b y)
    (onTotal (fun N => ¬ Joined (windowGraph (window D)) N a b) (fun _ _ => 1))
    (onTotal_one_bound _)).congr ?_
  intro S
  refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
  simp only [onTotal,readCounts_add,joined_readCounts]

theorem finiteLocalJ_antitone (hβ : 0 ≤ β) (a x b y : Site) (S : Finset Site) :
    Antitone (fun D => finiteLocalJ β D a x b y S) := by
  intro D F h
  refine eventMass_mono _ _ _ _ (fun _ => hβ) (fun n m _ _ hp hq => hp ?_)
  exact fun U hu => hq U fun e he hi =>
    hu e he (not_not.mpr (bonds_mono h (not_not.mp hi)))

theorem localJ_antitone (hβ : 0 ≤ β) (a x b y : Site) :
    Antitone (fun D => localJ β D a x b y) :=
  fun D F h => le_of_tendsto_of_tendsto (finiteLocalJ_tendsto hβ F a x b y)
    (finiteLocalJ_tendsto hβ D a x b y)
    (Eventually.of_forall fun S => finiteLocalJ_antitone hβ a x b y S h)

theorem finiteLocalJ_nonneg (hβ : 0 ≤ β) (D : Finset Site) (a x b y : Site) (S : Finset Site) :
    0 ≤ finiteLocalJ β D a x b y S := eventMass_nonneg _ _ _ _ _ (fun _ => hβ)

theorem finiteLocalJ_le (hβ : 0 ≤ β) (D : Finset Site) (a x b y : Site) (S : Finset Site) :
    finiteLocalJ β D a x b y S ≤ G β (x-a) * G β (y-b) := by
  refine le_trans (eventMass_mono _ _ _ _ (Q := fun _ => True) (fun _ => hβ)
    (fun _ _ _ _ _ => trivial)) ?_
  rw [eventMass_true]
  exact mul_le_mul (finiteCorr_pair_le S hβ le_rfl _ _) (finiteCorr_pair_le S hβ le_rfl _ _)
    (finiteCorr_nonneg S hβ _) (G_nonneg hβ _)

theorem localJ_nonneg (hβ : 0 ≤ β) (D : Finset Site) (a x b y : Site) :
    0 ≤ localJ β D a x b y :=
  ge_of_tendsto (finiteLocalJ_tendsto hβ D a x b y)
    (Eventually.of_forall (finiteLocalJ_nonneg hβ D a x b y))

theorem localJ_le (hβ : 0 ≤ β) (D : Finset Site) (a x b y : Site) :
    localJ β D a x b y ≤ G β (x-a) * G β (y-b) :=
  le_of_tendsto (finiteLocalJ_tendsto hβ D a x b y)
    (Eventually.of_forall (finiteLocalJ_le hβ D a x b y))

/-- The full event tested on the lattice vertex type agrees with
the finite spin expression when all terminals are in the volume. -/
theorem disconnection_finiteJ (S : Finset Site) (hβ : 0 ≤ β) (a x b y : S) :
    disconnection (graph S) (fun _ => β) a x b y = finiteJ S β a x b y := by
  rw [finiteJ_eq S hβ a x b y]
  let i := spinInclusion S
  have he : pad i.edges (fun _ => β) = fun _ => β :=
    funext fun e => pad_image i.edges (fun _ => β) e
  change disconnection (graph S) (fun _ => β) (i.vertices a) (i.vertices x)
    (i.vertices b) (i.vertices y) = _
  unfold disconnection eventMass
  have hp := i.pairW_pad (fun _ => β) (fun _ => β) (pair a x) (pair b y)
  rw [he,pad_pair,pad_pair] at hp
  rw [hp]
  refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
  have hj : Joined (graph S) (pad i.edges n + pad i.edges m) (i.vertices a) (i.vertices b) ↔
      Joined (spinGraph S) (n+m) a b := by
    rw [← pad_add,← mem_cluster,i.cluster_pad,← mem_cluster]
    simp only [Set.mem_image,i.vertices.injective.eq_iff,exists_eq_right]
  simp only [onTotal,hj]

theorem disconnection_tendsto (hβ : 0 ≤ β) (a x b y : Site) :
    Tendsto (fun S => disconnection (graph S) (fun _ => β) a x b y) atTop
      (𝓝 (J β a x b y)) := by
  apply (finiteJ_tendsto hβ a x b y).congr'
  filter_upwards [eventually_site a, eventually_site x, eventually_site b, eventually_site y]
    with S ha hx hb hy
  exact (disconnection_finiteJ S hβ ⟨a,ha⟩ ⟨x,hx⟩ ⟨b,hb⟩ ⟨y,hy⟩).symm

theorem disconnection_le_finiteLocalJ (hβ : 0 ≤ β) (D : Finset Site) (a x b y : Site)
    (S : Finset Site) :
    disconnection (graph S) (fun _ => β) a x b y ≤ finiteLocalJ β D a x b y S := by
  refine eventMass_mono _ _ _ _ (fun _ => hβ) (fun n m _ _ hp hq => hp ?_)
  exact fun U hu => hq U fun e he _ => hu e he (by simp)

theorem J_le_localJ (hβ : 0 ≤ β) (D : Finset Site) (a x b y : Site) :
    J β a x b y ≤ localJ β D a x b y :=
  le_of_tendsto_of_tendsto (disconnection_tendsto hβ a x b y)
    (finiteLocalJ_tendsto hβ D a x b y)
    (Eventually.of_forall (disconnection_le_finiteLocalJ hβ D a x b y))

end
end IsingLattice
