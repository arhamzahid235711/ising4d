import Ising4D.formal.NeutralRate
import Ising4D.formal.Stray
import Ising4D.formal.ClusterInclusion

/-!
# A crossing from inner to outer bond endpoints

The common region is the open annulus m < |x| < M. It has enough room
for the same marks, windows and visible spheres used in the neutral
count. Consequently no enlargement of the logarithmic factors is needed.
Both graphs can change arbitrarily on the two sides.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent CurrentSwitch Finset
open scoped Classical

variable {E V : Type*}

/-- Probability under two independent sourceless currents on possibly
different graphs, described by their strengths on the same bonds. -/
def crossingCost [Fintype E] [DecidableEq V] (G : Bonds E V) (J K : E → ℝ)
    (d : V → ℕ) (m M : ℕ) : ℝ :=
  pairW G J K 0 0
    (onTotal (fun N => ¬Separated G N (fun z => d z ≤ m) (fun w => M ≤ d w))
      (fun _ _ => 1))

/-- A path from the inner to the outer side supplies a segment in the
open annulus by stopping first at the outer mark, then retracing to the
inner mark. -/
theorem annulus_segment (G : Bonds E V) (d : V → ℕ) (m M : ℕ)
    (hd : Detector.Height G d) (hm : 1 ≤ m) (hg : 32*m ≤ M)
    (N : Counts E) (hc : ¬Separated G N (fun z => d z ≤ m) (fun w => M ≤ d w)) :
    ∃ z w, d z = 2*m ∧ d w = M/2 ∧ Joins G N (Detector.belt G d (m+1) (M-1)) z w := by
  unfold Separated Touch at hc
  push_neg at hc
  obtain ⟨x, hx, y, hy, hp⟩ := hc
  obtain ⟨w,hw,hq⟩ := Detector.hit_upper G d hd N _ x y (M/2) (by omega) (by omega) hp
  obtain ⟨z,hz,hr⟩ := Detector.hit_lower G d hd N _ w x (2*m) (by omega) (by omega) hq.symm
  refine ⟨z,w,hz,hw,hr.symm.relax ?_⟩
  intro e he
  unfold Detector.belt Detector.below Detector.above at he
  unfold Detector.above Detector.below
  omega

theorem annulus_count [Fintype V] (G : Bonds E V) (d : V → ℕ) (m M : ℕ)
    (hd : Detector.Height G d) (hm : 1 ≤ m) (hg : 32*m ≤ M)
    (a : V) (n k : Counts E)
    (hc : ¬Separated G (n+k) (fun z => d z ≤ m) (fun w => M ≤ d w)) :
    1 ≤ neutralCount G (Detector.belt G d (m+1) (M-1))
      (MeetsBoth (heightLevel d (2*m)) (heightLevel d (M/2))) a a a a n k := by
  obtain ⟨z,w,hz,hw,hp⟩ := annulus_segment G d m M hd hm hg (n+k) hc
  let I := Detector.belt G d (m+1) (M-1)
  let Q := MeetsBoth (heightLevel d (2*m)) (heightLevel d (M/2))
  let S := localCluster G (n+k) I z
  have hs : Q S := ⟨⟨z, by simp [heightLevel,hz], Joins.refl _ _ _ _⟩,
    ⟨w, by simp [heightLevel,hw], hp⟩⟩
  have hn (T : Set V) (_ : T ∈ univ) :
      0 ≤ if Q T then neutralIndicator G I a a a a T n k else 0 := by
    unfold neutralIndicator onTotal
    split_ifs <;> simp
  apply le_trans _ (single_le_sum hn (mem_univ S))
  have ht : LocalComponent G I (n+k) S := ⟨z,rfl⟩
  simp [hs,neutralIndicator,OffSource,onTotal,ht]

def gapError (B C : ℝ) (m M : ℕ) : ℝ :=
  neutralFactor B C * ((m : ℝ)^2 * crossingLog m * crossingLog M / (M : ℝ)^2)

/-- The two windows themselves may extend to a boundary of the common
region. The short paths needed in the deficit terms only have to reach
spheres lying strictly inside it. -/
theorem annulus_cost_zero {β B C : ℝ} (hβ : 0 ≤ β) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hIR : InfraredMajorant β C) (m M : ℕ)
    (hm : CrossingReady β B m) (hM : CrossingReady β B M) (hg : 32*m ≤ M)
    (S : Finset Site) (j k : bonds S → ℝ)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β)
    (hk : ∀ e, 0 ≤ k e) (hvk : ∀ e, k e ≤ β)
    (hjk : ∀ e, ¬ Detector.belt (spinGraph S) (spinRadius S) (m+1) (M-1) e → j e = k e) :
    crossingCost (spinGraph S) j k (spinRadius S) m M ≤ gapError B C m M := by
  by_cases hs : Nonempty S
  · obtain ⟨a⟩ := hs
    let r := spinRadius S
    let d := spinDistance S
    let I := Detector.belt (spinGraph S) r (m+1) (M-1)
    let P := heightLevel r (2*m)
    let Q := heightLevel r (M/2)
    let U := heightBand r m (4*m)
    let W := heightBand r ((M+3)/4) M
    have hm' := hm.large
    have hu (z : S) (hz : z ∈ P) (w : S) (hw : w ∈ W) :
        VisibleSphere (spinGraph S) I (d z) (m/2) z w := by
      have hz' : r z = 2*m := (mem_filter.mp hz).2
      have hw' : (M+3)/4 ≤ r w := (mem_filter.mp hw).2.1
      apply visible_in_belt _ r d _ _ _ z w (spin_radial S) <;> omega
    have hv (z : S) (hz : z ∈ P) (w : S) (hw : w ∈ Q) :
        VisibleSphere (spinGraph S) I (d w) (M/8) w z := by
      have hz' : r z = 2*m := (mem_filter.mp hz).2
      have hw' : r w = M/2 := (mem_filter.mp hw).2
      apply visible_in_belt _ r d _ _ _ w z (spin_radial S) <;> omega
    have hn := neutral_cost (spinGraph S) j k I a a a a P Q U W
      (crossingBudget m) (crossingBudget M) (crossingScale m) (crossingScale M)
      d (m/2) (M/8) hm.budget_pos hM.budget_pos (crossingScale_pos hm.pos).le
      (crossingScale_pos hM.pos).le hj hk hjk hu hv
    rw [pair_self, correlation_zero _ _ hj, correlation_zero _ _ hk, one_mul, one_mul] at hn
    refine le_trans ?_ (hn.trans (neutral_prices hβ hB hC hIR m M hm hM hg S j k hj hub hk hvk))
    apply pairW_mono _ _ _ _ _ hj hk (onTotal_one_bound _) (neutralCount_bound _ _ _ _ _ _ _)
    intro n l _ _
    unfold onTotal
    split
    next hc => exact annulus_count _ _ _ _ (spinRadius_height S) hm.pos hg a n l hc
    · exact neutralCount_nonneg _ _ _ _ _ _ _ _ _
  · have he (N : Counts (bonds S)) : Separated (spinGraph S) N
        (fun z => spinRadius S z ≤ m) (fun w => M ≤ spinRadius S w) :=
      fun z => (hs ⟨z⟩).elim
    have hzero : crossingCost (spinGraph S) j k (spinRadius S) m M = 0 := by
      simp [crossingCost, pairW_eq_tsum, onTotal, he]
    rw [hzero]
    have hl := hm.log_one
    have ht := hM.log_one
    have hn := neutralFactor_nonneg hB hC
    unfold gapError
    positivity


/-- The centre is an ambient lattice point and may itself be missing
from the finite graph. -/
def radiusAt (S : Finset Site) (o : Site) (v : S) : ℕ := maxRadius (v.val-o)

def spinShiftInclusion (S : Finset Site) (z : Site) :
    Inclusion (spinGraph S) (spinGraph (S.map (shift z))) where
  edges := shiftEdges S z
  vertices := ⟨fun v => ⟨v.val+z, mem_map.mpr ⟨v.val,v.property,rfl⟩⟩,
    fun _ _ h => Subtype.ext (add_right_cancel
      (congrArg (fun u : ↥(S.map (shift z)) => u.val) h))⟩
  left _ := rfl
  right _ := rfl

theorem pad_range {E F : Type*} (i : E ↪ F) (j : E → ℝ) (β : ℝ)
    (hβ : 0 ≤ β) (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β) (f : F) :
    0 ≤ pad i j f ∧ pad i j f ≤ β := by
  by_cases hf : f ∈ Set.range i
  · obtain ⟨e,rfl⟩ := hf
    rw [pad_image]
    exact ⟨hj _, hub _⟩
  · rw [pad_out _ _ _ hf]
    exact ⟨le_rfl,hβ⟩

theorem crossingCost_pad {F W : Type*} [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq W]
    {G : Bonds E V} {H : Bonds F W} (t : Inclusion G H)
    (j k : E → ℝ) (hj : ∀ e, 0 ≤ j e) (hk : ∀ e, 0 ≤ k e)
    (d : V → ℕ) (r : W → ℕ) (m M : ℕ) (hr : ∀ v, r (t.vertices v) = d v) :
    crossingCost G j k d m M ≤ crossingCost H (pad t.edges j) (pad t.edges k) r m M := by
  let P := fun N => ¬Separated H N (fun z => r z ≤ m) (fun w => M ≤ r w)
  let F' := onTotal P (fun _ _ => 1)
  have he := t.pairW_pad j k 0 0 F'
  rw [pad_zero] at he
  refine le_trans ?_ (le_of_eq he.symm)
  apply pairW_mono _ _ _ _ _ hj hk (onTotal_one_bound _)
    (fun n l => onTotal_one_bound P (pad t.edges n) (pad t.edges l))
  intro n l _ _
  unfold onTotal
  rw [← pad_add]
  split
  next h =>
    have hp : P (pad t.edges (n+l)) := by
      unfold Separated Touch at h
      push_neg at h
      obtain ⟨x, hx, y, hy, p⟩ := h
      intro hs
      apply hs (t.vertices x) (by rwa [hr])
      refine ⟨t.vertices y, (hy.trans_eq (hr y).symm), ?_⟩
      rw [← mem_cluster, t.cluster_pad]
      exact ⟨y, p, rfl⟩
    rw [if_pos hp]
  · split <;> simp

/-- A translated finite-annulus estimate, uniform in both allowed
graphs and requiring agreement only on the open intervening belt. -/
theorem annulus_cost {β B C : ℝ} (hβ : 0 ≤ β) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hIR : InfraredMajorant β C) (m M : ℕ)
    (hm : CrossingReady β B m) (hM : CrossingReady β B M) (hg : 32*m ≤ M)
    (S : Finset Site) (o : Site) (j k : bonds S → ℝ)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β)
    (hk : ∀ e, 0 ≤ k e) (hvk : ∀ e, k e ≤ β)
    (hjk : ∀ e, ¬ Detector.belt (spinGraph S) (radiusAt S o) (m+1) (M-1) e → j e = k e) :
    crossingCost (spinGraph S) j k (radiusAt S o) m M ≤ gapError B C m M := by
  let T := S.map (shift (-o))
  let f := spinShiftInclusion S (-o)
  have hrad (v : S) : spinRadius T (f.vertices v) = radiusAt S o v := by
    unfold radiusAt
    rw [sub_eq_add_neg]
    rfl
  have hp := pad_range f.edges j β hβ hj hub
  have hq := pad_range f.edges k β hβ hk hvk
  apply (crossingCost_pad f j k hj hk (radiusAt S o) (spinRadius T) m M hrad).trans
  apply annulus_cost_zero hβ hB hC hIR m M hm hM hg T _ _
    (fun e => (hp e).1) (fun e => (hp e).2) (fun e => (hq e).1) (fun e => (hq e).2)
  intro e he
  by_cases hi : e ∈ Set.range f.edges
  · obtain ⟨u, rfl⟩ := hi
    rw [pad_image,pad_image]
    apply hjk
    simpa only [Detector.belt, Detector.below, Detector.above, f.left, f.right, hrad] using he
  · rw [pad_out _ _ _ hi, pad_out _ _ _ hi]

end
end IsingLattice
