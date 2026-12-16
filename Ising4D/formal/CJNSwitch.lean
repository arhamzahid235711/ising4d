import Ising4D.formal.CJNFields
import Ising4D.formal.ClosedFactor

/-!
# The finite Camia–Jiang–Newman identity by switching a field label

Separate both labelled product expansions according to the component
K of y. If a field occurrence is in K, switch y with that occurrence
and change its allocation to the opposite colour. This pairs the two
expansions at fixed K. If K avoids all occurrences, parity excludes
the split expansion, forces x into K and leaves the product on the
complement. The proof includes x = y and coincident field sites.
-/

namespace IsingCurrent.CJN

open CurrentSwitch Finset
open scoped Classical
noncomputable section

variable {L E V : Type*} [DecidableEq L] [DecidableEq V]

namespace Allocation

def flip (i : L) (A : Finset L) : Finset L :=
  if i ∈ A then A.erase i else insert i A

theorem flip_i (i : L) (A : Finset L) : i ∈ flip i A ↔ i ∉ A := by
  by_cases h : i ∈ A <;> simp [flip,h]

theorem flip_other (i j : L) (A : Finset L) (h : j ≠ i) :
    j ∈ flip i A ↔ j ∈ A := by
  unfold flip
  split <;> simp [h]

theorem flip_flip (i : L) (A : Finset L) : flip i (flip i A) = A := by
  ext j
  by_cases h : j = i
  · subst j; simp only [flip_i,not_not]
  · rw [flip_other i j _ h,flip_other i j _ h]

theorem flip_in {i : L} {S : Finset L} (hi : i ∈ S) (A : Finset L) (h : A ∈ S.powerset) :
    flip i A ∈ S.powerset := by
  refine mem_powerset.mpr fun j hj => ?_
  by_cases he : j = i
  · exact he.symm ▸ hi
  · exact mem_powerset.mp h ((flip_other i j A he).mp hj)

theorem flip_sdiff {i : L} {S : Finset L} (hi : i ∈ S) (A : Finset L) :
    S \ flip i A = flip i (S \ A) := by
  ext j
  by_cases h : j = i
  · subst j; simp only [mem_sdiff,flip_i,hi,true_and]
  · rw [flip_other _ _ _ h,mem_sdiff,mem_sdiff,flip_other _ _ _ h]

theorem mask_flip (l : L → V) (i : L) (A : Finset L) :
    mask l (flip i A) = mask l A + site (l i) := by
  by_cases h : i ∈ A
  · rw [flip,if_pos h,mask,mask,← sum_erase_add A (fun j => site (l j)) h,
      CurrentSwitch.add_cancel]
  · rw [flip,if_neg h,mask,mask,sum_insert h,add_comm]

end Allocation

variable [Fintype E]

/-- Labels in A are assigned to the first colour, those in S minus A
to the second. The extra y lies in the first colour here. -/
def together (G : Bonds E V) (J : E → ℝ) (l : L → V) (x y : V)
    (S : Finset L) (K : Set V) (A : Finset L) : ℝ :=
  eventMass G J (pair x y + mask l A) (mask l (S \ A)) (fun N => cluster G N y = K)

def apart (G : Bonds E V) (J : E → ℝ) (l : L → V) (x y : V)
    (S : Finset L) (K : Set V) (A : Finset L) : ℝ :=
  eventMass G J (site x + mask l A) (site y + mask l (S \ A)) (fun N => cluster G N y = K)

theorem flip_switch (G : Bonds E V) (J : E → ℝ) (l : L → V) (x y : V)
    (S : Finset L) (K : Set V) (A : Finset L) {i : L} (hi : i ∈ S) (hk : l i ∈ K) :
    together G J l x y S K A = apart G J l x y S K (Allocation.flip i A) := by
  have sw := fixed_edge_switch G J J (fun _ => False) (pair x y + mask l A)
    (mask l (S \ A)) (pair y (l i)) (fun N => cluster G N y = K)
    (fun _ _ => 1) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => le_of_eq abs_one)
    (fun N h => movable_of_joins G N _ y (l i) (show l i ∈ cluster G N y from h.symm ▸ hk))
  have hx : pair x y + mask l A + pair y (l i) = site x + mask l (Allocation.flip i A) := by
    rw [Allocation.mask_flip,add_right_comm,pair_chain,pair]
    ac_rfl
  have hy : mask l (S \ A) + pair y (l i) = site y + mask l (S \ Allocation.flip i A) := by
    rw [Allocation.flip_sdiff hi,Allocation.mask_flip,pair]
    ac_rfl
  rw [hx,hy] at sw
  exact sw

theorem hit_cancel (G : Bonds E V) (J : E → ℝ) (l : L → V) (x y : V)
    (S : Finset L) (K : Set V) {i : L} (hi : i ∈ S) (hk : l i ∈ K) :
    (∑ A ∈ S.powerset, together G J l x y S K A) =
      ∑ A ∈ S.powerset, apart G J l x y S K A :=
  sum_nbij' (Allocation.flip i) (Allocation.flip i) (Allocation.flip_in hi)
    (Allocation.flip_in hi) (fun A _ => Allocation.flip_flip i A)
    (fun A _ => Allocation.flip_flip i A) (fun A _ => flip_switch G J l x y S K A hi hk)

omit [DecidableEq L] in
theorem mask_off (l : L → V) (A : Finset L) (K : Set V)
    (ha : ∀ i ∈ A, l i ∉ K) {v : V} (hv : v ∈ K) : mask l A v = 0 := by
  rw [mask,Finset.sum_apply]
  exact sum_eq_zero fun i hi => if_neg fun (he : v = l i) => ha i hi (he ▸ hv)

variable [Fintype V]

omit [DecidableEq L] in
theorem no_single_cut (G : Bonds E V) (n : Counts E) (y : V) (K : Set V)
    (hy : y ∈ K) (hc : ClosedFor G n (fun _ => False) (· ∈ K))
    (he : ∀ v ∈ K, G.boundary n v = site y v) : False := by
  have h := even_on_closed G n (· ∈ K) hc
  rw [sum_congr rfl (show ∀ v ∈ univ.filter (· ∈ K), G.boundary n v = site y v
    from fun v hv => he v (mem_filter.mp hv).2)] at h
  simp [site,hy] at h

theorem apart_zero (G : Bonds E V) (J : E → ℝ) (l : L → V) (x y : V)
    (S : Finset L) (K : Set V) (A : Finset L)
    (ha : ∀ i ∈ S, l i ∉ K) : apart G J l x y S K A = 0 := by
  refine eventMass_zero _ _ _ _ fun n m _ hm hk => ?_
  have hc : ClosedFor G (n+m) (fun _ => False) (· ∈ K) := by
    rw [← hk]
    exact localCluster_closed G (n+m) _ y
  refine no_single_cut G m y K (hk ▸ mem_cluster_self G (n+m) y)
    (hc.mono le_add_self) (fun v hv => ?_)
  rw [hm,Pi.add_apply,mask_off l _ K (fun i hi => ha i (mem_sdiff.mp hi).1) hv,add_zero]

omit [DecidableEq L] in
theorem together_support (G : Bonds E V) (J : E → ℝ) (l : L → V) (x y : V)
    (K : Set V) (A B : Finset L) (ha : ∀ i ∈ A, l i ∉ K)
    (h : eventMass G J (pair x y + mask l A) (mask l B) (fun N => cluster G N y = K) ≠ 0) :
    x ∈ K ∧ y ∈ K := by
  by_contra hf
  apply h
  refine eventMass_zero _ _ _ _ fun n m hn _ hk => ?_
  have hy : y ∈ K := hk ▸ mem_cluster_self G (n+m) y
  have hx : x ∉ K := fun h' => hf ⟨h',hy⟩
  have hc : ClosedFor G (n+m) (fun _ => False) (· ∈ K) := by
    rw [← hk]
    exact localCluster_closed G (n+m) _ y
  refine no_single_cut G n y K hy (hc.mono le_self_add) (fun v hv => ?_)
  have hz : site x v = 0 := if_neg fun (he : v = x) => hx (he ▸ hv)
  rw [hn,pair,Pi.add_apply,Pi.add_apply,mask_off l _ K ha hv,hz,zero_add,add_zero]

omit [DecidableEq L] in
theorem source_component (G : Bonds E V) (J : E → ℝ) (x y : V) (K : Set V) :
    eventMass G J (pair x y) 0 (fun N => cluster G N y = K) =
      clusterMass G J x y K := by
  refine eventMass_congr _ _ _ _ fun n m hn _ => ?_
  have hxy := (source_joined G n x y hn).mono (show n ≤ n+m from le_self_add)
  have he : cluster G (n+m) y = cluster G (n+m) x := by
    ext v
    rw [mem_cluster,mem_cluster]
    exact ⟨hxy.trans,hxy.symm.trans⟩
  rw [he]

omit [DecidableEq L] in
theorem together_factor (G : Bonds E V) (J : E → ℝ) (l : L → V) (x y : V)
    (K : Set V) (A B : Finset L) (ha : ∀ i ∈ A, l i ∉ K) (hb : ∀ i ∈ B, l i ∉ K)
    (hJ : ∀ e, 0 ≤ J e) :
    eventMass G J (pair x y + mask l A) (mask l B) (fun N => cluster G N y = K) =
      clusterMass G J x y K * (outside G J l K A * outside G J l K B) := by
  by_cases hx : x ∈ K ∧ y ∈ K
  · have hA : cut (· ∈ K) (pair x y + mask l A) = pair x y := by
      have hh : cut (· ∈ K) (pair x y) = pair x y := cut_covers_pair K hx.1 hx.2
      funext v
      convert congrFun hh v using 1
      by_cases hv : v ∈ K
      · simp [cut,hv,mask_off l _ K ha hv]
      · simp [cut,hv]
    have hB : cut (· ∈ K) (0 + mask l B) = 0 := by
      funext v
      by_cases hv : v ∈ K
      · simp [cut,hv,mask_off l _ K hb hv]
      · simp [cut,hv]
    have h := closed_event_factor G J (pair x y) (mask l A) 0 (mask l B)
      (fun N => cluster G N y) K (fun _ => True)
      (localCluster_exposed G _ y) (fun N => localCluster_closed G N _ y) hA hB hJ
    simp only [zero_add,and_true,eventMass_true,source_component] at h
    rw [outside,outside,if_pos ha,if_pos hb]
    exact h
  · have hw : clusterMass G J x y K = 0 := Classical.byContradiction fun h =>
      hx (clusterMass_support G J x y K h)
    rw [hw,zero_mul]
    exact Classical.byContradiction fun h => hx (together_support G J l x y K A B ha h)

theorem fixed_component (G : Bonds E V) (J : E → ℝ) (l : L → V) (x y : V)
    (S : Finset L) (K : Set V) (hJ : ∀ e, 0 ≤ J e) :
    (∑ A ∈ S.powerset, together G J l x y S K A) -
      (∑ A ∈ S.powerset, apart G J l x y S K A) =
        clusterMass G J x y K * CJN.prod (outside G J l K) (outside G J l K) S := by
  by_cases ha : ∀ i ∈ S, l i ∉ K
  · rw [← sum_sub_distrib,CJN.prod,mul_sum]
    refine sum_congr rfl fun A h => ?_
    rw [apart_zero G J l x y S K A ha,sub_zero]
    exact together_factor G J l x y K A (S \ A)
      (fun i hi => ha i (mem_powerset.mp h hi))
      (fun i hi => ha i (mem_sdiff.mp hi).1) hJ
  · push_neg at ha
    obtain ⟨i,hi,hk⟩ := ha
    rw [hit_cancel G J l x y S K hi hk,sub_self,CJN.prod]
    have hz (A : Finset L) (_ : A ∈ S.powerset) :
        outside G J l K A * outside G J l K (S \ A) = 0 := by
      by_cases h : i ∈ A
      · rw [outside,if_neg (fun he => he i h hk),zero_mul]
      · rw [mul_comm,outside,if_neg (fun he => he i (mem_sdiff.mpr ⟨hi,h⟩) hk),zero_mul]
    rw [sum_eq_zero hz,mul_zero]

/-- Cleared coefficient form of (cjn). All occurrences are labelled
independently. The identity needs no positive edge weights or distinct
sites. Reinsert the imaginary-field signs on both sides together. -/
theorem cjn (G : Bonds E V) (J : E → ℝ) (l : L → V) (x y : V) (S : Finset L)
    (hJ : ∀ e, 0 ≤ J e) :
    CJN.prod (g₂ G J l x y) (g G J l) S - CJN.prod (g₁ G J l x) (g₁ G J l y) S =
      ∑ K : Set V, clusterMass G J x y K * CJN.prod (outside G J l K) (outside G J l K) S := by
  have he (A B : Bits V) : correlation G J A * correlation G J B =
      ∑ K : Set V, eventMass G J A B (fun N => cluster G N y = K) := by
    rw [← eventMass_true,eventMass_by_cluster G J A B y]
    simp
  simp only [CJN.prod,g₂,g₁,g,he]
  rw [sum_comm,sum_comm (s := S.powerset),← sum_sub_distrib]
  exact sum_congr rfl fun K _ => fixed_component G J l x y S K hJ

end
end IsingCurrent.CJN
