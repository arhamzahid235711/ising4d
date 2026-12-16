import Ising4D.formal.Inclusion
import Ising4D.formal.ClusterExchange

/-!
# An exact prescribed component under graph enlargement

Zero extension of the strengths embeds the cluster distribution. If
strengths are subsequently increased only off the interior of K,
the mass of exactly K decreases. The event of a visit is not being
compared by this antitonicity statement.
-/

namespace IsingCurrent

noncomputable section
open CurrentSwitch Finset
open scoped Classical

variable {E F V U : Type*} {G : Bonds E V} {H : Bonds F U}

namespace Inclusion

variable (s : Inclusion G H)

/-- A path in the padded counts uses only image bonds. -/
theorem cluster_pad (N : Counts E) (a : V) :
    cluster H (pad s.edges N) (s.vertices a) = s.vertices '' cluster G N a := by
  have hc : ClosedFor H (pad s.edges N) (fun _ => False) (· ∈ s.vertices '' cluster G N a) := by
    intro f hf _
    by_cases hr : f ∈ Set.range s.edges
    · obtain ⟨e,rfl⟩ := hr
      rw [pad_image] at hf
      rw [s.left,s.right]
      simpa only [Set.mem_image, s.vertices.injective.eq_iff, exists_eq_right] using
        localCluster_closed G N (fun _ => False) a e hf (by simp)
    · rw [pad_out _ _ _ hr] at hf
      exact (lt_irrefl _ hf).elim
  apply Set.Subset.antisymm
  · exact fun _ h => (h _ hc).mp ⟨a,mem_cluster_self _ _ _,rfl⟩
  · rintro _ ⟨y,hy,rfl⟩ P hp
    have hq : ClosedFor G N (fun _ => False) (fun x => P (s.vertices x)) := by
      intro e he _
      simpa only [s.left,s.right] using hp (s.edges e) (by rw [pad_image]; exact he) (by simp)
    exact hy _ hq

variable [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq U]

/-- Simultaneous zero extension preserves any test pulled back on the two
currents. This applies directly to restrictions of the uncoloured total. -/
theorem pairW_pad (J K : E → ℝ) (A B : Bits V) (f : Counts F → Counts F → ℝ) :
    pairW H (pad s.edges J) (pad s.edges K) (pad s.vertices A) (pad s.vertices B) f =
    pairW G J K A B (fun n m => f (pad s.edges n) (pad s.edges m)) := by
  have hZ (L : E → ℝ) : Z H (pad s.edges L) 0 = Z G L 0 := by
    simpa using s.Z_pad L 0
  unfold pairW pairRaw
  rw [hZ, hZ]
  congr 1
  let i : Counts E × Counts E → Counts F × Counts F := Prod.map (pad s.edges) (pad s.edges)
  have hi : Function.Injective i := Function.Injective.prodMap
    (pad_injective s.edges) (pad_injective s.edges)
  rw [← hi.tsum_eq]
  · exact tsum_congr fun ⟨n,m⟩ => by
      simp only [i,Prod.map_apply,pairTerm,s.mass_pad]
  · rintro ⟨n,m⟩ hn
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1
    refine ⟨(n ∘ s.edges,m ∘ s.edges),Prod.ext ?_ ?_⟩
    · exact pad_eq _ _ _ (fun _ => rfl) (fun _ he =>
        (mass_supported _ _ _ _ ha).2 _ (pad_out _ _ _ he))
    · exact pad_eq _ _ _ (fun _ => rfl) (fun _ he =>
        (mass_supported _ _ _ _ hb).2 _ (pad_out _ _ _ he))

theorem clusterMass_pad (J : E → ℝ) (a x : V) (K : Set V) :
    clusterMass H (pad s.edges J) (s.vertices a) (s.vertices x) (s.vertices '' K) =
    clusterMass G J a x K := by
  unfold clusterMass eventMass
  rw [← pad_pair]
  have he := s.pairW_pad J J (pair a x) 0
  rw [pad_zero] at he
  rw [he]
  refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
  have h : s.vertices '' cluster G (n+m) a = s.vertices '' K ↔ cluster G (n+m) a = K :=
    (Set.image_injective.mpr s.vertices.injective).eq_iff
  simp only [onTotal, ← pad_add, s.cluster_pad, h]

end Inclusion

variable [Fintype E] [DecidableEq V]

theorem Z_mono_strengths (G : Bonds E V) (J L : E → ℝ) (A : Bits V)
    (hL : ∀ e, 0 ≤ L e) (hLJ : L ≤ J) :
    Z G L A ≤ Z G J A := by
  refine (summable_mass G L A).tsum_le_tsum ?_ (summable_mass G J A)
  intro n
  unfold mass
  split
  · exact prod_le_prod (fun e _ => div_nonneg (pow_nonneg (hL e) _) (Nat.cast_nonneg _))
      (fun e _ => div_le_div_of_nonneg_right (pow_le_pow_left₀ (hL e) (hLJ e) _)
        (Nat.cast_nonneg _))
  · exact le_rfl

/-- The ratio for deleting a fixed edge set is decreasing in every
coupling. First keep all deleted couplings at the larger values and
apply the partition comparison to the remaining increase. -/
theorem erase_partition_antitone (G : Bonds E V) (J L : E → ℝ) (I : E → Prop)
    (hL : ∀ e, 0 ≤ L e) (hLJ : L ≤ J) :
    Z G (eraseBonds I J) 0 / Z G J 0 ≤ Z G (eraseBonds I L) 0 / Z G L 0 := by
  let M := replaceOn I L J
  have hLM : L ≤ M := by
    intro e
    by_cases he : I e <;> simp [M, replaceOn, he, hLJ e]
  have hMJ : M ≤ J := by
    intro e
    by_cases he : I e <;> simp [M, replaceOn, he, hLJ e]
  have hM (e) := (hL e).trans (hLM e)
  have hJ (e) := (hL e).trans (hLJ e)
  have hm : eraseBonds I M = eraseBonds I L := by
    funext e
    by_cases he : I e <;> simp [M,eraseBonds,replaceOn,he]
  have hp := partition_ratio_le_one G J M I hM hMJ
    (fun e he => by simp [M,replaceOn,he])
  have hz := Z_pos G _ (eraseBonds_nonneg I M hM)
  rw [partition_ratio,div_le_one (mul_pos (Z_pos G J hJ) hz),hm] at hp
  rw [div_le_div_iff₀ (Z_pos G J hJ) (Z_pos G L hL),mul_comm _ (Z G L 0),mul_comm _ (Z G J 0)]
  exact le_trans (mul_le_mul_of_nonneg_right (Z_mono_strengths G M L 0 hL hLM)
    (Z_nonneg _ _ _ (eraseBonds_nonneg I J hJ))) hp

theorem clusterRaw_nonneg (G : Bonds E V) (J : E → ℝ) (A : Bits V) (a : V) (K : Set V)
    (hJ : ∀ e, 0 ≤ J e) :
    0 ≤ clusterRaw G J A a K := by
  unfold clusterRaw pairRaw
  refine tsum_nonneg fun p => mul_nonneg
    (mul_nonneg (mass_nonneg _ _ _ hJ _) (mass_nonneg _ _ _ hJ _)) ?_
  unfold onTotal
  split <;> norm_num

/-- For fixed K, increasing strengths anywhere except inside K
can only decrease the mass of exactly that component. Sources and
the initial site stay fixed. -/
theorem clusterMass_antitone (G : Bonds E V) (J L : E → ℝ) (a x : V) (K : Set V)
    (ha : a ∈ K) (hx : x ∈ K) (hL : ∀ e, 0 ≤ L e) (hLJ : L ≤ J)
    (hK : ∀ e, G.left e ∈ K → G.right e ∈ K → L e = J e) :
    clusterMass G J a x K ≤ clusterMass G L a x K := by
  have hcut : eraseSites G Kᶜ J = eraseSites G Kᶜ L := by
    funext e
    by_cases he : incident G Kᶜ e
    · simp [eraseSites,eraseBonds,replaceOn,he]
    · have hl : G.left e ∈ K := Classical.byContradiction fun h => he (Or.inl h)
      have hr : G.right e ∈ K := Classical.byContradiction fun h => he (Or.inr h)
      simp [eraseSites,eraseBonds,replaceOn,he,hK e hl hr]
  have hf (M : E → ℝ) : clusterMass G M a x K =
      clusterRaw G (eraseSites G Kᶜ M) (pair a x) a K *
        (Z G (eraseSites G K M) 0 / Z G M 0) ^ 2 := by
    rw [clusterMass_factor _ _ _ _ _ ha hx,pow_two,div_mul_div_comm,mul_div_assoc]
  rw [hf J,hf L,hcut]
  have hJ (e) := (hL e).trans (hLJ e)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (Z_nonneg G _ 0 (eraseSites_nonneg G K J hJ))
      (Z_pos G J hJ).le) (erase_partition_antitone G J L (incident G K) hL hLJ) 2)
    (clusterRaw_nonneg _ _ _ _ _ (eraseSites_nonneg G _ L hL))

end
end IsingCurrent
