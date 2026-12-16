import Ising4D.formal.PalmVolume

/-!
# The common-root component law in the free thermodynamic limit

At a summable temperature the total finite mass tends to one. A union
bound by single visits rules out escape of mass to ever larger finite
sets. The pointwise comparison then gives convergence in total variation
with an explicit bound in terms of the tail of the spin susceptibility.
-/

namespace IsingLattice

open IsingCurrent.Palm Finset Filter
open scoped Classical Topology
noncomputable section

variable {β : ℝ}

theorem finitePalm_zero (S : Finset Site) (β : ℝ) (o : Site) (K : Finset Site)
    (hK : K ∉ S.powerset) : finitePalm S β o K = 0 :=
  Classical.byContradiction fun h => hK (mem_powerset.mpr (finitePalm_support _ _ _ _ h).2)

/-- The mass escaping a specified set of sites is bounded by the
sum of the single visits to its exterior in the larger volume. -/
theorem finitePalm_escape {S T : Finset Site} (hst : S ⊆ T)
    (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) :
    (∑' K, finitePalm T β o K) - ∑ K ∈ S.powerset, finitePalm T β o K ≤
      2 * ∑ v ∈ T \ S, G β (v-o) := by
  let w := finitePalm T β o
  have hw := finitePalm_nonneg T hβ o
  have hst' := powerset_mono.mpr hst
  rw [tsum_eq_sum (finitePalm_zero T β o), ← sum_sdiff hst', add_sub_cancel_right, mul_sum]
  calc
    _ ≤ ∑ K ∈ T.powerset \ S.powerset, ∑ v ∈ T \ S,
        w K * (if v ∈ K ∧ v ∈ K then 1 else 0) := by
      refine sum_le_sum fun K hK => ?_
      obtain ⟨ht,hn⟩ := mem_sdiff.mp hK
      obtain ⟨v,hv,hvs⟩ := not_subset.mp (mt mem_powerset.mpr hn)
      have hvt : v ∈ T \ S := mem_sdiff.mpr ⟨mem_powerset.mp ht hv,hvs⟩
      have hp (z : Site) (_ : z ∈ T \ S) : 0 ≤ w K * (if z ∈ K ∧ z ∈ K then 1 else 0) := by
        apply mul_nonneg (hw K)
        split <;> norm_num
      simpa only [if_pos (And.intro hv hv), mul_one] using single_le_sum hp hvt
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun v _ => ?_
      refine le_trans ?_ (finitePalm_visit_le T hβ hs o v)
      rw [palmJoint,tsum_eq_sum (s := T.powerset) (by
        intro K hk
        rw [finitePalm_zero T β o K hk,zero_mul])]
      refine sum_le_sum_of_subset_of_nonneg sdiff_subset fun K _ _ => ?_
      apply mul_nonneg (hw K)
      split <;> norm_num

theorem palmLaw_sum_le (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site)
    (F : Finset (Finset Site)) : ∑ K ∈ F, palmLaw β o K ≤ 1 := by
  let S := F.biUnion id
  calc
    _ ≤ ∑ K ∈ F, finitePalm S β o K := sum_le_sum fun _ hk =>
      palmLaw_le hβ o (subset_biUnion_of_mem id hk)
    _ ≤ ∑' K, finitePalm S β o K := (finitePalm_summable S β o).sum_le_tsum F
      fun _ _ => finitePalm_nonneg _ hβ _ _
    _ ≤ _ := finitePalm_mass_le _ hβ hs _

theorem palmLaw_summable (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) :
    Summable (palmLaw β o) :=
  summable_of_sum_le (palmLaw_nonneg hβ o) (palmLaw_sum_le hβ hs o)

/-- A quantitative tightness estimate for the limiting mass. -/
theorem palmLaw_tail (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) (S : Finset Site) :
    1 - ∑ K ∈ S.powerset, palmLaw β o K ≤ 2 * (chi β - ∑ v ∈ S, G β (v-o)) := by
  have ht := tendsto_finset_sum (f := fun K T => finitePalm T β o K) S.powerset
    (fun K _ => finitePalm_tendsto hβ o K)
  apply le_of_tendsto ((finitePalm_mass_tendsto hβ hs o).sub ht)
  filter_upwards [eventually_ge_atTop S] with T hT
  refine le_trans (finitePalm_escape hT hβ hs o) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [le_sub_iff_add_le, sum_sdiff hT, ← G_row_tsum β o]
  exact (G_row_summable hs o).sum_le_tsum _ fun _ _ => G_nonneg hβ _

/-- The limit is a probability on finite components, without any
renormalisation after truncating the endpoint sums. -/
theorem palmLaw_mass (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) :
    HasSum (palmLaw β o) 1 := by
  have hs' := palmLaw_summable hβ hs o
  have ht : Tendsto (fun S : Finset Site => ∑ v ∈ S, G β (v-o)) atTop (𝓝 (chi β)) := by
    rw [← G_row_tsum β o]
    exact (G_row_summable hs o).hasSum
  have he : (∑' K, palmLaw β o K) = 1 := by
    apply le_antisymm (hs'.tsum_le_of_sum_le (palmLaw_sum_le hβ hs o))
    have hm : Tendsto (fun S : Finset Site =>
        2 * (chi β - ∑ v ∈ S, G β (v-o))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        ((tendsto_const_nhds (x := chi β)).sub ht)
    apply sub_nonpos.mp
    apply ge_of_tendsto hm
    exact Eventually.of_forall fun S => le_trans
      (sub_le_sub_left (hs'.sum_le_tsum S.powerset (fun K _ => palmLaw_nonneg hβ o K)) 1)
      (palmLaw_tail hβ hs o S)
  rw [← he]
  exact hs'.hasSum

/-- For K inside S the finite mass is larger, and outside S it is
zero. Thus the overlap of the masses is exactly the limiting mass inside. -/
theorem finitePalm_l1 (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) (S : Finset Site) :
    HasSum (fun K => |finitePalm S β o K - palmLaw β o K|)
      ((∑' K, finitePalm S β o K) + 1 - 2 * ∑ K ∈ S.powerset, palmLaw β o K) := by
  let inside := fun K => if K ∈ S.powerset then palmLaw β o K else 0
  have hin : HasSum inside (∑ K ∈ S.powerset, palmLaw β o K) := by
    have ht := hasSum_sum_of_ne_finset_zero (s := S.powerset) (f := inside)
      (fun K hK => if_neg hK)
    rwa [sum_congr rfl (show ∀ K ∈ S.powerset, inside K = palmLaw β o K from fun _ hK =>
      if_pos hK)] at ht
  have ht := ((finitePalm_summable S β o).hasSum.add (palmLaw_mass hβ hs o)).sub (hin.mul_left 2)
  refine ht.congr_fun fun K => ?_
  by_cases hk : K ∈ S.powerset
  · simp only [inside,if_pos hk,abs_of_nonneg (sub_nonneg.mpr (palmLaw_le hβ o (mem_powerset.mp hk)))]
    ring
  · simp [inside,mt mem_powerset.mpr hk,finitePalm_zero S β o K hk, abs_of_nonneg (palmLaw_nonneg hβ o K)]

/-- The manuscript's TV convention is the full ℓ¹ norm. -/
theorem finitePalm_tv (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) (S : Finset Site) :
    (∑' K, |finitePalm S β o K - palmLaw β o K|) ≤
      4 * (chi β - ∑ v ∈ S, G β (v-o)) := by
  rw [(finitePalm_l1 hβ hs o S).tsum_eq]
  linarith only [palmLaw_tail hβ hs o S,finitePalm_mass_le S hβ hs o]

theorem finitePalm_tv_tendsto (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) :
    Tendsto (fun S => ∑' K, |finitePalm S β o K - palmLaw β o K|) atTop (𝓝 0) := by
  have ht : Tendsto (fun S : Finset Site => ∑ v ∈ S, G β (v-o)) atTop (𝓝 (chi β)) := by
    rw [← G_row_tsum β o]
    exact (G_row_summable hs o).hasSum
  have hm : Tendsto (fun S : Finset Site =>
      4 * (chi β - ∑ v ∈ S, G β (v-o))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul
      ((tendsto_const_nhds (x := chi β)).sub ht)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
    (fun _ => tsum_nonneg fun _ => abs_nonneg _) (finitePalm_tv hβ hs o)

/-- Test convergence, including nonlocal functions of the full component. -/
theorem finitePalm_test_tendsto (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site)
    (f : Finset Site → ℝ) {M : ℝ} (hf : ∀ K, |f K| ≤ M) :
    Tendsto (fun S => ∑' K, finitePalm S β o K * f K) atTop
      (𝓝 (∑' K, palmLaw β o K * f K)) := by
  have hfinsum (S) : Summable (fun K => finitePalm S β o K * f K) :=
    summable_of_ne_finset_zero (s := S.powerset) fun K h => by
      rw [finitePalm_zero S β o K h,zero_mul]
  have hlimsum : Summable (fun K => palmLaw β o K * f K) := by
    refine Summable.of_norm_bounded _ ((palmLaw_summable hβ hs o).mul_right M) fun K => ?_
    rw [Real.norm_eq_abs, abs_mul,abs_of_nonneg (palmLaw_nonneg hβ o K)]
    exact mul_le_mul_of_nonneg_left (hf K) (palmLaw_nonneg hβ o K)
  have hm := (finitePalm_tv_tendsto hβ hs o).mul_const M
  rw [zero_mul] at hm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
    (fun _ => norm_nonneg _) fun S => ?_
  rw [← (hfinsum S).tsum_sub hlimsum, ← tsum_mul_right]
  refine le_trans (norm_tsum_le_tsum_norm (IsingCurrent.summable_real_norm ((hfinsum S).sub hlimsum))) ?_
  refine (IsingCurrent.summable_real_norm ((hfinsum S).sub hlimsum)).tsum_le_tsum ?_
    ((finitePalm_l1 hβ hs o S).summable.mul_right M)
  intro K
  simp only [Real.norm_eq_abs,← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hf K) (abs_nonneg _)

theorem finitePalm_joint_tendsto (hβ : 0 ≤ β) (hs : Summable (G β)) (o p q : Site) :
    Tendsto (fun S => palmJoint (finitePalm S β o) p q) atTop
      (𝓝 (palmJoint (palmLaw β o) p q)) :=
  finitePalm_test_tendsto hβ hs o (fun K => if p ∈ K ∧ q ∈ K then 1 else 0) (M := 1)
    (fun K => by by_cases hk : p ∈ K ∧ q ∈ K <;> simp [hk])

/-- The visit observable is defined from the limit of the actual finite
rooted systems. -/
def visit (β : ℝ) (p : Site) : ℝ := palmJoint (palmLaw β 0) p p

def visitBubble (β : ℝ) (R : ℕ) : ℝ := bubble (visit β) R / 4

theorem palmLaw_visit (hβ : 0 ≤ β) (hs : Summable (G β)) (o v : Site) :
    G β (v-o) ≤ palmJoint (palmLaw β o) v v ∧ palmJoint (palmLaw β o) v v ≤ 2 * G β (v-o) := by
  have hm := finitePalm_joint_tendsto hβ hs o v v
  refine ⟨?_, le_of_tendsto hm (Eventually.of_forall fun S => finitePalm_visit_le S hβ hs o v)⟩
  have ht := (palmRow_tendsto hβ hs o).mul ((spinPair_tendsto hβ o v).mul (palmRow_tendsto hβ hs v))
  rw [freeCorr_pair hβ,mul_one,one_mul] at ht
  apply le_of_tendsto_of_tendsto ht hm
  filter_upwards [eventually_ge_atTop ({o,v} : Finset Site)] with S hS
  let a : S := ⟨o,hS (by simp)⟩
  let b : S := ⟨v,hS (by simp)⟩
  exact (markedVolume_visit S hβ hs a b).1.trans_eq (finitePalm_joint S β a b b).symm

/-- Eq:meanmeet in the full lattice. -/
theorem visit_bounds (hβ : 0 ≤ β) (hs : Summable (G β)) (v : Site) :
    G β v ≤ visit β v ∧ visit β v ≤ 2 * G β v := by
  simpa only [visit,sub_zero] using palmLaw_visit hβ hs 0 v

theorem visit_zero (hβ : 0 ≤ β) (hs : Summable (G β)) : visit β 0 = 1 := by
  refine Eq.trans ?_ (palmLaw_mass hβ hs 0).tsum_eq
  refine tsum_congr fun K => ?_
  by_cases hn : palmLaw β 0 K = 0
  · simp [hn]
  · simp [palmLaw_root hβ 0 K hn]

theorem visitBubble_increments (hβ : 0 ≤ β) (hs : Summable (G β)) {L R : ℕ} (h : L ≤ R) :
    bubble (G β) R - bubble (G β) L ≤ 4 * (visitBubble β R - visitBubble β L) ∧
    visitBubble β R - visitBubble β L ≤ bubble (G β) R - bubble (G β) L := by
  have he (f : Site → ℝ) : bubble f R - bubble f L = ∑ z ∈ box R \ box L, f z ^ 2 :=
    (eq_sub_iff_add_eq.mpr (sum_sdiff (box_mono h))).symm
  have hl : bubble (G β) R - bubble (G β) L ≤ bubble (visit β) R - bubble (visit β) L := by
    rw [he, he]
    exact sum_le_sum fun z _ => pow_le_pow_left₀ (G_nonneg hβ z) (visit_bounds hβ hs z).1 2
  have hu : bubble (visit β) R - bubble (visit β) L ≤
      4 * (bubble (G β) R - bubble (G β) L) := by
    rw [he, he, mul_sum]
    refine sum_le_sum fun z _ => ?_
    obtain ⟨hl',hu'⟩ := visit_bounds hβ hs z
    refine le_trans (pow_le_pow_left₀ ((G_nonneg hβ z).trans hl') hu' 2) (le_of_eq ?_)
    ring
  unfold visitBubble
  constructor <;> linarith only [hl,hu]

/-- Infinite-volume version of eq:palmsecondpath with arbitrary root. -/
theorem palmLaw_pair (hβ : 0 ≤ β) (hs : Summable (G β)) (o p q : Site) :
    palmJoint (palmLaw β o) p q ^ 2 ≤ diagram (G β (p-o)) (G β (q-o)) (G β (p-q)) := by
  apply le_of_tendsto ((finitePalm_joint_tendsto hβ hs o p q).pow 2)
  filter_upwards [eventually_ge_atTop ({o,p,q} : Finset Site)] with S hS
  let a : S := ⟨o,hS (by simp)⟩
  let b : S := ⟨p,hS (by simp)⟩
  let c : S := ⟨q,hS (by simp)⟩
  rw [finitePalm_joint S β a b c]
  exact markedVolume_pair S hβ hs a b c

/-- Changing to a mark already in K costs no Radon--Nikodym factor. -/
theorem palmLaw_reroot (β : ℝ) {o p : Site} {K : Finset Site} (ho : o ∈ K) (hp : p ∈ K) :
    palmLaw β o K = palmLaw β p K := by
  simp [palmLaw,finitePalm,ho,hp]

end
end IsingLattice
