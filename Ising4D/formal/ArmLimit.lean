import Ising4D.formal.PalmLimit
import Ising4D.formal.PalmCylinder
import Ising4D.formal.HitSquare

/-!
# An ordinary supplemented arm in the free lattice limit

Retain the full susceptibility denominator on every finite graph.
The finite component at the root has weight at most χ times the
two-arm marked weight, since the latter includes the same fixed first
terminal. This gives tightness for every fixed summable temperature.
A separate limit lemma permits bounded tests that vary with the volume.
-/

namespace IsingLattice

open Finset Filter IsingCurrent IsingCurrent.Ordered IsingCurrent.ConnectedHit
  IsingCurrent.Simultaneous
open scoped Classical Topology
noncomputable section

section Series

variable {ι α : Type*} {l : Filter ι}

private theorem eventually_tsum_lower {f : ι → α → ℝ} {F : α → ℝ}
    (hf : ∀ i x, 0 ≤ f i x) (hs : ∀ i, Summable (f i)) (hS : Summable F)
    (ht : ∀ x, Tendsto (fun i => f i x) l (𝓝 (F x))) {b : ℝ}
    (hb : b < ∑' x, F x) :
    ∀ᶠ i in l, b < ∑' x, f i x := by
  have hp : Tendsto (fun s : Finset α => ∑ x ∈ s, F x) atTop (𝓝 (∑' x, F x)) := hS.hasSum
  obtain ⟨s,hs'⟩ := (hp.eventually (eventually_gt_nhds hb)).exists
  have h := tendsto_finset_sum (f := fun x i => f i x) s (fun x _ => ht x)
  filter_upwards [h.eventually (eventually_gt_nhds hs')] with i hi
  exact hi.trans_le ((hs i).sum_le_tsum s (fun x _ => hf i x))

/-- Dominated convergence with a moving summable upper bound.
Convergence of its total mass rules out escape to infinity. -/
theorem moving_tsum [l.NeBot] {g f : ι → α → ℝ} {G F : α → ℝ}
    (hs : ∀ i, Summable (g i)) (hS : Summable G)
    (hg : ∀ x, Tendsto (fun i => g i x) l (𝓝 (G x)))
    (hm : Tendsto (fun i => ∑' x, g i x) l (𝓝 (∑' x, G x)))
    (hb : ∀ i x, |f i x| ≤ g i x)
    (hf : ∀ x, Tendsto (fun i => f i x) l (𝓝 (F x))) :
    Tendsto (fun i => ∑' x, f i x) l (𝓝 (∑' x, F x)) := by
  have hfs (i) : Summable (f i) := Summable.of_norm_bounded _ (hs i) fun x => by
    rw [Real.norm_eq_abs]
    exact hb i x
  have hFS : Summable F := Summable.of_norm_bounded _ hS fun x => by
    rw [Real.norm_eq_abs]
    exact le_of_tendsto_of_tendsto' (hf x).abs (hg x) (fun i => hb i x)
  rw [tendsto_order]
  constructor
  · intro b h
    obtain ⟨c,hbc,hc⟩ := exists_between h
    have hl : ∀ᶠ i in l, (∑' x, G x) + c < ∑' x, (g i x + f i x) := by
      refine eventually_tsum_lower (f := fun i x => g i x + f i x) (F := fun x => G x + F x)
        (fun i x => ?_) (fun i => (hs i).add (hfs i)) (hS.add hFS)
        (fun x => (hg x).add (hf x)) ?_
      · change 0 ≤ g i x + f i x
        linarith only [(abs_le.mp (hb i x)).1]
      · rw [hS.tsum_add hFS]
        exact add_lt_add_left hc _
    have hu := hm.eventually (eventually_lt_nhds (show (∑' x, G x) < (∑' x, G x) + (c-b) by
      linarith only [hbc]))
    filter_upwards [hl,hu] with i hi hi'
    rw [(hs i).tsum_add (hfs i)] at hi
    linarith only [hi,hi']
  · intro b h
    obtain ⟨c,hc,hcb⟩ := exists_between h
    have hl : ∀ᶠ i in l, (∑' x, G x) - c < ∑' x, (g i x - f i x) := by
      refine eventually_tsum_lower (f := fun i x => g i x - f i x) (F := fun x => G x - F x)
        (fun i x => sub_nonneg.mpr (abs_le.mp (hb i x)).2)
        (fun i => (hs i).sub (hfs i)) (hS.sub hFS)
        (fun x => (hg x).sub (hf x)) ?_
      rw [hS.tsum_sub hFS]
      exact sub_lt_sub_left hc _
    have hu := hm.eventually (eventually_lt_nhds (show (∑' x, G x) < (∑' x, G x) + (b-c) by
      linarith only [hcb]))
    filter_upwards [hl,hu] with i hi hi'
    rw [(hs i).tsum_sub (hfs i)] at hi
    linarith only [hi,hi']

theorem moving_bounded_test [l.NeBot] {w : ι → α → ℝ} {W : α → ℝ}
    (hw : ∀ i x, 0 ≤ w i x) (hs : ∀ i, Summable (w i)) (hS : Summable W)
    (hp : ∀ x, Tendsto (fun i => w i x) l (𝓝 (W x)))
    (hm : Tendsto (fun i => ∑' x, w i x) l (𝓝 (∑' x, W x)))
    {f : ι → α → ℝ} {F : α → ℝ} {M : ℝ}
    (hb : ∀ i x, |f i x| ≤ M)
    (hf : ∀ x, Tendsto (fun i => f i x) l (𝓝 (F x))) :
    Tendsto (fun i => ∑' x, w i x * f i x) l (𝓝 (∑' x, W x * F x)) := by
  refine moving_tsum (g := fun i x => w i x * M) (G := fun x => W x * M)
    (fun i => (hs i).mul_right M) (hS.mul_right M) (fun x => (hp x).mul_const M)
    ?_ ?_ (fun x => (hp x).mul (hf x))
  · simp only [tsum_mul_right]
    exact hm.mul_const M
  · intro i x
    rw [abs_mul,abs_of_nonneg (hw i x)]
    exact mul_le_mul_of_nonneg_left (hb i x) (hw i x)

end Series

open CurrentSwitch Cylinder
variable {β : ℝ}

/-- A rooted supplemented current with one weighted terminal.
The active finite cluster must contain both endpoints. -/
def finiteArm (S : Finset Site) (β : ℝ) (o : Site) (K : Finset Site) : ℝ :=
  if o ∈ K ∧ K ⊆ S then
    ∑ x ∈ K, (1 / chi β) * clusterMass (graph S) (fun _ => β) o x ↑K
  else 0

/-- The full graph probability law on finite components. The component
event uses edges incident to K. The sourceless copy is listed first. -/
def ordinaryLaw (β : ℝ) (o : Site) (K : Finset Site) : ℝ :=
  ∑ x ∈ K, (1 / chi β) *
    pairTest β (window (collar K)) 0 (pair o x) (componentTest (collar K) o K)

theorem finiteArm_tendsto (hβ : 0 ≤ β) (o : Site) (K : Finset Site) :
    Tendsto (fun S => finiteArm S β o K) atTop (𝓝 (ordinaryLaw β o K)) := by
  have hlim := tendsto_finset_sum (f := fun x S => (1 / chi β) *
    finitePair β (window (collar K)) 0 (pair o x) (componentTest (collar K) o K) S)
    K (fun x _ => (finitePair_tendsto hβ _ _ _ _ (componentTest_bound _ _ _)).const_mul (1 / chi β))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop K, eventually_site o] with S hK ho
  have ht (x : Site) (hx : x ∈ K) :=
    component_finitePair (Subset.refl (collar K)) hK ho ho (hK hx) β
  simp only [pair_self] at ht
  rw [finiteArm]
  by_cases h : o ∈ K
  · rw [if_pos ⟨h,hK⟩]
    exact sum_congr rfl fun x hx => by rw [ht x hx,if_pos h]
  · rw [if_neg (mt And.left h)]
    exact sum_eq_zero fun x hx => by rw [ht x hx,if_neg h,mul_zero]

theorem finiteArm_support (S : Finset Site) (β : ℝ) (o : Site) (K : Finset Site)
    (hn : finiteArm S β o K ≠ 0) : o ∈ K ∧ K ⊆ S :=
  Classical.byContradiction fun h => hn (if_neg h)

theorem finiteArm_summable (S : Finset Site) (β : ℝ) (o : Site) :
    Summable (finiteArm S β o) :=
  summable_of_ne_finset_zero (s := S.powerset) fun _ h =>
    Classical.byContradiction fun hn => h (mem_powerset.mpr (finiteArm_support _ _ _ _ hn).2)

theorem finiteArm_lift (S : Finset Site) (β : ℝ) (o : S) (P : Set S) :
    finiteArm S β o.val (liftCluster S P) =
      armLaw (spinGraph S) (fun _ => β) (palmWeight S β) o ∅ P := by
  rw [arm_empty,arm]
  simp only [palmWeight]
  by_cases ho : o ∈ P
  swap
  · rw [finiteArm, if_neg (mt And.left (mt (mem_liftCluster _ _ _).mp ho))]
    exact (sum_eq_zero fun x _ => mul_eq_zero_of_right _
      (Classical.byContradiction fun hn => ho (clusterMass_support _ _ _ _ _ hn).1)).symm
  rw [finiteArm, if_pos ⟨(mem_liftCluster _ _ _).mpr ho,liftCluster_subset _ _⟩]
  change (∑ x ∈ P.toFinset.map (embedSites S), (1 / chi β) *
    clusterMass (graph S) (fun _ => β) o.val x ↑(liftCluster S P)) = _
  rw [sum_map]
  have h (x : S) : clusterMass (graph S) (fun _ => β) o.val (embedSites S x)
      ↑(liftCluster S P) = clusterMass (spinGraph S) (fun _ => β) o x P := current_volume_eq S β o x P
  simp_rw [h]
  refine sum_subset (subset_univ _) fun x _ hx => mul_eq_zero_of_right _ ?_
  exact Classical.byContradiction fun hn => hx (by simpa using (clusterMass_support _ _ _ _ _ hn).2)

theorem finiteArm_test (S : Finset Site) (β : ℝ) (o : S) (f : Finset Site → ℝ) :
    (∑' K, finiteArm S β o.val K * f K) =
      ∑ P : Set S, armLaw (spinGraph S) (fun _ => β) (palmWeight S β) o ∅ P *
        f (liftCluster S P) := by
  rw [← (liftCluster_injective S).tsum_eq,tsum_fintype]
  · simp only [finiteArm_lift]
  · intro K h
    exact liftCluster_range S K (finiteArm_support S β _ _ (mul_ne_zero_iff.mp h).1).2

theorem finiteArm_mass (S : Finset Site) (hβ : 0 ≤ β) (o : Site) :
    (∑' K, finiteArm S β o K) = palmRow S β o := by
  by_cases ho : o ∈ S
  · have ht := finiteArm_test S β ⟨o,ho⟩ (fun _ => 1)
    simp only [mul_one,arm_total _ _ _ _ (fun _ => hβ),amount,← palmRow_eq] at ht
    exact ht
  · have hz (K) : finiteArm S β o K = 0 := by
      by_contra hn
      obtain ⟨hx,hs⟩ := finiteArm_support S β o K hn
      exact ho (hs hx)
    simp [hz,palmRow,spinPair,ho]

theorem finiteArm_nonneg (S : Finset Site) (hβ : 0 ≤ β) (hs : Summable (G β))
    (o : Site) (K : Finset Site) : 0 ≤ finiteArm S β o K := by
  unfold finiteArm
  split
  · exact sum_nonneg fun x _ => mul_nonneg (div_nonneg zero_le_one
      (zero_le_one.trans (chi_ge_one hβ hs))) (clusterMass_nonneg _ _ _ _ _ (fun _ => hβ))
  · exact le_rfl

theorem finiteArm_le_palm (S : Finset Site) (hβ : 0 ≤ β) (hs : Summable (G β))
    (o : Site) (K : Finset Site) :
    finiteArm S β o K ≤ chi β * finitePalm S β o K := by
  have hχ := (zero_lt_one.trans_le (chi_ge_one hβ hs)).ne'
  rw [finiteArm,finitePalm]
  split
  · rename_i hk
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun a => ∑ x ∈ K, (1 / chi β) * (1 / chi β) *
        clusterMass (graph S) (fun _ => β) a x ↑K) ?_ hk.1) (zero_le_one.trans (chi_ge_one hβ hs)))
    · rw [mul_sum]
      exact sum_le_sum fun x _ => le_of_eq (by field_simp; ring)
    · exact fun a _ => sum_nonneg fun x _ => mul_nonneg
        (mul_self_nonneg _) (clusterMass_nonneg _ _ _ _ _ (fun _ => hβ))
  · rw [mul_zero]

theorem ordinaryLaw_nonneg (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) (K : Finset Site) :
    0 ≤ ordinaryLaw β o K :=
  ge_of_tendsto' (finiteArm_tendsto hβ o K) fun S => finiteArm_nonneg S hβ hs o K

theorem ordinaryLaw_le_palm (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) (K : Finset Site) :
    ordinaryLaw β o K ≤ chi β * palmLaw β o K :=
  le_of_tendsto_of_tendsto' (finiteArm_tendsto hβ o K)
    ((finitePalm_tendsto hβ o K).const_mul (chi β)) fun S => finiteArm_le_palm S hβ hs o K

theorem ordinaryLaw_summable (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) :
    Summable (ordinaryLaw β o) :=
  Summable.of_nonneg_of_le (ordinaryLaw_nonneg hβ hs o) (ordinaryLaw_le_palm hβ hs o)
    ((palmLaw_summable hβ hs o).mul_left (chi β))

theorem ordinaryLaw_root (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) (K : Finset Site)
    (h : ordinaryLaw β o K ≠ 0) : o ∈ K := by
  apply palmLaw_root hβ o K
  by_contra he
  have h0 := ordinaryLaw_le_palm hβ hs o K
  rw [he,mul_zero] at h0
  exact h (le_antisymm h0 (ordinaryLaw_nonneg hβ hs o K))

theorem finitePalm_mass_limit (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) :
    Tendsto (fun S => ∑' K, finitePalm S β o K) atTop (𝓝 (∑' K, palmLaw β o K)) := by
  rw [(palmLaw_mass hβ hs o).tsum_eq]
  exact finitePalm_mass_tendsto hβ hs o

/-- Domination by χ times the marked law is used only at fixed β. -/
theorem finiteArm_mass_limit (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) :
    Tendsto (fun S => ∑' K, finiteArm S β o K) atTop (𝓝 (∑' K, ordinaryLaw β o K)) := by
  refine moving_tsum (g := fun S K => chi β * finitePalm S β o K) (G := fun K => chi β * palmLaw β o K)
    (fun S => (finitePalm_summable S β o).mul_left (chi β)) ((palmLaw_summable hβ hs o).mul_left (chi β))
    (fun K => (finitePalm_tendsto hβ o K).const_mul (chi β)) ?_ ?_ (finiteArm_tendsto hβ o)
  · simp only [tsum_mul_left]
    exact (finitePalm_mass_limit hβ hs o).const_mul (chi β)
  · intro S K
    rw [abs_of_nonneg (finiteArm_nonneg S hβ hs o K)]
    exact finiteArm_le_palm S hβ hs o K

theorem ordinaryLaw_mass (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) :
    HasSum (ordinaryLaw β o) 1 := by
  have lim := finiteArm_mass_limit hβ hs o
  simp_rw [finiteArm_mass _ hβ] at lim
  rw [← tendsto_nhds_unique lim (palmRow_tendsto hβ hs o)]
  exact (ordinaryLaw_summable hβ hs o).hasSum

theorem finiteArm_bounded (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site)
    {f : Finset Site → Finset Site → ℝ} {F : Finset Site → ℝ} {M : ℝ}
    (hb : ∀ S K, |f S K| ≤ M)
    (hf : ∀ K, Tendsto (fun S => f S K) atTop (𝓝 (F K))) :
    Tendsto (fun S => ∑' K, finiteArm S β o K * f S K) atTop
      (𝓝 (∑' K, ordinaryLaw β o K * F K)) :=
  moving_bounded_test (fun S => finiteArm_nonneg S hβ hs o) (fun S => finiteArm_summable S β o)
    (ordinaryLaw_summable hβ hs o) (finiteArm_tendsto hβ o) (finiteArm_mass_limit hβ hs o) hb hf

theorem finitePalm_bounded (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site)
    {f : Finset Site → Finset Site → ℝ} {F : Finset Site → ℝ} {M : ℝ}
    (hb : ∀ S K, |f S K| ≤ M)
    (hf : ∀ K, Tendsto (fun S => f S K) atTop (𝓝 (F K))) :
    Tendsto (fun S => ∑' K, finitePalm S β o K * f S K) atTop
      (𝓝 (∑' K, palmLaw β o K * F K)) :=
  moving_bounded_test (fun S => finitePalm_nonneg S hβ o) (fun S => finitePalm_summable S β o)
    (palmLaw_summable hβ hs o) (finitePalm_tendsto hβ o) (finitePalm_mass_limit hβ hs o) hb hf

theorem finiteArm_tv_tendsto (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) :
    Tendsto (fun S => ∑' K, |finiteArm S β o K - ordinaryLaw β o K|) atTop (𝓝 0) := by
  let w := ordinaryLaw β o
  let f := fun S K => finiteArm S β o K
  have hS : Summable w := ordinaryLaw_summable hβ hs o
  have hF (S) : Summable (f S) := finiteArm_summable S β o
  have hp (K) : Tendsto (fun S => f S K) atTop (𝓝 (w K)) := finiteArm_tendsto hβ o K
  have hl : Tendsto (fun S => ∑' K, |f S K - w K|) atTop (𝓝 (∑' _K : Finset Site, (0:ℝ))) := by
    refine moving_tsum (g := fun S K => f S K + w K) (G := fun K => w K + w K)
      (fun S => (hF S).add hS) (hS.add hS) (fun K => (hp K).add_const _) ?_ ?_ ?_
    · simp_rw [fun S => (hF S).tsum_add hS,hS.tsum_add hS]
      exact (finiteArm_mass_limit hβ hs o).add_const _
    · intro S K
      rw [abs_abs]
      have hf : 0 ≤ f S K := finiteArm_nonneg S hβ hs o K
      have hw : 0 ≤ w K := ordinaryLaw_nonneg hβ hs o K
      simpa only [abs_of_nonneg hf,abs_of_nonneg hw] using abs_sub (f S K) (w K)
    · intro K
      simpa only [sub_self,abs_zero] using ((hp K).sub_const (w K)).abs
  simpa only [tsum_zero] using hl

theorem finiteArm_visit (S : Finset Site) (β : ℝ) (o v : S) :
    (∑' K, finiteArm S β o.val K * (if v.val ∈ K then 1 else 0)) =
      finiteCorr S β (pair o.val v.val) * palmRow S β v.val := by
  rw [finiteArm_test S β o,finiteCorr_embed_pair S β o v,palmRow_eq S β v]
  simp only [mem_liftCluster]
  change (∑ P, HitSquare.atSite (armLaw (spinGraph S) (fun _ => β) (palmWeight S β) o) v P) = _
  rw [HitSquare.atSite_eq, HitSquare.switched_sum]
  rfl

/-- In the one-terminal supplemented law, the visit probability is
exactly the spin two-point function. -/
theorem ordinaryLaw_visit (hβ : 0 ≤ β) (hs : Summable (G β)) (o v : Site) :
    (∑' K, ordinaryLaw β o K * (if v ∈ K then 1 else 0)) = G β (v-o) := by
  let F (K : Finset Site) : ℝ := if v ∈ K then 1 else 0
  have hb (S : Finset Site) (K) : |(fun (_ : Finset Site) K => F K) S K| ≤ 1 := by
    dsimp only [F]
    split <;> simp
  have ht := finiteArm_bounded hβ hs o (f := fun _ K => F K) (F := F) hb
    (fun _ => tendsto_const_nhds)
  have hp := (finiteCorr_tendsto hβ (pair o v)).mul (palmRow_tendsto hβ hs v)
  rw [freeCorr_pair hβ,mul_one] at hp
  apply tendsto_nhds_unique ht
  refine hp.congr' ?_
  filter_upwards [eventually_site o,eventually_site v] with S ho hv
  exact (finiteArm_visit S β ⟨o,ho⟩ ⟨v,hv⟩).symm

end
end IsingLattice
