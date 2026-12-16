import Ising4D.formal.PalmGlobal

/-!
# Passing full-current detector errors to observations

The order of the limits is fixed. For a single temperature and fixed
test sets, enlarge the finite observation window. The outer detector
may see a point whose actual path from the root leaves this window.
The mass of that error tends to zero by tightness of the whole root
component. The argument makes no assertion uniform in temperature.
-/

namespace IsingLattice.Cylinder

open IsingCurrent CurrentSwitch Finset Filter MeasureTheory
open scoped Classical Topology ENNReal
noncomputable section

variable {β : ℝ} {D A B C R : Finset Site} {δ ε η κ : ℝ}

/-- A one-arm cylinder in the actual weighted current. The support of
the terminal is the entire lattice even for a small observation. -/
theorem star_arm_cylinder (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) (H : Finset Edge)
    (U : Set (Counts H)) :
    starCurrent β o (cylinder (α := fun _ => ℕ) H U) =
      ENNReal.ofReal ((armWeights hβ hs o H).failure (fun p => p.2 ∈ U)) := by
  let W := armWeights hβ hs o H
  let f (x : Site) := test β H (pair o x) (fun n => if n ∈ U then 1 else 0)
  let g (p : Arm H) := W.w p * (if p.2 ∈ U then 1 else 0)
  have hu : MeasurableSet (cylinder (α := fun _ => ℕ) H U) :=
    (Set.to_countable U).measurableSet.preimage (Finset.measurable_restrict H)
  have hg : Summable g := W.integrable fun p => indicator_bound U p.2
  have hp (x : Site) : 0 ≤ ∑' n, g (x,n) := tsum_nonneg fun n =>
    mul_nonneg (W.nonneg _) (by split <;> simp)
  have he (x : Site) : (∑' n, g (x,n)) = f x / chi β := by
    unfold g W armWeights
    simp only [armMass, test, f, mul_assoc, tsum_mul_left, one_div]
    rw [div_eq_mul_inv,mul_comm]
  change _ = ENNReal.ofReal (∑' p, g p)
  rw [starCurrent,terminalSum,Measure.smul_apply,Measure.sum_apply _ hu,smul_eq_mul,
    ← ENNReal.tsum_mul_left,hg.tsum_prod,ENNReal.ofReal_tsum_of_nonneg hp hg.prod]
  refine tsum_congr fun x => ?_
  rw [he,measure_cylinder hβ,ENNReal.ofReal_div_of_pos (chi_pos hβ hs),
    div_eq_mul_inv,mul_comm]

/-- Every cylinder of the two independent arms, including the
detector failure events, has its mass under the infinite product. -/
theorem star_arms_cylinder (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) (D : Finset Site)
    (U : Set (ObservedCounts D × ObservedCounts D)) :
    ((starCurrent β o).prod (starCurrent β o)) (pairCylinder (window D) U) =
      ENNReal.ofReal ((armsWeights hβ hs o D).failure (fun p => (p.1.2,p.2.2) ∈ U)) := by
  let f (n m : ObservedCounts D) : ℝ := if (n,m) ∈ U then 1 else 0
  let W := armsWeights hβ hs o D
  let g (p : Arms D) := W.w p * f p.1.2 p.2.2
  let e := Equiv.prodProdProdComm Site Site (ObservedCounts D) (ObservedCounts D)
  have hf (n m : ObservedCounts D) : |f n m| ≤ 1 := indicator_bound U (n,m)
  have hg : Summable g := W.integrable fun p => hf p.1.2 p.2.2
  have ht : Summable (fun p => g (e p)) := hg.comp_injective e.injective
  have hp (x : Site × Site) : 0 ≤ ∑' q, g (e (x,q)) :=
    tsum_nonneg fun q => mul_nonneg (W.nonneg _) (by unfold f; split <;> simp)
  have he (x : Site × Site) : (∑' q, g (e (x,q))) =
      pairTest β (window D) (pair o x.1) (pair o x.2) f / (chi β)^2 := by
    rw [pairTest_eq_tsum hβ _ _ _ f hf, ← tsum_div_const]
    refine tsum_congr fun p => ?_
    change (1 / chi β * law β (window D) (pair o x.1) p.1) *
      (1 / chi β * law β (window D) (pair o x.2) p.2) * f p.1 p.2 = _
    ring
  change _ = ENNReal.ofReal (∑' p, g p)
  rw [star_pair_apply hβ hs _ _ _ (pairCylinder_measurable _ _),
    div_eq_mul_inv,← ENNReal.tsum_mul_right,← e.tsum_eq g,ht.tsum_prod,
    ENNReal.ofReal_tsum_of_nonneg hp ht.prod]
  refine tsum_congr fun x => ?_
  rw [he,measure_pairCylinder hβ,ENNReal.ofReal_div_of_pos (sq_pos_of_pos (chi_pos hβ hs)),
    div_eq_mul_inv]

def globalMiss (A B : Finset Site) : Set CurrentPair :=
  {p | ∃ z ∈ A, Joined latticeGraph (p.1+p.2) 0 z ∧ ¬joinedWindow B (p.1+p.2) 0 z}

def globalExtra (C R : Finset Site) : Set CurrentPair :=
  {p | ∃ z ∈ R, ¬ Joined latticeGraph (p.1+p.2) 0 z ∧
    ∃ q ∈ C, Joined latticeGraph (p.1+p.2) z q}

theorem globalMiss_measurable (A B : Finset Site) : MeasurableSet (globalMiss A B) := by
  have he : globalMiss A B = ⋃ z ∈ A, (avoid 0 z)ᶜ ∩ avoidWindow B 0 z := by
    ext p
    simp [globalMiss,avoid,avoidWindow,and_left_comm]
  rw [he]
  exact MeasurableSet.biUnion (Finset.countable_toSet A) fun z _ =>
    (avoid_measurable 0 z).compl.inter (avoidWindow_measurable B 0 z)

theorem globalExtra_measurable (C R : Finset Site) : MeasurableSet (globalExtra C R) := by
  have he : globalExtra C R = ⋃ z ∈ R, avoid 0 z ∩ ⋃ q ∈ C, (avoid z q)ᶜ := by
    ext p
    simp [globalExtra,avoid,and_left_comm]
  rw [he]
  exact MeasurableSet.biUnion (Finset.countable_toSet R) fun z _ =>
    (avoid_measurable 0 z).inter
      (MeasurableSet.biUnion (Finset.countable_toSet C) fun q _ => (avoid_measurable z q).compl)

def observedMiss (D A B : Finset Site) : Set (ObservedCounts D × ObservedCounts D) :=
  {p | innerMiss D A B ((0,p.1),(0,p.2))}

def observedExtra (D C R : Finset Site) : Set (ObservedCounts D × ObservedCounts D) :=
  {p | outerExtra D C R ((0,p.1),(0,p.2))}

theorem observedMiss_subset (A : Finset Site) (hB : B ⊆ D) :
    pairCylinder (window D) (observedMiss D A B) ⊆ globalMiss A B := by
  rintro p ⟨z,hz,hj,hn⟩
  refine ⟨z,hz,joinedWindow_full (D := D) hj,fun hb => hn ?_⟩
  intro U hu
  exact hb U fun e he _ =>
    hu ⟨e.val,window_mono hB e.property⟩ he (not_not.mpr e.property)

/-- A false positive for a restricted observation is either a real
false positive or a consequence of truncating the root component. -/
theorem observedExtra_subset (C R : Finset Site) (T : Finset (Finset Site))
    (hT : ∀ K ∈ T, collar K ⊆ D) :
    pairCylinder (window D) (observedExtra D C R) ⊆
      globalExtra C R ∪ (eventFamily ↑T (componentEvent 0))ᶜ := by
  rintro p ⟨z,hz,hn,q,hq,hj⟩
  by_cases h : p ∈ eventFamily ↑T (componentEvent 0)
  swap
  · exact .inr h
  obtain ⟨K,hk,hp⟩ := h
  refine .inl ⟨z,hz,?_,q,hq,joinedWindow_full (D := D) hj⟩
  intro hf
  have he := hp
  rw [componentEvent_eq (hT K hk)] at he
  change cluster (windowGraph (window D)) ((window D).restrict (p.1+p.2)) 0 = ↑K at he
  change cluster latticeGraph (p.1+p.2) 0 = ↑K at hp
  apply hn
  have hh : z ∈ cluster latticeGraph (p.1+p.2) 0 := hf
  rw [hp,← he] at hh
  exact hh

theorem star_tight (hβ : 0 ≤ β) (hs : Summable (G β)) (o : Site) (hk : 0 < κ) :
    ∃ T : Finset (Finset Site), ((starCurrent β o).prod (starCurrent β o))
      (eventFamily ↑T (componentEvent o))ᶜ ≤ ENNReal.ofReal κ := by
  letI := starCurrent_isProbability hβ hs o
  have ht : Tendsto (fun T : Finset (Finset Site) => ∑ K ∈ T, palmLaw β o K) atTop (𝓝 1) :=
    palmLaw_mass hβ hs o
  obtain ⟨T,hT⟩ := (ht.eventually (eventually_gt_nhds
    (show 1-κ < 1 by linarith))).exists
  refine ⟨T,?_⟩
  have hm := eventFamily_measurable (↑T : Set (Finset Site)) _ (componentEvent_measurable o)
  rw [measure_compl hm (measure_ne_top _ _),measure_univ,star_family hβ hs,tsub_le_iff_right]
  have he (U : Set (Finset Site)) (hU : U = ↑T) :
      (∑' K, palmLaw β o K * (if K ∈ U then (1:ℝ) else 0)) =
      ∑ K ∈ T, palmLaw β o K := by
    subst U
    rw [tsum_eq_sum (s := T)]
    · exact sum_congr rfl fun K h => by simp [h]
    · exact fun K h => by simp [h]
  rw [he _ rfl,← ENNReal.ofReal_add hk.le (sum_nonneg fun K _ => palmLaw_nonneg hβ o K),
    ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem transfer_inner (hβ : 0 ≤ β) (hs : Summable (G β)) (he : 0 ≤ ε)
    (hi : ((starCurrent β 0).prod (starCurrent β 0)) (globalMiss A B) ≤ ENNReal.ofReal ε) :
    ∀ᶠ D : Finset Site in atTop,
      (armsWeights hβ hs 0 D).failure (innerMiss D A B) ≤ ε := by
  filter_upwards [eventually_ge_atTop B] with D hD
  have h := (measure_mono (observedMiss_subset A hD)).trans hi
  rw [star_arms_cylinder hβ hs,ENNReal.ofReal_le_ofReal_iff he] at h
  exact h

theorem transfer_outer (hβ : 0 ≤ β) (hs : Summable (G β)) (he : 0 ≤ η) (hk : 0 < κ)
    (ho : ((starCurrent β 0).prod (starCurrent β 0)) (globalExtra C R) ≤ ENNReal.ofReal η) :
    ∀ᶠ D : Finset Site in atTop,
      (armsWeights hβ hs 0 D).failure (outerExtra D C R) ≤ η+κ := by
  obtain ⟨T,hT⟩ := star_tight hβ hs 0 hk
  have ht : ∀ᶠ D : Finset Site in atTop, ∀ K ∈ T, collar K ⊆ D :=
    (eventually_all_finset T).mpr (fun K _ => eventually_ge_atTop _)
  filter_upwards [ht] with D hD
  have h := (measure_mono (observedExtra_subset C R T hD)).trans
    ((measure_union_le _ _).trans (add_le_add ho hT))
  rw [star_arms_cylinder hβ hs,← ENNReal.ofReal_add he hk.le,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg he hk.le)] at h
  exact h

/-- The geometric hypotheses here concern the two actual global
detector failures, and separated one-current cylinder tests. The
auxiliary outer truncation error disappears completely. -/
theorem countTV_global (hβ : 0 ≤ β) (hs : Summable (G β)) (L l m r U : ℕ)
    (he : 0 ≤ ε) (hn : 0 ≤ η)
    (hm : ∀ᶠ D : Finset Site in atTop, ArmTV hβ hs D (box l) (box m) δ)
    (hi : ((starCurrent β 0).prod (starCurrent β 0))
      (globalMiss (box L) (box l)) ≤ ENNReal.ofReal ε)
    (ho : ((starCurrent β 0).prod (starCurrent β 0))
      (globalExtra (box m) (radialBand r U)) ≤ ENNReal.ofReal η) :
    PalmEstimate.CountTV β L r U (4*δ + 8*(ε+η)) := by
  intro F hf
  apply le_of_forall_pos_le_add
  intro k hk
  have hu := transfer_outer hβ hs hn (show 0 < k/8 by positivity) ho
  have ht := countTV_detectors hβ hs L l m r U hm (transfer_inner hβ hs he hi) hu F hf
  exact ht.trans (le_of_eq (by ring))

end
end IsingLattice.Cylinder
