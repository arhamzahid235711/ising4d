import Ising4D.formal.ClusterExchange

/-!
# Two currents after exposing a closed union of components

Fix a set K selected from the total. The selector is stable under changes
of counts off K and cuts no occupied edge. Split the binary sources into
their inside and outside parts separately in the two colours. The full
mass with the prescribed set and a bounded signed test of the remaining
two currents factors exactly. The test may depend on both colours.
-/

namespace IsingCurrent

open Finset CurrentSwitch
open scoped Classical
noncomputable section

variable {E V : Type*}

theorem exposed_keep (G : Bonds E V) (S : Counts E → Set V) (K : Set V)
    (hs : Exposed G (fun n m => S (n+m))) (n m : Counts E) :
    S (keepAt G K n 0 + keepAt G K m 0) = K ↔ S (n+m) = K := by
  have imp (u v : Counts E) (h : ∀ e, incident G K e → u e = v e)
      (hu : S u = K) : S v = K := by
    have he := hs 0 u v (by simp only [zero_add, hu]; exact h)
    simp only [zero_add] at he
    exact he.symm.trans hu
  have h (e) (he : incident G K e) :
      (keepAt G K n 0 + keepAt G K m 0) e = (n+m) e := by simp [keepAt, replaceOn, he]
  exact ⟨imp _ _ h, imp _ _ (fun e he => (h e he).symm)⟩

/-- Connections from a surviving vertex are unchanged by restriction
to the complement of a closed set. -/
theorem cluster_off_closed (G : Bonds E V) (K : Set V) (N : Counts E) (b : V)
    (hc : ClosedFor G N (fun _ => False) (· ∈ K)) (hb : b ∉ K) :
    cluster G (keepAt G K 0 N) b = cluster G N b := by
  apply cluster_eq_of_incident G _ b N _ _ rfl
  intro e he
  by_cases hi : incident G K e
  · have hz : N e = 0 := by
      by_contra h
      have hd := hc e (Nat.pos_of_ne_zero h) (by simp)
      have hl := hi.elim id hd.mpr
      have hr := hi.elim hd.mp id
      rcases he with h'|h'
      · exact hb ((h' _ hc).mpr hl)
      · exact hb ((h' _ hc).mpr hr)
    simp [keepAt, replaceOn, hi, hz]
  · simp [keepAt, replaceOn, hi]

theorem keepAt_add_off (G : Bonds E V) (K : Set V) (n m : Counts E) :
    keepAt G K 0 n + keepAt G K 0 m = keepAt G K 0 (n+m) := by
  funext e
  by_cases h : incident G K e <;> simp [keepAt, replaceOn, h]

variable [Fintype E] [DecidableEq V]

/-- Split arbitrary sources across a closed set. -/
theorem split_mass_closed (G : Bonds E V) (J : E → ℝ) (K : Set V) (A B : Bits V)
    (n : Counts E) (hA : cut (· ∈ K) (A+B) = A)
    (hc : ClosedFor G n (fun _ => False) (· ∈ K)) :
    mass G J (A+B) n = mass G (eraseSites G Kᶜ J) A (keepAt G K n 0) *
      mass G (eraseSites G K J) B (keepAt G K 0 n) := by
  have hb : G.boundary (keepAt G K n 0) + G.boundary (keepAt G K 0 n) = G.boundary n := by
    rw [← Bonds.boundary_add, keepAt_sum]
  by_cases hn : G.boundary n = A+B
  · have h1 := (boundary_keepAt G K n hc).trans (by rw [hn, hA])
    have h2 : G.boundary (keepAt G K 0 n) = B := by
      rw [h1, hn] at hb
      exact add_left_cancel hb
    simp only [mass, if_pos hn, if_pos h1, if_pos h2, weight_keepAt G J K n hc]
  · by_cases h1 : G.boundary (keepAt G K n 0) = A
    · have h2 : G.boundary (keepAt G K 0 n) ≠ B := by
        intro h
        rw [h1,h] at hb
        exact hn hb.symm
      simp [mass, hn, h2]
    · simp [mass, hn, h1]

private theorem split_aux_zero (G : Bonds E V) (J : E → ℝ) (K : Set V) (A B : Bits V)
    (n m : Counts E)
    (h1 : mass G (eraseSites G Kᶜ J) A (keepAt G K n m) ≠ 0)
    (h2 : mass G (eraseSites G K J) B (keepAt G K m n) ≠ 0) :
    m = 0 := by
  funext e
  by_cases hi : incident G K e
  · have hz := (mass_supported _ _ _ _ h2).2 e (by simp [eraseSites, eraseBonds, replaceOn, hi])
    simpa [keepAt, replaceOn, hi] using hz
  · have h' : incident G Kᶜ e := Or.inl (fun h => hi (Or.inl h))
    have hz := (mass_supported _ _ _ _ h1).2 e (by simp [eraseSites, eraseBonds, replaceOn, h'])
    simpa [keepAt, replaceOn, hi] using hz

/-- The extra zero pair makes the splitting map a permutation of the
summation indices. A nonzero term on the right forces the extra pair
on the left to vanish. -/
theorem closed_term_factor (G : Bonds E V) (J : E → ℝ) (A B C D : Bits V)
    (S : Counts E → Set V) (K : Set V) (F : Counts E → Counts E → ℝ)
    (hs : Exposed G (fun n m => S (n+m)))
    (hc : ∀ N, ClosedFor G N (fun _ => False) (· ∈ S N))
    (hA : cut (· ∈ K) (A+B) = A) (hC : cut (· ∈ K) (C+D) = C)
    (p q : Counts E × Counts E) :
    pairTerm G J J (A+B) (C+D) (onTotal (fun N => S N = K)
      (fun n m => F (keepAt G K 0 n) (keepAt G K 0 m))) p * (if q = 0 then 1 else 0) =
    pairTerm G (eraseSites G Kᶜ J) (eraseSites G Kᶜ J) A C
      (onTotal (fun N => S N = K) (fun _ _ => 1))
      (keepAt G K p.1 q.1, keepAt G K p.2 q.2) *
    pairTerm G (eraseSites G K J) (eraseSites G K J) B D F
      (keepAt G K q.1 p.1, keepAt G K q.2 p.2) := by
  by_cases hq : q = 0
  · subst q
    rcases p with ⟨n,m⟩
    have he := exposed_keep G S K hs n m
    by_cases hK : S (n+m) = K
    · have h : ClosedFor G (n+m) (fun _ => False) (· ∈ K) := hK ▸ hc (n+m)
      simp only [pairTerm, onTotal, Prod.fst_zero, Prod.snd_zero, if_pos hK,
        if_pos (he.mpr hK), if_true, mul_one]
      rw [split_mass_closed G J K A B n hA (h.mono le_self_add),
        split_mass_closed G J K C D m hC (h.mono le_add_self)]
      ac_rfl
    · simp only [pairTerm, onTotal, Prod.fst_zero, Prod.snd_zero, if_neg hK,
        if_neg (mt he.mp hK), mul_zero, zero_mul]
  · rw [if_neg hq, mul_zero]
    by_contra h
    obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp (Ne.symm h)
    obtain ⟨hn,hm⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h1).1
    obtain ⟨hk,hl⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h2).1
    exact hq (Prod.ext (split_aux_zero _ _ _ _ _ _ _ hn hk)
      (split_aux_zero _ _ _ _ _ _ _ hm hl))

theorem closed_raw_factor (G : Bonds E V) (J : E → ℝ) (A B C D : Bits V)
    (S : Counts E → Set V) (K : Set V) (F : Counts E → Counts E → ℝ)
    (hs : Exposed G (fun n m => S (n+m)))
    (hc : ∀ N, ClosedFor G N (fun _ => False) (· ∈ S N))
    (hA : cut (· ∈ K) (A+B) = A) (hC : cut (· ∈ K) (C+D) = C)
    {M : ℝ} (hf : ∀ n m, |F n m| ≤ M) :
    pairRaw G J J (A+B) (C+D) (onTotal (fun N => S N = K)
      (fun n m => F (keepAt G K 0 n) (keepAt G K 0 m))) =
    pairRaw G (eraseSites G Kᶜ J) (eraseSites G Kᶜ J) A C
      (onTotal (fun N => S N = K) (fun _ _ => 1)) *
    pairRaw G (eraseSites G K J) (eraseSites G K J) B D F := by
  let P := fun N => S N = K
  let X := fun n m => F (keepAt G K 0 n) (keepAt G K 0 m)
  let H := onTotal P (fun _ _ => 1)
  let L := eraseSites G Kᶜ J
  let R := eraseSites G K J
  have h1 := hasSum_real_mul (summable_pairTerm G J (A+B) J (C+D) (onTotal P X)
      (onTotal_bound P (F := X) (fun _ _ => hf _ _))).hasSum
    (hasSum_ite_eq (0 : Counts E × Counts E) (1 : ℝ))
  have h2 := hasSum_real_mul (summable_pairTerm G L A L C H (onTotal_one_bound P)).hasSum
    (summable_pairTerm G R B R D F hf).hasSum
  rw [mul_one] at h1
  refine h1.tsum_eq.symm.trans (Eq.trans ?_ h2.tsum_eq)
  rw [← (keepAtEquiv G K).tsum_eq (fun p => pairTerm G L L A C H p.1 * pairTerm G R R B D F p.2)]
  exact tsum_congr fun p => closed_term_factor G J A B C D S K F hs hc hA hC p.1 p.2

omit [Fintype E] [DecidableEq V] in
private theorem cut_project (K : Set V) (A B : Bits V) (hA : cut (· ∈ K) (A+B) = A) :
    cut (· ∈ K) (A+0) = A := by
  rw [add_zero]
  rw [← hA]
  funext z
  by_cases h : z ∈ K <;> simp [cut,h]

/-- Exact signed comparison on an exposed closed union. In particular
the outside law is the joint pair on the remaining graph with its own
sourceless denominators. -/
theorem closed_factor (G : Bonds E V) (J : E → ℝ) (A B C D : Bits V)
    (S : Counts E → Set V) (K : Set V) (F : Counts E → Counts E → ℝ)
    (hs : Exposed G (fun n m => S (n+m)))
    (hc : ∀ N, ClosedFor G N (fun _ => False) (· ∈ S N))
    (hA : cut (· ∈ K) (A+B) = A) (hC : cut (· ∈ K) (C+D) = C)
    (hJ : ∀ e, 0 ≤ J e) {M : ℝ} (hf : ∀ n m, |F n m| ≤ M) :
    pairW G J J (A+B) (C+D) (onTotal (fun N => S N = K)
      (fun n m => F (keepAt G K 0 n) (keepAt G K 0 m))) =
    eventMass G J A C (fun N => S N = K) *
      pairW G (eraseSites G K J) (eraseSites G K J) B D F := by
  have h := closed_raw_factor G J A B C D S K F hs hc hA hC hf
  have h0 := closed_raw_factor G J A 0 C 0 S K (fun _ _ => 1) hs hc
    (cut_project K A B hA) (cut_project K C D hC) (fun _ _ => le_of_eq abs_one)
  simp only [add_zero, pairRaw_one] at h0
  have hz := (Z_pos G (eraseSites G K J) (eraseSites_nonneg G K J hJ)).ne'
  unfold eventMass pairW
  rw [h, h0]
  have hz0 := (Z_pos G J hJ).ne'
  field_simp [hz, hz0]
  ring

theorem closed_event_factor (G : Bonds E V) (J : E → ℝ) (A B C D : Bits V)
    (S : Counts E → Set V) (K : Set V) (P : Counts E → Prop)
    (hs : Exposed G (fun n m => S (n+m)))
    (hc : ∀ N, ClosedFor G N (fun _ => False) (· ∈ S N))
    (hA : cut (· ∈ K) (A+B) = A) (hC : cut (· ∈ K) (C+D) = C)
    (hJ : ∀ e, 0 ≤ J e) :
    eventMass G J (A+B) (C+D) (fun N => S N = K ∧ P (keepAt G K 0 N)) =
      eventMass G J A C (fun N => S N = K) * eventMass G (eraseSites G K J) B D P := by
  refine Eq.trans ?_ (closed_factor G J A B C D S K _ hs hc hA hC hJ (onTotal_one_bound P))
  refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
  by_cases h : S (n+m) = K <;> simp [onTotal, h, keepAt_add_off]

/-- A finite-valued statistic can be fixed before testing a joint event. -/
theorem eventMass_by_total {α : Type*} [Fintype α] (G : Bonds E V) (J : E → ℝ) (A B : Bits V)
    (S : Counts E → α) (P : Counts E → Prop) :
    eventMass G J A B P =
      ∑ K, eventMass G J A B (fun N => S N = K ∧ P N) := by
  let f := onTotal P (fun _ _ => 1)
  have h := pairW_by_selection G J J A B (fun n m => S (n+m))
    f (fun _ _ _ => 1) (onTotal_one_bound P) (fun _ => ⟨1, fun _ _ => le_of_eq abs_one⟩)
  simp only [mul_one] at h
  refine h.trans (sum_congr rfl fun K _ => ?_)
  refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
  by_cases hk : S (n+m) = K <;> simp [onTotal, f, hk]

theorem pairW_by_total {α : Type*} [Fintype α] (G : Bonds E V) (J : E → ℝ) (A B : Bits V)
    (S : Counts E → α) (f : α → ℝ) :
    pairW G J J A B (fun n m => f (S (n+m))) =
      ∑ K, eventMass G J A B (fun N => S N = K) * f K := by
  have h := pairW_by_selection G J J A B (fun n m => S (n+m))
    (fun _ _ => 1) (fun K _ _ => f K) (fun _ _ => le_of_eq abs_one)
    (fun K => ⟨|f K|, fun _ _ => le_rfl⟩)
  simp only [one_mul] at h
  refine h.trans (sum_congr rfl fun K _ => ?_)
  exact pairW_mul_const _ _ _ _ _ _ _

variable [Fintype V]

/-- Exact joint disconnection mass for *specified* first and second
components. Both surviving terminal conditions are imposed, even when
two labels cancel in the binary source sum. -/
theorem disconnection_components (G : Bonds E V) (J : E → ℝ) (a x b y : V)
    (K L : Set V) (hJ : ∀ e, 0 ≤ J e) :
    eventMass G J (pair a x) (pair b y) (fun N =>
      cluster G N a = K ∧ cluster G N b = L ∧ ¬Joined G N a b) =
      clusterMass G J a x K * depletedMass G J K b y L := by
  by_cases hax : a ∈ K ∧ x ∈ K
  swap
  · have hw : clusterMass G J a x K = 0 := by
      by_contra h
      exact hax (clusterMass_support G J a x K h)
    rw [hw, zero_mul]
    refine eventMass_zero _ _ _ _ fun n m hn _ h => ?_
    have hz : x ∈ cluster G (n+m) a := (source_joined G n a x hn).mono le_self_add
    exact hax (h.1 ▸ And.intro (mem_cluster_self G (n+m) a) hz)
  by_cases hby : b ∈ K ∨ y ∈ K
  · rw [depletedMass, if_pos hby, mul_zero]
    refine eventMass_zero _ _ _ _ fun n m _ hm h => ?_
    have hz := (source_joined G m b y hm).mono (show m ≤ n+m from le_add_self)
    apply h.2.2
    rcases hby with hb|hy
    · exact show b ∈ cluster G (n+m) a from h.1.symm ▸ hb
    · have hu : Joined G (n+m) a y := show y ∈ cluster G (n+m) a from h.1.symm ▸ hy
      exact hu.trans hz.symm
  obtain ⟨hb,hy⟩ := not_or.mp hby
  let S := fun N => cluster G N a
  have hs : Exposed G (fun n m => S (n+m)) := localCluster_exposed G (fun _ => False) a
  have hc (N) : ClosedFor G N (fun _ => False) (· ∈ S N) := localCluster_closed G N _ a
  have hf := closed_event_factor G J (pair a x) 0 0 (pair b y) S K
    (fun N => cluster G N b = L) hs hc
    (by rw [add_zero]; exact cut_covers_pair _ hax.1 hax.2)
    (by rw [zero_add]; exact cut_misses_pair _ hb hy) hJ
  simp only [S, add_zero, zero_add] at hf
  rw [depletedMass, if_neg hby, clusterMass, clusterMass, eventMass_swap G (eraseSites G K J)]
  refine Eq.trans ?_ hf
  refine eventMass_congr _ _ _ _ fun n m _ _ => ?_
  refine and_congr_right fun hk => ?_
  have hd : ClosedFor G (n+m) (fun _ => False) (· ∈ K) := hk ▸ hc (n+m)
  rw [cluster_off_closed G K _ _ hd hb]
  have hn : ¬Joined G (n+m) a b := fun h => hb (hk ▸ (show b ∈ cluster G (n+m) a from h))
  simp [hn]

end
end IsingCurrent
