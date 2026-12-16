import Ising4D.formal.Cluster
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exchanging two disjoint exposed components

For a specified component K, bonds crossing K carry no units. Restricting
the counts to K and its complement factors the raw mass. The complement
factor is the square of its sourceless partition function. It cancels
exactly when the next component is drawn on that complement.

All factorial weights and source restrictions are included. We use one
permutation of the summation indices and auxiliary zero counts. No
conditioning on a possibly empty source event occurs.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset
open scoped Classical

variable {E V : Type*}

/-- Keep the first count on bonds incident to K and the second elsewhere. -/
def keepAt (G : Bonds E V) (K : Set V) (n m : Counts E) : Counts E :=
  replaceOn (incident G K) m n

theorem keepAt_involution (G : Bonds E V) (K : Set V) (n m : Counts E) :
    keepAt G K (keepAt G K n m) (keepAt G K m n) = n := by
  funext e
  by_cases h : incident G K e <;> simp [keepAt, replaceOn, h]

theorem keepAt_sum (G : Bonds E V) (K : Set V) (n : Counts E) :
    keepAt G K n 0 + keepAt G K 0 n = n := by
  funext e
  by_cases h : incident G K e <;> simp [keepAt, replaceOn, h]

/-- Swap the counts off K between two pairs of currents. -/
def keepAtEquiv (G : Bonds E V) (K : Set V) :
    ((Counts E × Counts E) × Counts E × Counts E) ≃
      ((Counts E × Counts E) × Counts E × Counts E) :=
  let T := fun p : (Counts E × Counts E) × Counts E × Counts E =>
    ((keepAt G K p.1.1 p.2.1, keepAt G K p.1.2 p.2.2),
     (keepAt G K p.2.1 p.1.1, keepAt G K p.2.2 p.1.2))
  have h : Function.Involutive T := by
    rintro ⟨⟨n,m⟩,k,l⟩
    simp only [T, keepAt_involution]
  ⟨T,T,h,h⟩

theorem cluster_eq_of_incident (G : Bonds E V) (K : Set V) (a : V)
    (n m : Counts E) (h : ∀ e, incident G K e → n e = m e)
    (hn : cluster G n a = K) : cluster G m a = K := by
  have h' : ∀ e, incident G (localCluster G (0+n) (fun _ => False) a) e → n e = m e := by
    change ∀ e, incident G (cluster G (0+n) a) e → n e = m e
    rwa [zero_add, hn]
  have he := localCluster_exposed G (fun _ => False) a 0 n m h'
  simp only [zero_add] at he
  exact he.symm.trans hn

theorem cluster_keepAt (G : Bonds E V) (K : Set V) (a : V) (n m k l : Counts E) :
    cluster G (keepAt G K n k + keepAt G K m l) a = K ↔ cluster G (n+m) a = K := by
  have h (e : E) (he : incident G K e) :
      (keepAt G K n k + keepAt G K m l) e = (n+m) e := by
    simp [keepAt, replaceOn, he]
  exact ⟨cluster_eq_of_incident G K a _ _ h,
    cluster_eq_of_incident G K a _ _ (fun e he => (h e he).symm)⟩

variable [Fintype E] [DecidableEq V]

/-- On a closed set, incident positive counts have both ends in the set. -/
theorem boundary_keepAt (G : Bonds E V) (K : Set V) (n : Counts E)
    (hc : ClosedFor G n (fun _ => False) (· ∈ K)) :
    G.boundary (keepAt G K n 0) = cut (· ∈ K) (G.boundary n) := by
  funext v
  by_cases hv : v ∈ K
  · simp only [cut, if_pos hv, Bonds.boundary]
    refine sum_congr rfl fun e he => ?_
    have hi : incident G K e := by
      rcases (G.mem_inc _ _).mp he with rfl|rfl
      · exact Or.inl hv
      · exact Or.inr hv
    simp [keepAt, replaceOn, hi]
  · simp only [cut, if_neg hv, Bonds.boundary]
    refine sum_eq_zero fun e he => ?_
    by_cases hn : 0 < n e
    · have h := hc e hn (by simp)
      have hi : ¬incident G K e := by
        rcases (G.mem_inc _ _).mp he with rfl|rfl
        · exact fun h' => hv (h'.elim id h.mpr)
        · exact fun h' => hv (h'.elim h.mp id)
      simp [keepAt, replaceOn, hi]
    · simp [keepAt, replaceOn, Nat.eq_zero_of_not_pos hn]

omit [DecidableEq V] in
theorem weight_keepAt (G : Bonds E V) (J : E → ℝ) (K : Set V) (n : Counts E)
    (hc : ClosedFor G n (fun _ => False) (· ∈ K)) :
    weight J n = weight (eraseSites G Kᶜ J) (keepAt G K n 0) *
      weight (eraseSites G K J) (keepAt G K 0 n) := by
  rw [weight, weight, weight, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  by_cases hi : incident G K e
  · by_cases hn : 0 < n e
    · have h := hc e hn (by simp)
      have hl := hi.elim id h.mpr
      have hr := hi.elim h.mp id
      have h' : ¬incident G Kᶜ e := fun hp => hp.elim (fun p => p hl) (fun p => p hr)
      simp [keepAt, eraseSites, eraseBonds, replaceOn, hi, h']
    · simp [keepAt, replaceOn, hi, Nat.eq_zero_of_not_pos hn]
  · simp [keepAt, eraseSites, eraseBonds, replaceOn, hi]

theorem mass_keepAt (G : Bonds E V) (J : E → ℝ) (K : Set V) (A : Bits V) (n : Counts E)
    (hA : cut (· ∈ K) A = A) (hc : ClosedFor G n (fun _ => False) (· ∈ K)) :
    mass G J A n = mass G (eraseSites G Kᶜ J) A (keepAt G K n 0) *
      mass G (eraseSites G K J) 0 (keepAt G K 0 n) := by
  have hb : G.boundary (keepAt G K n 0) + G.boundary (keepAt G K 0 n) = G.boundary n := by
    rw [← Bonds.boundary_add, keepAt_sum]
  by_cases hn : G.boundary n = A
  · have h1 := (boundary_keepAt G K n hc).trans (by rw [hn, hA])
    have h2 : G.boundary (keepAt G K 0 n) = 0 := by
      rw [h1, hn] at hb
      exact add_left_cancel (hb.trans (add_zero A).symm)
    simp only [mass, if_pos hn, if_pos h1, if_pos h2, weight_keepAt G J K n hc]
  · by_cases h1 : G.boundary (keepAt G K n 0) = A
    · have h2 : G.boundary (keepAt G K 0 n) ≠ 0 := by
        intro h
        rw [h1,h,add_zero] at hb
        exact hn hb.symm
      simp [mass, hn, h2]
    · simp [mass, hn, h1]

theorem keepAt_zero (G : Bonds E V) (J : E → ℝ) (K : Set V) (A : Bits V) (n m : Counts E)
    (h1 : mass G (eraseSites G Kᶜ J) A (keepAt G K n m) ≠ 0)
    (h2 : mass G (eraseSites G K J) 0 (keepAt G K m n) ≠ 0) :
    m = 0 := by
  funext e
  by_cases hi : incident G K e
  · have hz := (mass_supported _ _ _ _ h2).2 e (by simp [eraseSites, eraseBonds, replaceOn, hi])
    simpa [keepAt, replaceOn, hi] using hz
  · have h' : incident G Kᶜ e := Or.inl (fun h => hi (Or.inl h))
    have hz := (mass_supported _ _ _ _ h1).2 e (by simp [eraseSites, eraseBonds, replaceOn, h'])
    simpa [keepAt, replaceOn, hi] using hz

/-- Restrict the raw two-current mass by the event that the component of
a is exactly K. -/
def clusterRaw (G : Bonds E V) (J : E → ℝ) (A : Bits V) (a : V) (K : Set V) : ℝ :=
  pairRaw G J J A 0 (onTotal (fun N => cluster G N a = K) (fun _ _ => 1))

theorem clusterTerm_factor (G : Bonds E V) (J : E → ℝ) (A : Bits V) (a : V) (K : Set V)
    (hA : cut (· ∈ K) A = A) (p q : Counts E × Counts E) :
    pairTerm G J J A 0 (onTotal (fun N => cluster G N a = K) (fun _ _ => 1)) p *
      (if q = 0 then 1 else 0) =
    pairTerm G (eraseSites G Kᶜ J) (eraseSites G Kᶜ J) A 0
      (onTotal (fun N => cluster G N a = K) (fun _ _ => 1))
      (keepAt G K p.1 q.1, keepAt G K p.2 q.2) *
    pairTerm G (eraseSites G K J) (eraseSites G K J) 0 0 (fun _ _ => 1)
      (keepAt G K q.1 p.1, keepAt G K q.2 p.2) := by
  by_cases hq : q = 0
  · subst q
    rcases p with ⟨n,m⟩
    have he := cluster_keepAt G K a n m 0 0
    by_cases hK : cluster G (n+m) a = K
    · have hc : ClosedFor G (n+m) (fun _ => False) (· ∈ K) := by
        rw [← hK]
        exact localCluster_closed G (n+m) _ a
      have hz : cut (· ∈ K) (0 : Bits V) = 0 := by funext v; simp [cut]
      simp only [pairTerm, onTotal, Prod.fst_zero, Prod.snd_zero, if_pos hK,
        if_pos (he.mpr hK), if_true, mul_one]
      rw [mass_keepAt G J K A n hA (hc.mono le_self_add),
          mass_keepAt G J K 0 m hz (hc.mono le_add_self)]
      ac_rfl
    · simp only [pairTerm, onTotal, Prod.fst_zero, Prod.snd_zero, if_neg hK,
        if_neg (mt he.mp hK), mul_zero, zero_mul]
  · rw [if_neg hq, mul_zero]
    by_contra h
    obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp (Ne.symm h)
    obtain ⟨hn,hm⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h1).1
    obtain ⟨hk,hl⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h2).1
    exact hq (Prod.ext (keepAt_zero _ _ _ _ _ _ hn hk) (keepAt_zero _ _ _ _ _ _ hm hl))

/-- Exact factorisation before dividing. The external factor consists of
two independent sourceless partition functions. -/
theorem clusterRaw_factor (G : Bonds E V) (J : E → ℝ) (A : Bits V) (a : V) (K : Set V)
    (hA : cut (· ∈ K) A = A) :
    clusterRaw G J A a K =
      clusterRaw G (eraseSites G Kᶜ J) A a K *
      (Z G (eraseSites G K J) 0 * Z G (eraseSites G K J) 0) := by
  let P := fun N => cluster G N a = K
  let F := onTotal P (fun _ _ => 1)
  let L := eraseSites G Kᶜ J
  let R := eraseSites G K J
  have hs := hasSum_real_mul (summable_pairTerm G J A J 0 F (onTotal_one_bound P)).hasSum
    (hasSum_ite_eq (0 : Counts E × Counts E) (1 : ℝ))
  have ht := hasSum_real_mul (summable_pairTerm G L A L 0 F (onTotal_one_bound P)).hasSum
    (summable_pairTerm G R 0 R 0 (fun _ _ => 1) (fun _ _ => le_of_eq abs_one)).hasSum
  rw [mul_one] at hs
  rw [← pairRaw_one]
  refine hs.tsum_eq.symm.trans (Eq.trans ?_ ht.tsum_eq)
  rw [← (keepAtEquiv G K).tsum_eq (fun p =>
    pairTerm G L L A 0 F p.1 * pairTerm G R R 0 0 (fun _ _ => 1) p.2)]
  exact tsum_congr fun p => clusterTerm_factor G J A a K hA p.1 p.2

theorem clusterMass_factor (G : Bonds E V) (J : E → ℝ) (a x : V) (K : Set V)
    (ha : a ∈ K) (hx : x ∈ K) :
    clusterMass G J a x K =
      clusterRaw G (eraseSites G Kᶜ J) (pair a x) a K *
      (Z G (eraseSites G K J) 0 * Z G (eraseSites G K J) 0) /
      (Z G J 0 * Z G J 0) := by
  change clusterRaw G J (pair a x) a K / _ = _
  rw [clusterRaw_factor G J (pair a x) a K (cut_covers_pair (· ∈ K) ha hx)]

/-- The component mass on a depleted graph with the two labelled terminals
tested before forming their source. -/
def depletedMass (G : Bonds E V) (J : E → ℝ) (S : Set V) (a x : V) (K : Set V) : ℝ :=
  if a ∈ S ∨ x ∈ S then 0 else clusterMass G (eraseSites G S J) a x K

theorem depletedMass_disjoint (G : Bonds E V) (J : E → ℝ) (S : Set V) (a x : V) (K : Set V)
    (h : depletedMass G J S a x K ≠ 0) : Disjoint K S := by
  by_cases hS : a ∈ S ∨ x ∈ S
  · exact (h (if_pos hS)).elim
  obtain ⟨ha,_⟩ := not_or.mp hS
  by_contra hd
  apply h
  rw [depletedMass, if_neg hS, clusterMass, eventMass, pairW, pairRaw]
  refine div_eq_zero_iff.mpr (Or.inl (Eq.trans (tsum_congr fun ⟨n,m⟩ => ?_) tsum_zero))
  let J' := eraseSites G S J
  by_cases hn : mass G J' (pair a x) n = 0
  · simp [pairTerm, show mass G (eraseSites G S J) (pair a x) n = 0 from hn]
  by_cases hm : mass G J' 0 m = 0
  · simp [pairTerm, show mass G (eraseSites G S J) 0 m = 0 from hm]
  have hc : ClosedFor G (n+m) (fun _ => False) (· ∈ S) := by
    intro e he _
    have hi : ¬ incident G S e := by
      intro h'
      have hz : J' e = 0 := by simp [J',eraseSites,eraseBonds,replaceOn,h']
      rw [Pi.add_apply, (mass_supported _ _ _ _ hn).2 e hz,
        (mass_supported _ _ _ _ hm).2 e hz] at he
      exact (lt_irrefl 0 he)
    exact ⟨fun hl => (hi (Or.inl hl)).elim, fun hr => (hi (Or.inr hr)).elim⟩
  have hK : cluster G (n+m) a ≠ K := by
    intro he
    apply hd
    rw [← he]
    refine Set.disjoint_left.mpr fun v hv hs => ?_
    exact ha ((hv _ hc).mpr hs)
  simp [pairTerm, onTotal, hK]

variable [Fintype V]

theorem depletedMass_support (G : Bonds E V) (J : E → ℝ) (S : Set V) (a x : V) (K : Set V)
    (h : depletedMass G J S a x K ≠ 0) : a ∈ K ∧ x ∈ K := by
  unfold depletedMass at h
  split at h
  · exact (h rfl).elim
  · exact clusterMass_support _ _ _ _ _ h

/-- Exchange two complete components. The normaliser for the first
complement is exactly cancelled by the denominator for the second
component. Impossible source positions and overlapping sets give zero
on both sides. -/
theorem cluster_exchange (G : Bonds E V) (J : E → ℝ) (a x b y : V) (K L : Set V)
    (hJ : ∀ e, 0 ≤ J e) :
    clusterMass G J a x K * depletedMass G J K b y L =
    clusterMass G J b y L * depletedMass G J L a x K := by
  by_cases hk : a ∈ K ∧ x ∈ K
  swap
  · have h1 : clusterMass G J a x K = 0 :=
      Classical.byContradiction fun h => hk (clusterMass_support _ _ _ _ _ h)
    have h2 : depletedMass G J L a x K = 0 :=
      Classical.byContradiction fun h => hk (depletedMass_support _ _ _ _ _ _ h)
    rw [h1, h2, zero_mul, mul_zero]
  by_cases hl : b ∈ L ∧ y ∈ L
  swap
  · have h1 : clusterMass G J b y L = 0 :=
      Classical.byContradiction fun h => hl (clusterMass_support _ _ _ _ _ h)
    have h2 : depletedMass G J K b y L = 0 :=
      Classical.byContradiction fun h => hl (depletedMass_support _ _ _ _ _ _ h)
    rw [h1, h2, zero_mul, mul_zero]
  by_cases hd : Disjoint K L
  swap
  · have h1 : depletedMass G J K b y L = 0 :=
      Classical.byContradiction fun h => hd (depletedMass_disjoint _ _ _ _ _ _ h).symm
    have h2 : depletedMass G J L a x K = 0 :=
      Classical.byContradiction fun h => hd (depletedMass_disjoint _ _ _ _ _ _ h)
    rw [h1, h2, mul_zero, mul_zero]
  have hKL : K ⊆ Lᶜ := fun _ h => Set.disjoint_left.mp hd h
  have hLK : L ⊆ Kᶜ := fun _ h => Set.disjoint_left.mp hd.symm h
  have hax : ¬ (a ∈ L ∨ x ∈ L) := not_or.mpr ⟨hKL hk.1,hKL hk.2⟩
  have hby : ¬ (b ∈ K ∨ y ∈ K) := not_or.mpr ⟨hLK hl.1,hLK hl.2⟩
  rw [depletedMass, if_neg hby, depletedMass, if_neg hax,
    clusterMass_factor _ _ _ _ _ hk.1 hk.2,
    clusterMass_factor _ _ _ _ _ hl.1 hl.2,
    clusterMass_factor _ _ _ _ _ hl.1 hl.2,
    clusterMass_factor _ _ _ _ _ hk.1 hk.2]
  simp only [eraseSites_twice, Set.union_eq_right.mpr hKL, Set.union_eq_right.mpr hLK,
    Set.union_comm L K]
  have hK := (Z_pos G _ (eraseSites_nonneg G K J hJ)).ne'
  have hL := (Z_pos G _ (eraseSites_nonneg G L J hJ)).ne'
  have h0 := (Z_pos G J hJ).ne'
  field_simp
  ring

end
end IsingCurrent
