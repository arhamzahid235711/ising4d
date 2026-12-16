import Ising4D.formal.ClusterExchange

/-!
# Adding an exterior source while retaining a component

Fix the second current. Switch a source B between the first current and an
auxiliary current on the complement of K. The event that the p-component
is K reads only the incident counts of the first current. On that event
the outer restriction of the first current supplies the reverse toggle.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset
open scoped Classical

variable {E V : Type*} [Fintype E] [DecidableEq V]

theorem outside_movable (G : Bonds E V) (A B : Bits V) (K : Set V) (p : V)
    (hcut : cut (· ∈ K) (A+B) = A)
    (m n q : Counts E) (hn : G.boundary n = A+B) (hK : cluster G (m+n) p = K) :
    Movable G (incident G K) (fun _ => False) B (n+q) := by
  have hc : ClosedFor G (m+n) (fun _ => False) (· ∈ K) := by
    rw [← hK]
    exact localCluster_closed G (m+n) _ p
  have hb := boundary_keepAt G K n (hc.mono le_add_self)
  rw [hn, hcut] at hb
  apply (movable_iff_counts _ _ _ _ _).mpr
  refine ⟨keepAt G K 0 n, ?_, ?_, ?_, fun _ h => h.elim⟩
  · exact le_trans ((show keepAt G K 0 n ≤ keepAt G K n 0 + keepAt G K 0 n from
      le_add_self).trans_eq (keepAt_sum G K n)) le_self_add
  · apply add_left_cancel (a := A)
    conv_lhs => lhs; rw [← hb]
    rw [← Bonds.boundary_add, keepAt_sum, hn]
  · intro e he
    simp [keepAt,replaceOn,he]

theorem pairW_first (G : Bonds E V) (J L : E → ℝ) (A B : Bits V) (f : Counts E → ℝ)
    {M : ℝ} (hf : ∀ n, |f n| ≤ M) :
    pairW G J L A B (fun n _ => f n) =
      (∑' n, W G J A n * f n) * correlation G L B := by
  rw [pairW_iterated _ _ _ _ _ _ (fun n _ => hf n), ← tsum_mul_right]
  refine tsum_congr fun n => ?_
  rw [tsum_mul_right, tsum_W]
  ac_rfl

theorem outside_switch (G : Bonds E V) (J : E → ℝ) (A B : Bits V)
    (K : Set V) (p : V) (hcut : cut (· ∈ K) (A+B) = A) (m : Counts E)
    (hJ : ∀ e, 0 ≤ J e) :
    (∑' n, W G J (A+B) n * onTotal (fun N => cluster G N p = K) (fun _ _ => 1) m n) =
    (∑' n, W G J A n * onTotal (fun N => cluster G N p = K) (fun _ _ => 1) m n) *
      correlation G (eraseSites G K J) B := by
  let L := eraseSites G K J
  let I := incident G K
  let P := Movable G I (fun _ => False) B
  let f := onTotal (fun N => cluster G N p = K) (fun _ _ => 1) m
  have hf (n) : |f n| ≤ 1 := onTotal_one_bound _ _ _
  have hr (n n' : Counts E) (h : ∀ e, I e → n e = n' e) : f n = f n' := by
    have hc (e) (he : incident G K e) : (m+n) e = (m+n') e := by
      rw [Pi.add_apply, Pi.add_apply, h e he]
    have he : cluster G (m+n) p = K ↔ cluster G (m+n') p = K :=
      ⟨cluster_eq_of_incident G K p _ _ hc,
       cluster_eq_of_incident G K p _ _ (fun e he => (hc e he).symm)⟩
    exact if_congr he rfl rfl
  have sw := fixed_edge_switch G J L I A B B P (fun _ n => f n)
    (fun e he => by simp [L,eraseSites,eraseBonds,replaceOn,show ¬incident G K e from he])
    (fun _ => hr) (fun _ => hf) (fun _ h => h)
  have hz : B+B = 0 := by simpa using CurrentSwitch.add_cancel 0 B
  rw [hz] at sw
  have hs : pairW G J L A B (onTotal P (fun n _ => f n)) =
      pairW G J L A B (fun n _ => f n) := by
    unfold pairW pairRaw
    congr 1
    refine tsum_congr fun ⟨n,q⟩ => ?_
    by_cases hq : mass G L B q = 0
    · simp [pairTerm,hq]
    obtain ⟨hb,he⟩ := mass_supported _ _ _ _ hq
    have hp : P (n+q) := (movable_iff_counts _ _ _ _ _).mpr
      ⟨q, le_add_self, hb,
        fun e h => he e (by simp [L,eraseSites,eraseBonds,replaceOn,show incident G K e from h]),
        fun _ h => h.elim⟩
    simp only [pairTerm, onTotal, if_pos hp]
  have ht : pairW G J L (A+B) 0 (onTotal P (fun n _ => f n)) =
      pairW G J L (A+B) 0 (fun n _ => f n) := by
    refine pairW_congr_sources _ _ _ _ _ fun n q hn _ => ?_
    by_cases hk : cluster G (m+n) p = K
    · exact if_pos (outside_movable G A B K p hcut m n q hn hk)
    · simp [onTotal,f,hk]
  have h := hs.symm.trans (sw.trans ht)
  rw [pairW_first _ _ _ _ _ _ hf, pairW_first _ _ _ _ _ _ hf,
    correlation_zero G L (eraseSites_nonneg G K J hJ), mul_one] at h
  exact h.symm

/-- Each of A and B may contain any number of sources.
The sole geometric requirement is that A be the part inside K. -/
theorem eventMass_outside_general (G : Bonds E V) (J : E → ℝ) (A B : Bits V)
    (K : Set V) (p : V) (hcut : cut (· ∈ K) (A+B) = A) (hJ : ∀ e, 0 ≤ J e) :
    eventMass G J (A+B) 0 (fun N => cluster G N p = K) =
      eventMass G J A 0 (fun N => cluster G N p = K) * correlation G (eraseSites G K J) B := by
  rw [eventMass_swap G J (A+B) 0, eventMass_swap G J A 0]
  unfold eventMass
  rw [pairW_iterated _ _ _ _ _ _ (onTotal_one_bound _),
    pairW_iterated _ _ _ _ _ _ (onTotal_one_bound _), ← tsum_mul_right]
  refine tsum_congr fun m => ?_
  rw [outside_switch G J A B K p hcut m hJ, mul_assoc]

theorem eventMass_outside (G : Bonds E V) (J : E → ℝ) (p s : V) (K : Set V) (B : Bits V)
    (hp : p ∈ K) (hs : s ∈ K) (hB : cut (· ∈ K) B = 0) (hJ : ∀ e, 0 ≤ J e) :
    eventMass G J (pair p s + B) 0 (fun N => cluster G N p = K) =
      clusterMass G J p s K * correlation G (eraseSites G K J) B := by
  refine eventMass_outside_general _ _ _ _ _ _ ?_ hJ
  have h : cut (· ∈ K) (pair p s + B) =
      cut (· ∈ K) (pair p s) + cut (· ∈ K) B := by
    funext v
    by_cases hv : v ∈ K <;> simp [cut,hv]
  rw [h,cut_covers_pair _ hp hs, hB, add_zero]

end
end IsingCurrent
