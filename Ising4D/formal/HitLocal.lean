import Ising4D.formal.HitDetector

/-!
# Local inverse and exterior covariance for a retained hit

Use the actual joint distribution of the full component, the local
component and the exterior hit detector. Both exceptional masses and
the earlier hit remain unnormalised. The two quantitative inputs are
an upper bound on the local reciprocal and a covariance bound for a
bounded local and exterior test. The final statement includes the
exceptional marks before summing over the independent first arm.
-/

namespace IsingCurrent.HitLocal

open Finset CurrentSwitch Ordered ConnectedHit Simultaneous HitSquare HitDetector Detector
open scoped Classical
noncomputable section

variable {V E : Type*}

/-- Read the full and local components of v and one exterior event. -/
abbrev View (V : Type*) := Set V × Set V × Bool

def read (G : Bonds E V) (v : V) (I : E → Prop) (D : Counts E → Prop)
    (N : Counts E) : View V :=
  (cluster G N v, localCluster G N I v, decide (D N))

def lamp (s : View V) : ℝ := if s.2.2 then 1 else 0

theorem lamp_nonneg (s : View V) : 0 ≤ lamp s := by
  unfold lamp
  split <;> simp

variable [Fintype V]

/-- The second pair is independent and is used only locally. -/
def localPrice (W : View V → ℝ) (s : View V) : ℝ :=
  ∑ t, W t * price s.2.1 t.2.1

theorem localPrice_bounds {W : View V → ℝ} (hW : ∀ s, 0 ≤ W s) (s : View V) :
    0 ≤ localPrice W s ∧ localPrice W s ≤ ∑ t, W t := by
  exact ⟨sum_nonneg fun t _ => mul_nonneg (hW t) (price_bounds _ _).1,
    sum_le_sum fun t _ => mul_le_of_le_one_right (hW t) (price_bounds _ _).2⟩

theorem localPrice_reads (G : Bonds E V) (v : V) (I : E → Prop) (D : Counts E → Prop)
    (W : View V → ℝ) (N M : Counts E) (he : ∀ e, ¬ I e → N e = M e) :
    localPrice W (read G v I D N) = localPrice W (read G v I D M) := by
  have heq : localCluster G N I v = localCluster G M I v := by
    ext x
    constructor
    · intro p S hs
      exact p S (fun e hn hi => hs e ((he e hi) ▸ hn) hi)
    · intro p S hs
      exact p S (fun e hm hi => hs e ((he e hi).symm ▸ hm) hi)
  simp only [localPrice,read,heq]

def detected (U : View V → ℝ) : ℝ := ∑ s, U s * lamp s

def joint (U W : View V → ℝ) : ℝ := ∑ s, U s * lamp s * localPrice W s

/-- A one-sided version of the ordinary covariance estimate. In the
probability normalisation an error δ gives τ = δ (∑ U) (∑ W). -/
def Mixing (U W : View V → ℝ) (τ : ℝ) : Prop :=
  (∑ s, U s) * joint U W ≤ detected U * (∑ s, U s * localPrice W s) + (∑ s, U s) * τ

/-- The mean upper bound, with g including the mass of the second pair. -/
def Inverse (U W : View V → ℝ) (g : ℝ) : Prop :=
  (∑ s, U s * localPrice W s) ≤ (∑ s, U s) * g

theorem mix_inverse {U W : View V → ℝ} (hU : ∀ s, 0 ≤ U s)
    {g τ : ℝ} (ht : 0 ≤ τ) (hm : Mixing U W τ) (hi : Inverse U W g) :
    joint U W ≤ g * detected U + τ := by
  have hu := sum_nonneg (s := univ) fun s _ => hU s
  rcases hu.eq_or_lt with h0|hp
  · have hz (s : View V) : U s = 0 :=
      le_antisymm ((single_le_sum (f := U) (fun t _ => hU t) (mem_univ s)).trans_eq h0.symm) (hU s)
    simpa only [joint,detected,hz,zero_mul,sum_const_zero,mul_zero,zero_add] using ht
  have hd : 0 ≤ detected U := sum_nonneg fun s _ => mul_nonneg (hU s) (lamp_nonneg s)
  have hf := mul_le_mul_of_nonneg_left hi hd
  apply le_of_mul_le_mul_left _ hp
  unfold Mixing at hm
  linarith only [hm,hf]

variable [Fintype E] [DecidableEq V] (G : Bonds E V) (J : E → ℝ)

/-- This finite statistic is evaluated in the two currents from v. -/
def law (h : V → ℝ) (c v : V) (I : E → Prop) (D : Counts E → Prop) (s : View V) : ℝ :=
  ∑ x, h x * eventMass G J (pair v c) (pair v x) (fun N => read G v I D N = s)

theorem law_nonneg (h : V → ℝ) (c v : V) (I : E → Prop) (D : Counts E → Prop)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (s : View V) :
    0 ≤ law G J h c v I D s :=
  sum_nonneg fun x _ => mul_nonneg (hh x) (eventMass_nonneg G J _ _ _ hJ)

theorem law_support (h : V → ℝ) (c v : V) (I : E → Prop) (D : Counts E → Prop)
    (s : View V) (hs : law G J h c v I D s ≠ 0) :
    ∃ N, read G v I D N = s := by
  by_contra! H
  apply hs
  exact sum_eq_zero fun x _ => mul_eq_zero_of_right _ (eventMass_zero _ _ _ _
    fun n m _ _ => H (n+m))

theorem law_stat (h : V → ℝ) (c v : V) (I : E → Prop) (D : Counts E → Prop)
    (f : View V → ℝ) :
    ∑ s, law G J h c v I D s * f s =
      ∑ x, h x * pairW G J J (pair v c) (pair v x) (fun n m => f (read G v I D (n+m))) := by
  simp only [law,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [pairW_by_total G J _ _ (read G v I D) f,mul_sum]
  exact sum_congr rfl fun s _ => mul_assoc _ _ _

theorem law_full (h : V → ℝ) (c v : V) (I : E → Prop) (D : Counts E → Prop)
    (f : Set V → ℝ) :
    ∑ P, switched G J h c v P * f P = ∑ s, law G J h c v I D s * f s.1 := by
  rw [law_stat G J _ _ _ _ _ (fun s => f s.1)]
  simp only [switched,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  change _ = h x * pairW G J J (pair v c) (pair v x) (fun n m => f (cluster G (n+m) v))
  rw [pairW_by_total G J _ _ (fun N => cluster G N v) f,mul_sum]
  exact sum_congr rfl fun P _ => mul_assoc _ _ _

theorem law_sum (h : V → ℝ) (c v : V) (I : E → Prop) (D : Counts E → Prop) :
    ∑ s, law G J h c v I D s = ∑ P, switched G J h c v P := by
  simpa only [mul_one] using (law_full G J h c v I D (fun _ => 1)).symm

theorem law_event (h : V → ℝ) (c v : V) (I : E → Prop) (D : Counts E → Prop) :
    detected (law G J h c v I D) = event G J h c v D := by
  rw [detected,law_stat]
  refine sum_congr rfl fun x _ => congrArg (h x * ·) ?_
  refine pairW_congr_sources G J J _ _ fun n m _ _ => ?_
  simp [read,lamp,onTotal]

theorem mark_lift (h k : V → ℝ) (c a v : V) (I : E → Prop)
    (D : Counts E → Prop) (K : Set V) :
    mark (switched G J h c v) (switched G J k a v) K =
    ∑ s, law G J h c v I D s * flag s.1 K * ∑ t, law G J k a v I D t * price s.1 t.1 := by
  unfold mark
  simp_rw [law_full G J k a v I D]
  simp only [mul_assoc]
  exact law_full G J h c v I D (fun P => flag P K * ∑ t, law G J k a v I D t * price P t.1)

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem flag_read (v : V) (I : E → Prop) (D : Counts E → Prop) (K : Set V)
    (hD : ∀ N, realHit G v K N → D N) (N : Counts E) :
    flag (read G v I D N).1 K ≤ lamp (read G v I D N) := by
  by_cases hd : Disjoint K (cluster G N v)
  · exact (show flag (read G v I D N).1 K = 0 by simp [read,flag,hd]).le.trans
      (lamp_nonneg _)
  · have h : D N := hD N ((cover_iff G K N v).mpr fun h => hd h.symm)
    simp [read,flag,hd,lamp,h]

omit [Fintype E] [DecidableEq V] in
theorem price_read (v : V) (I : E → Prop) (D : Counts E → Prop) (N M : Counts E) :
    price (read G v I D N).1 (read G v I D M).1 ≤
      price (read G v I D N).2.1 (read G v I D M).2.1 := by
  refine price_local ?_ ?_ ?_
  · exact fun _ p => Joins.relax p (fun _ he => he.elim)
  · exact fun _ p => Joins.relax p (fun _ he => he.elim)
  · exact Set.not_disjoint_iff.mpr ⟨v,Joins.refl _ _ _ _,Joins.refl _ _ _ _⟩

/-- Both hits survive at this stage. Only the price and the detector
have been enlarged. No estimate of the earlier hit is needed here. -/
theorem mark_local (h k : V → ℝ) (c a v : V) (I : E → Prop)
    (D : Counts E → Prop) (K : Set V) (hD : ∀ N, realHit G v K N → D N)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ x, 0 ≤ k x) :
    mark (switched G J h c v) (switched G J k a v) K ≤
      joint (law G J h c v I D) (law G J k a v I D) := by
  rw [mark_lift G J h k c a v I D,joint]
  refine sum_le_sum fun s _ => ?_
  by_cases hs : law G J h c v I D s = 0
  · simp [hs]
  obtain ⟨N,rfl⟩ := law_support G J h c v I D s hs
  have hu := law_nonneg G J h c v I D hJ hh
  have hw := law_nonneg G J k a v I D hJ hk
  refine mul_le_mul (mul_le_mul_of_nonneg_left (flag_read G v I D K hD N) (hu _)) ?_
    (sum_nonneg fun t _ => mul_nonneg (hw t) (price_bounds _ _).1)
    (mul_nonneg (hu _) (lamp_nonneg _))
  refine sum_le_sum fun t _ => ?_
  by_cases ht : law G J k a v I D t = 0
  · simp [ht]
  obtain ⟨M,rfl⟩ := law_support G J k a v I D t ht
  exact mul_le_mul_of_nonneg_left (price_read G v I D N M) (hw _)

theorem retained (h k : V → ℝ) (c a v : V) (I : E → Prop)
    (r : V → ℕ) (K : Set V) (d R : ℕ) (hr : Height G r) (hv : r v ≤ d)
    (hd : d ≤ R) (hK : ∀ y ∈ K, R ≤ r y)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ x, 0 ≤ k x)
    {g τ : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ τ)
    (hm : Mixing (law G J h c v I (detects G r d K)) (law G J k a v I (detects G r d K)) τ)
    (hi : Inverse (law G J h c v I (detects G r d K)) (law G J k a v I (detects G r d K)) g) :
    mark (switched G J h c v) (switched G J k a v) K ≤
      g * previous (switched G J h c v) K +
        (g * sphereCost G r J d R * ∑ P, switched G J h c v P) + τ := by
  have hD := detects_true G r v K d hr hv (fun y hy => hd.trans (hK y hy))
  have hm' := mix_inverse (law_nonneg G J h c v _ _ hJ hh) ht hm hi
  rw [law_event] at hm'
  refine (mark_local G J h k c a v I _ K hD hJ hh hk).trans (hm'.trans ?_)
  have he := event_bound G r J h c v K d R hr hd hK hJ hh
  refine add_le_add ((mul_le_mul_of_nonneg_left he hg).trans_eq ?_) le_rfl
  ring

def markError (h k g : V → ℝ) (c a : V) (r : V → V → ℕ) (d R : ℕ)
    (good : V → Set V → Prop) (τ : V → Set V → ℝ) (v : V) (K : Set V) : ℝ :=
  if good v K then
    g v * sphereCost G (r v) J d R * (correlation G J (pair c v) * amount G J h v ∅) + τ v K
  else
    correlation G J (pair c v) * amount G J h v ∅ *
      (correlation G J (pair a v) * amount G J k v ∅)

/-- A finite version of eq:quadraticsquare. For retained marks, only
the local first reciprocal mean and one exterior covariance bound
are needed. All other marks pay the original two-point masses. -/
theorem current_estimate (h k g : V → ℝ) (c a : V) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ x, 0 ≤ h x) (hk : ∀ x, 0 ≤ k x) (hg : ∀ v, 0 ≤ g v) {L M : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hrow : ∀ v, amount G J h v ∅ ≤ M)
    (hc : leaf G J g c ≤ L) (hl : ∀ v, 0 < g v → leaf G J g v ≤ L)
    (I : V → E → Prop) (r : V → V → ℕ) (d R : ℕ)
    (hr : ∀ v, Height G (r v)) (hv : ∀ v, r v v ≤ d) (hd : d ≤ R)
    (good : V → Set V → Prop) (τ : V → Set V → ℝ)
    (hK : ∀ v K, good v K → ∀ y ∈ K, R ≤ r v y)
    (ht : ∀ v K, good v K → 0 ≤ τ v K)
    (hm : ∀ v K, good v K → Mixing (law G J h c v (I v) (detects G (r v) d K))
        (law G J k a v (I v) (detects G (r v) d K)) (τ v K))
    (hi : ∀ v K, good v K → Inverse (law G J h c v (I v) (detects G (r v) d K))
        (law G J k a v (I v) (detects G (r v) d K)) (g v)) :
    square (armLaw G J h c) (armLaw G J k a) ≤ 2 * M * L ^ 2 +
      2 * errors (armLaw G J k a) (markError G J h k g c a r d R good τ) := by
  refine current_square G J h k g c a hJ hh hk hg hL hM hrow hc hl _ ?_
  intro v K
  by_cases hs : good v K
  · rw [markError,if_pos hs,← switched_sum,← add_assoc]
    exact retained G J h k c a v (I v) (r v) K d R (hr v) (hv v) hd
      (hK v K hs) hJ hh hk (hg v) (ht v K hs) (hm v K hs) (hi v K hs)
  · rw [markError,if_neg hs]
    have h0 : 0 ≤ previous (switched G J h c v) K := sum_nonneg fun P _ =>
      mul_nonneg (switched_nonneg G J h c v hJ hh P) (flag_nonneg P K)
    exact (switched_crude G J h k c a v K hJ hh hk).trans
      (le_add_of_nonneg_left (mul_nonneg (hg v) h0))

end
end IsingCurrent.HitLocal
