import Ising4D.formal.CutMix

/-!
# Survival, early and late losses on the actual two-current law

An early disconnection may be relaxed for a nonnegative endpoint test.
For the second order comparison its lost mass is controlled by its excess
over complete disconnection. The dual estimate for a late detection
uses the full connection mass and two false positive costs.
-/

namespace IsingCurrent.Detector

noncomputable section

open Finset Endpoint
open scoped Classical

variable {E V Γ : Type*} (G : Bonds E V) (r : V → ℕ) [Fintype E] [Fintype V]
    [LinearOrder V] [AddCommGroup Γ] (J : E → ℝ) (ι : V ↪ Γ) (w : ℝ) (a b : V)

omit [Fintype E] [Fintype V] [LinearOrder V] in
theorem apart_local (R : ℕ) (n m : Counts E) :
    FarApart G a b n m → Local G r R a b n m :=
  fun h p => h (p.relax fun _ he => he.elim)

omit [Fintype V] in
theorem pairEvent_mono (x y : V) (hJ : ∀ e, 0 ≤ J e) (P Q : Event E)
    (h : ∀ n m, P n m → Q n m) :
    pairEvent G J a x b y P ≤ pairEvent G J a x b y Q := by
  refine pairW_mono _ _ _ _ _ hJ hJ (eventTest_bound P) (eventTest_bound Q) ?_
  intro n m _ _
  by_cases hp : P n m
  · simp [eventTest,hp,h n m hp]
  · by_cases hq : Q n m <;> simp [eventTest,hp,hq]

theorem signal_mono (hJ : ∀ e, 0 ≤ J e) (P Q : Event E)
    (h : ∀ n m, P n m → Q n m) (f : Γ → ℝ) (hf : ∀ v, 0 ≤ f v) :
    signal G J ι w a b P f ≤ signal G J ι w a b Q f := by
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pairEvent_mono G J a b x y hJ P Q h) (sq_nonneg _)) (hf _)

theorem massAt_mono (hJ : ∀ e, 0 ≤ J e) (P Q : Event E)
    (h : ∀ n m, P n m → Q n m) : massAt G J w a b P ≤ massAt G J w a b Q :=
  sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (pairEvent_mono G J a b x y hJ P Q h) (sq_nonneg _)

theorem massAt_split (P Q : Event E) (h : ∀ n m, Q n m → P n m) :
    massAt G J w a b (avoid P Q) + massAt G J w a b Q = massAt G J w a b P := by
  simp only [massAt,← sum_add_distrib,← mul_add]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => congrArg _ ?_
  unfold pairEvent
  rw [← pairW_add _ _ _ _ _ _ _ (eventTest_bound _) (eventTest_bound _)]
  refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
  by_cases hq : Q n m
  · simp [eventTest,avoid,hq,h n m hq]
  · by_cases hp : P n m <;> simp [eventTest,avoid,hq,hp]

theorem massAt_union (hJ : ∀ e, 0 ≤ J e) (P Q : Event E) :
    massAt G J w a b (fun n m => P n m ∨ Q n m) ≤
    massAt G J w a b P + massAt G J w a b Q := by
  simp only [massAt,← sum_add_distrib,← mul_add]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (pairEvent_union G J a x b y hJ P Q) (sq_nonneg _)

theorem massAt_apart :
    massAt G J w a b (FarApart G a b) = apart G J ι w a b (fun _ => 1) := by
  rw [← signal_one G J ι,signal_apart]

/-- The actual lost mass is bounded by the excess over full disconnection.
The auxiliary event may be an earlier disconnection or the sure event. -/
theorem local_loss (hJ : ∀ e, 0 ≤ J e) (P : Event E) (R : ℕ)
    (h : ∀ n m, Local G r R a b n m → P n m) :
    massAt G J w a b (avoid P (Local G r R a b)) ≤
      massAt G J w a b P - apart G J ι w a b (fun _ => 1) := by
  rw [le_sub_iff_add_le,← massAt_apart G J ι]
  exact (add_le_add le_rfl (massAt_mono G J w a b hJ _ _
    (apart_local G r a b R))).trans_eq (massAt_split G J w a b P _ h)

/-- A one-sided estimate for the early cut. It does not condition on
the early event, and the test may depend jointly on the terminal labels. -/
theorem early_bound (hr : Height G r) {s N : ℕ} (ha : r a ≤ N) (hb : r b ≤ N)
    (hJ : ∀ e, 0 ≤ J e) (hm : total G J ι w a b (fun _ => 1) ≤ 1)
    {δ : ℝ} (h : PairMix G r J w a b s N δ)
    (f : Γ → ℝ) (hf : ∀ v, 0 ≤ f v) (hf' : ∀ v, f v ≤ 1) :
    apart G J ι w a b f ≤ massAt G J w a b (Local G r s a b) * total G J ι w a b f +
      (δ + 2 * unread G r J w a b N) := by
  have hs := PairMix.signals G r J ι w hr ha hb hJ hm h (Local G r s a b) sure
    (uses_local G r s s a b le_rfl) (uses_sure _) f
    (fun v => by rw [abs_of_nonneg (hf v)]; exact hf' v)
  have he (P : Event E) : both P sure = P := by funext n m; simp [both,sure]
  rw [he,signal_sure,add_assoc,← two_mul] at hs
  rw [← signal_apart,add_comm]
  exact (signal_mono G J ι w a b hJ _ _ (apart_local G r a b s) f hf).trans
    (sub_le_iff_le_add.mp (le_abs_self _ |>.trans hs))

/-- The same off-source bound on each of the two complementary graphs
controls all false positives of a detector, regardless of the terminal pair. -/
theorem exterior_cost (hr : Height G r) (C : Cut) (hg : 4*C.m ≤ C.l)
    (hJ : ∀ e, 0 ≤ J e) (hm : total G J ι w a b (fun _ => 1) ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ K : Set V, offCost G (eraseSites G K J) r C a ≤ δ)
    (hb : ∀ K : Set V, offCost G (eraseSites G K J) r C b ≤ δ) :
    massAt G J w a b (Exterior G r C) ≤
      1 - apart G J ι w a b (fun _ => 1) + 2*δ := by
  let P : Event E := fun n _ => Stray G r C a n
  let Q : Event E := fun _ m => Stray G r C b m
  let A := FarApart G a b
  have he (n m) (h : Exterior G r C n m) :
      opposite A n m ∨ (P n m ∨ Q n m) := by
    by_cases hs : A n m
    · exact Or.inr (false_positive G r C a b n m h hs)
    · exact Or.inl hs
  have hfalse : massAt G J w a b (fun n m => P n m ∨ Q n m) ≤ 2*δ := by
    apply le_trans _ (mul_le_of_le_one_left (by positivity : 0 ≤ 2*δ) hm)
    simp only [massAt,total,sum_mul,mul_one]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg w)
    apply (pairEvent_union G J a x b y hJ P Q).trans
    rw [pairEvent_first G J a x b y (Stray G r C a),
      pairEvent_second G J a x b y (Stray G r C b)]
    exact (add_le_add
      (mul_le_mul_of_nonneg_right (stray_bound G J r hr C hg a x hJ ha)
        (correlation_nonneg G J _ hJ))
      (mul_le_mul_of_nonneg_left (stray_bound G J r hr C hg b y hJ hb)
        (correlation_nonneg G J _ hJ))).trans_eq (by ring)
  refine (massAt_mono G J w a b hJ _ _ he).trans ((massAt_union G J w a b hJ _ _).trans
    (add_le_add ?_ hfalse))
  rw [← massAt_apart G J ι,le_sub_iff_add_le,add_comm,massAt_compl G J ι]
  exact hm
/-- A single-colour error with its own, still unnormalised terminal sum. -/
def detourMass (C D : Cut) : ℝ :=
  ∑ x, w * detour G r J C D a x

theorem detourMass_nonneg (C D : Cut) (hJ : ∀ e, 0 ≤ J e) (hw : 0 ≤ w) :
    0 ≤ detourMass G r J w a C D := by
  apply sum_nonneg
  intro x _
  apply mul_nonneg hw
  rw [detour,observe_eq_tsum]
  refine tsum_nonneg fun n => mul_nonneg (W_nonneg G J _ hJ _) ?_
  unfold oneIf
  split <;> simp

/-- The two middles and two false positives have relative bounds before
the endpoint sums. The path estimates can be supplied after summing just
the one colour that detours. -/
theorem bad_cost (hr : Height G r) (C D : Cut) (hg : 4*C.m ≤ C.l)
    (hJ : ∀ e, 0 ≤ J e) (hw : 0 ≤ w)
    (ha : row G J w a ≤ 1) (hb : row G J w b ≤ 1)
    {δ ε η : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hf : ∀ K : Set V, offCost G (eraseSites G K J) r C a ≤ δ)
    (hf' : ∀ K : Set V, offCost G (eraseSites G K J) r C b ≤ δ)
    (hc : ∀ x y, middleCost G r J C a x b y ≤
      correlation G J (pair a x) * correlation G J (pair b y) * ε)
    (hd : ∀ x y, middleCost G r J D a x b y ≤
      correlation G J (pair a x) * correlation G J (pair b y) * η) :
    massAt G J w a b (Bad G r C D a b) ≤
      2*δ + ε + η + detourMass G r J w a C D + detourMass G r J w b C D := by
  have hb' : 0 ≤ row G J w b := sum_nonneg fun _ _ =>
    mul_nonneg hw (correlation_nonneg _ _ _ hJ)
  apply le_trans _ (add_le_add (add_le_add
    (mul_le_of_le_one_left (by positivity : 0 ≤ 2*δ+ε+η) (mul_le_one₀ ha hb' hb))
    (mul_le_of_le_one_right (detourMass_nonneg G r J w a C D hJ hw) hb))
    (mul_le_of_le_one_left (detourMass_nonneg G r J w b C D hJ hw) ha))
  simp only [massAt,row,detourMass,sum_mul]
  simp only [mul_sum,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  have h := pairEvent_bad G r J hr C D hg a x b y hJ hf hf'
  have ht := h.trans (add_le_add (add_le_add le_rfl (hc x y)) (hd x y))
  exact (mul_le_mul_of_nonneg_left ht (sq_nonneg w)).trans_eq (by ring)

end
end IsingCurrent.Detector
