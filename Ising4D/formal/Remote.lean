import Ising4D.formal.Adaptive
import Mathlib.Tactic.Ring

/-!
# Exchange of remote sources between two different graphs

The finite-graph comparison underlying eq:remoteexchange. The two coupling
functions can differ throughout the exterior. Under a joint test the error
costs at most twice the full mass of a crossing, times the test bound. No
bound on that geometric mass is assumed in these results.

A second application of adaptive exposure gives the signed product
correction in eq:testremote, with the original source masses throughout.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch

variable {E V : Type*} [Fintype E] [DecidableEq V]

theorem pairW_comm (G : Bonds E V) (J K : E → ℝ) (A B : Bits V)
    (F : Counts E → Counts E → ℝ) :
    pairW G J K A B F = pairW G K J B A (fun n m => F m n) := by
  rw [pairW_eq_tsum, pairW_eq_tsum, ← (Equiv.prodComm (Counts E) (Counts E)).tsum_eq]
  refine tsum_congr fun ⟨n,m⟩ => ?_
  exact congrArg (· * F m n) (mul_comm _ _)

/-- On any total admitting the prescribed toggle, exchange all exterior
counts and both graphs. The denominator is unchanged. -/
theorem graph_exchange (G : Bonds E V) (J K : E → ℝ) (I O : E → Prop)
    (A : Bits V) (P : Counts E → Prop) (F : Counts E → Counts E → Counts E → ℝ)
    (hJK : ∀ e, ¬ O e → J e = K e)
    (hF : Joint I O F) {M : ℝ} (hB : ∀ N n m, |F N n m| ≤ M)
    (hP : ∀ N, P N → Movable G I O A N) :
    pairW G J K A 0 (onTotal P (fun n m => F (n+m) n n)) =
      pairW G K J 0 A (onTotal P (fun n m => F (n+m) n m)) := by
  have sw := weighted_switch G J K I O A 0 A P F
    (fun e _ he => hJK e he) hF hB hP
  have h1 : replaceOn O J K = K := by
    funext e
    by_cases h : O e
    · simp [replaceOn, h]
    · simp [replaceOn, h, hJK e h]
  have h2 : replaceOn O K J = J := by
    funext e
    by_cases h : O e
    · simp [replaceOn, h]
    · simp [replaceOn, h, hJK e h]
  have hz : A + A = 0 := by simpa using CurrentSwitch.add_cancel 0 A
  rw [h1, h2, hz, zero_add] at sw
  rw [pairW, pairW, sw, mul_comm (Z G J 0)]

/-- The omitted totals have the same mass in either order of the two laws
by exchanging every count. The joint test need not be preserved there. -/
theorem graph_exchange_error (G : Bonds E V) (J K : E → ℝ) (I O : E → Prop)
    (A : Bits V) (F : Counts E → Counts E → Counts E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e) (hJK : ∀ e, ¬ O e → J e = K e)
    (hF : Joint I O F) {M : ℝ} (hB : ∀ N n m, |F N n m| ≤ M) :
    |pairW G J K A 0 (fun n m => F (n+m) n n) -
      pairW G K J 0 A (fun n m => F (n+m) n m)| ≤
      2 * M * pairW G J K A 0
        (onTotal (fun N => ¬Movable G I O A N) (fun _ _ => 1)) := by
  let Q := Movable G I O A
  let Bad := fun N => ¬Q N
  have hg := graph_exchange G J K I O A Q F hJK hF hB (fun _ h => h)
  have hb : pairW G K J 0 A (onTotal Bad (fun _ _ => 1)) =
            pairW G J K A 0 (onTotal Bad (fun _ _ => 1)) := by
    rw [pairW_comm]
    refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
    rw [onTotal, onTotal, add_comm m n]
  have hL (n m : Counts E) := hB (n+m) n n
  have hR (n m : Counts E) := hB (n+m) n m
  have hl := pairW_split G J K A 0 (fun _ => True) Q _ hL
  have hr := pairW_split G K J 0 A (fun _ => True) Q _ hR
  have ht (H : Counts E → Counts E → ℝ) : onTotal (fun _ => True) H = H := by
    funext n m
    simp [onTotal]
  simp only [ht, true_and] at hl hr
  rw [hl, hr, hg, add_sub_add_left_eq_sub]
  apply (abs_sub _ _).trans
  apply (add_le_add (pairW_abs_bound G J K A 0 hJ hK Bad _ hL)
    (pairW_abs_bound G K J 0 A hK hJ Bad _ hR)).trans
  rw [hb, mul_assoc, two_mul]

variable [Fintype V]

/-- Exchange entire components of the *sum* that touch R. Every labelled
unit on I is fixed, and every labelled unit on O is exchanged. Either
endpoint can certify incidence to the relevant region. -/
theorem remote_movable (G : Bonds E V) (I O : E → Prop) (L R : V → Prop) (a x : V)
    (hi : ∀ e, I e → L (G.left e) ∨ L (G.right e))
    (ho : ∀ e, O e → R (G.left e) ∨ R (G.right e))
    (ha : R a) (N : Counts E) (hN : G.boundary N = pair a x)
    (hsep : Separated G N L R) : Movable G I O (pair a x) N := by
  classical
  let T := Touch G N R
  have hT := touch_closed G N R
  have hTa : T a := touch_of_mem G N ha
  have hTx : T x := (touch_iff R (source_joined G N a x hN)).mp hTa
  have hinc (u : Copies N) : T (G.left u.1) ↔ T (G.right u.1) :=
    hT u.1 (Nat.zero_lt_of_lt u.2.isLt) (by simp)
  obtain ⟨c, hc⟩ := exists_tally (show N ≤ N from le_rfl)
  have hc' : tally (second c) = 0 := by
    rw [tally_second, hc]
    exact funext fun e => Nat.sub_self (N e)
  refine from_components (G.unroll N) _ _ c T T _
    (closed_unroll G c T (by rw [hc]; exact hT))
    (closed_unroll G (second c) T (hT.mono (by rw [hc']; exact bot_le))) ?_ ?_ ?_
  · intro u hu
    have h : ¬T (G.left u.1) := by
      rcases hi _ hu with hl | hr
      · exact hsep _ hl
      · exact fun h => hsep _ hr ((hinc u).mp h)
    exact ⟨h,h⟩
  · intro u hu
    have h : T (G.left u.1) := by
      rcases ho _ hu with hl | hr
      · exact touch_of_mem G N hl
      · exact (hinc u).mpr (touch_of_mem G N hr)
    exact ⟨h,h⟩
  · have hz : cut T (0 : Bits V) = 0 := by funext v; simp [cut]
    rw [Bonds.unroll_boundary, Bonds.unroll_boundary, hc, hc', hN, Bonds.boundary_zero,
      cut_covers_pair T hTa hTx, hz, add_zero]

/-- Finite-graph joint comparison in eq:remoteexchange. The first term
uses one source current. The second uses an independent sourceless current
on K for the inner data and a source current on J for the exterior data.
The error mass uses the full pair of currents, with no division by a
source correlation. -/
theorem remote_exchange (G : Bonds E V) (J K : E → ℝ) (I O : E → Prop)
    (L R : V → Prop) (a x : V)
    (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e) (hJK : ∀ e, ¬ O e → J e = K e)
    (hi : ∀ e, I e → L (G.left e) ∨ L (G.right e))
    (ho : ∀ e, O e → R (G.left e) ∨ R (G.right e)) (ha : R a)
    (F : Counts E → Counts E → ℝ)
    (hF : ∀ n m n' m', (∀ e, I e → n e = n' e) → (∀ e, O e → m e = m' e) →
      F n m = F n' m') {M : ℝ} (hB : ∀ n m, |F n m| ≤ M) :
    |(∑' n, W G J (pair a x) n * F n n) - pairW G K J 0 (pair a x) F| ≤
      2 * M * pairW G J K (pair a x) 0
        (onTotal (fun N => ¬Separated G N L R) (fun _ _ => 1)) := by
  have he : pairW G J K (pair a x) 0 (fun n _ => F n n) =
      ∑' n, W G J (pair a x) n * F n n := by
    rw [pairW_iterated _ _ _ _ _ _ (fun n _ => hB n n)]
    simp only [tsum_mul_right, tsum_W, correlation_zero _ _ hK, one_mul]
  rw [← he]
  apply (graph_exchange_error G J K I O (pair a x) (fun _ => F)
    hJ hK hJK (fun _ => hF) (fun _ => hB)).trans
  have hM : 0 ≤ M := (abs_nonneg _).trans (hB 0 0)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg zero_le_two hM)
  apply pairW_mono G J K _ _ hJ hK (onTotal_one_bound _) (onTotal_one_bound _)
  intro n m hn hm
  by_cases hs : Separated G (n+m) L R
  · have hN : G.boundary (n+m) = pair a x := by rw [Bonds.boundary_add, hn, hm, add_zero]
    have hp := remote_movable G I O L R a x hi ho ha (n+m) hN hs
    simp [onTotal, hs, hp]
  · simp only [onTotal, if_pos hs]
    split <;> simp

section Exposure

open scoped Classical

omit [Fintype E] [Fintype V] in
private theorem times_bound {F H : Counts E → Counts E → ℝ} {M L : ℝ}
    (hF : ∀ n m, |F n m| ≤ M) (hH : ∀ n m, |H n m| ≤ L) (n m : Counts E) :
    |F n m * H n m| ≤ M * L := by
  rw [abs_mul]
  exact mul_le_mul (hF _ _) (hH _ _) (abs_nonneg _) ((abs_nonneg _).trans (hF n m))

omit [Fintype V] in
theorem abs_remaining_le (G : Bonds E V) (J : E → ℝ) (a x : V)
    (hJ : ∀ e, 0 ≤ J e) (T : Set V) : |remaining G J T a x| ≤ correlation G J (pair a x) := by
  rw [abs_of_nonneg (remaining_nonneg G J _ _ _ hJ)]
  exact remaining_le G J _ _ _ hJ

/-- Both sources avoid the exposed union of sum components. Apply the
adaptive identity twice, with the other avoidance test retained at the
first step and the resulting correlation retained at the second. -/
theorem two_pair_avoidance (G : Bonds E V) (J : E → ℝ) (a x b y : V)
    (S : Counts E → Set V) (f : Counts E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (hs : Exposed G (fun n m => S (n+m)))
    (hc : ∀ N, ClosedFor G N (fun _ => False) (· ∈ S N))
    (hr : ReadsExposed G (fun n m => S (n+m)) (fun n m => f (n+m)))
    {M : ℝ} (hf : ∀ N, |f N| ≤ M) :
    pairW G J J (pair a x) (pair b y)
      (onTotal (fun N => a ∉ S N ∧ b ∉ S N) (fun n m => f (n+m))) =
    pairW G J J 0 0 (fun n m =>
      f (n+m) * remaining G J (S (n+m)) a x * remaining G J (S (n+m)) b y) := by
  let C := fun n m => S (n+m)
  let U := fun n m => if b ∈ S (n+m) then 0 else f (n+m)
  let V' := fun n m => f (n+m) * remaining G J (S (n+m)) a x
  have hu : ReadsExposed G C U := by
    intro n m m' h
    simp only [U, hs n m m' h, hr n m m' h]
  have huv (n m : Counts E) : |U n m| ≤ M := by
    unfold U
    split
    · exact abs_zero.trans_le ((abs_nonneg _).trans (hf (n+m)))
    · exact hf _
  have hv : ReadsExposed G C V' := by
    intro n m m' h
    simp only [V', hs n m m' h, hr n m m' h]
  have hvv := times_bound (F := fun n m => f (n+m)) (fun n m => hf (n+m))
    (H := fun n m => remaining G J (S (n+m)) a x)
    (fun n m => abs_remaining_le G J a x hJ (S (n+m)))
  have h1 := closed_second_identity G J (pair b y) a x C U hJ hs
    (fun n m => (hc (n+m)).mono le_add_self) hu huv
  have h2 := closed_second_identity G J 0 b y C V' hJ hs
    (fun n m => (hc (n+m)).mono le_add_self) hv hvv
  rw [pairW_comm]
  refine Eq.trans ?_ (h1.symm.trans ?_)
  · refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
    by_cases ha : a ∈ S (n+m) <;> by_cases hb : b ∈ S (n+m) <;>
      simp [onTotal, C, U, add_comm m n, ha, hb]
  · rw [pairW_comm]
    refine Eq.trans ?_ h2.symm
    refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
    by_cases hb : b ∈ S (n+m) <;> simp [C, U, V', add_comm m n, hb]

/-- One source pair on the right. The test may read any counts on the
exposed component, not just its vertex set. -/
theorem right_pair_avoidance (G : Bonds E V) (J : E → ℝ) (b y : V)
    (S : Counts E → Set V) (f : Counts E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (hs : Exposed G (fun n m => S (n+m)))
    (hc : ∀ N, ClosedFor G N (fun _ => False) (· ∈ S N))
    (hr : ReadsExposed G (fun n m => S (n+m)) (fun n m => f (n+m)))
    {M : ℝ} (hf : ∀ N, |f N| ≤ M) :
    pairW G J J 0 (pair b y)
      (onTotal (fun N => b ∉ S N) (fun n m => f (n+m))) =
    pairW G J J 0 0 (fun n m => f (n+m) * remaining G J (S (n+m)) b y) := by
  have h := closed_set_identity G J 0 b y _ _ hJ hs (fun n m => hc (n+m)) hr
    (fun n m => hf (n+m))
  refine Eq.trans ?_ h.symm
  refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
  by_cases hb : b ∈ S (n+m) <;> simp [onTotal, hb]

omit [Fintype V] in
private theorem pairW_onTotal_compl (G : Bonds E V) (J : E → ℝ) (A B : Bits V)
    (P : Counts E → Prop) (F : Counts E → Counts E → ℝ)
    {M : ℝ} (hF : ∀ n m, |F n m| ≤ M) :
    pairW G J J A B (onTotal P F) =
      pairW G J J A B F - pairW G J J A B (onTotal (fun N => ¬P N) F) := by
  rw [← pairW_difference G J J A B _ _ hF (onTotal_bound _ hF)]
  refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
  by_cases h : P (n+m) <;> simp [onTotal, h]

omit [Fintype V] in
private theorem pairW_delta (G : Bonds E V) (J : E → ℝ)
    (F R : Counts E → Counts E → ℝ) (u : ℝ) {L M : ℝ}
    (hF : ∀ n m, |F n m| ≤ L) (hR : ∀ n m, |R n m| ≤ M) :
    pairW G J J 0 0 (fun n m => F n m * (u - R n m)) =
      pairW G J J 0 0 F * u - pairW G J J 0 0 (fun n m => F n m * R n m) := by
  rw [← pairW_mul_const, ← pairW_difference G J J 0 0 _ _
    (times_bound hF (H := fun _ _ => u) (fun _ _ => le_rfl)) (times_bound hF hR)]
  refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
  exact mul_sub _ _ _

omit [Fintype V] in
private theorem pairW_double_delta (G : Bonds E V) (J : E → ℝ)
    (F R T : Counts E → Counts E → ℝ) (u v : ℝ) {L M P : ℝ}
    (hF : ∀ n m, |F n m| ≤ L) (hR : ∀ n m, |R n m| ≤ M)
    (hT : ∀ n m, |T n m| ≤ P) :
    pairW G J J 0 0 (fun n m => F n m * (u - R n m) * (v - T n m)) =
      (pairW G J J 0 0 F * u - pairW G J J 0 0 (fun n m => F n m * R n m)) * v -
      (pairW G J J 0 0 (fun n m => F n m * T n m) * u -
       pairW G J J 0 0 (fun n m => F n m * R n m * T n m)) := by
  have hd (n m : Counts E) : |u - R n m| ≤ |u| + M :=
    (abs_sub _ _).trans (add_le_add le_rfl (hR _ _))
  rw [pairW_delta G J (fun n m => F n m * (u - R n m)) T v
    (times_bound hF hd) hT, pairW_delta G J F R u hF hR]
  congr 1
  rw [← pairW_mul_const, ← pairW_difference G J J 0 0 _ _
    (times_bound (times_bound hF hT) (H := fun _ _ => u) (fun _ _ => le_rfl))
    (times_bound (times_bound hF hR) hT)]
  refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
  ring

/-- Eq:testremote in unnormalised form. Each single-source term is
multiplied by the other full correlation. The final term has the stated
minus sign, with the two factors evaluated on the same exposed set. -/
theorem test_remote (G : Bonds E V) (J : E → ℝ) (a x b y : V)
    (S : Counts E → Set V) (f : Counts E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (hs : Exposed G (fun n m => S (n+m)))
    (hc : ∀ N, ClosedFor G N (fun _ => False) (· ∈ S N))
    (hr : ReadsExposed G (fun n m => S (n+m)) (fun n m => f (n+m)))
    {M : ℝ} (hf : ∀ N, |f N| ≤ M) :
    let A := pair a x
    let B := pair b y
    let u := correlation G J A
    let v := correlation G J B
    let F := fun n m => f (n+m)
    pairW G J J A B (onTotal (fun N => a ∈ S N ∨ b ∈ S N) F) -
      pairW G J J A 0 (onTotal (fun N => a ∈ S N) F) * v -
      pairW G J J 0 B (onTotal (fun N => b ∈ S N) F) * u =
    pairW G J J A B F - pairW G J J A 0 F * v - pairW G J J 0 B F * u +
      pairW G J J 0 0 F * u * v -
      pairW G J J 0 0 (fun n m => F n m *
        (u - remaining G J (S (n+m)) a x) * (v - remaining G J (S (n+m)) b y)) := by
  dsimp only
  let F := fun n m => f (n+m)
  have hF (n m : Counts E) : |F n m| ≤ M := hf _
  have hAB := two_pair_avoidance G J a x b y S f hJ hs hc hr hf
  have hB := right_pair_avoidance G J b y S f hJ hs hc hr hf
  have hA : pairW G J J (pair a x) 0 (onTotal (fun N => a ∉ S N) F) =
      pairW G J J 0 0 (fun n m => F n m * remaining G J (S (n+m)) a x) := by
    rw [pairW_comm]
    refine Eq.trans ?_ (right_pair_avoidance G J a x S f hJ hs hc hr hf)
    refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
    simp only [onTotal, F, add_comm m n]
  have hnot : (fun N => ¬ (a ∈ S N ∨ b ∈ S N)) = (fun N => a ∉ S N ∧ b ∉ S N) := by
    funext N
    exact propext not_or
  have hD := pairW_double_delta G J F (fun n m => remaining G J (S (n+m)) a x)
    (fun n m => remaining G J (S (n+m)) b y)
    (correlation G J (pair a x)) (correlation G J (pair b y))
    hF (fun n m => abs_remaining_le G J a x hJ (S (n+m)))
    (fun n m => abs_remaining_le G J b y hJ (S (n+m)))
  rw [pairW_onTotal_compl G J (pair a x) (pair b y) _ F hF,
      pairW_onTotal_compl G J (pair a x) 0 _ F hF,
      pairW_onTotal_compl G J 0 (pair b y) _ F hF, hnot, hA, hB, hAB, hD]
  ring

/-- Eq:set-union-hit for any target set T. The event is a hit of the
whole set, counted once regardless of how many sites it contains. -/
theorem set_union_hit (G : Bonds E V) (J : E → ℝ) (a x b y : V) (T : Set V)
    (hJ : ∀ e, 0 ≤ J e) :
    pairW G J J (pair a x) (pair b y)
      (onTotal (fun N => Touch G N (· ∈ T) a ∨ Touch G N (· ∈ T) b) (fun _ _ => 1)) ≤
      pairW G J J (pair a x) 0
        (onTotal (fun N => Touch G N (· ∈ T) a) (fun _ _ => 1)) * correlation G J (pair b y) +
      pairW G J J 0 (pair b y)
        (onTotal (fun N => Touch G N (· ∈ T) b) (fun _ _ => 1)) * correlation G J (pair a x) := by
  let S := fun N => reachFrom G N (fun _ => False) T
  have hs : Exposed G (fun n m => S (n+m)) :=
    reachFrom_exposed G (fun _ => False) id (fun _ _ => T) (fun _ _ _ _ => rfl)
  have hc (N : Counts E) : ClosedFor G N (fun _ => False) (· ∈ S N) :=
    reachFrom_closed G N _ T
  have h := test_remote G J a x b y S (fun _ => 1) hJ hs hc (fun _ _ _ _ => rfl)
    (fun _ => le_of_eq abs_one)
  have ht (N : Counts E) (v : V) : Touch G N (· ∈ T) v ↔ v ∈ S N := by
    constructor
    · rintro ⟨z,hz,hv⟩
      exact ⟨z,hz,hv.symm⟩
    · rintro ⟨z,hz,hv⟩
      exact ⟨z,hz,hv.symm⟩
  have hn : 0 ≤ pairW G J J 0 0 (fun n m =>
      (correlation G J (pair a x) - remaining G J (S (n+m)) a x) *
      (correlation G J (pair b y) - remaining G J (S (n+m)) b y)) := by
    rw [pairW_eq_tsum]
    refine tsum_nonneg fun p => mul_nonneg
      (mul_nonneg (W_nonneg G J 0 hJ _) (W_nonneg G J 0 hJ _)) ?_
    exact mul_nonneg (sub_nonneg.mpr (remaining_le _ _ _ _ _ hJ))
      (sub_nonneg.mpr (remaining_le _ _ _ _ _ hJ))
  simp only [pairW_one, correlation_zero _ _ hJ, one_mul, mul_one] at h
  simp only [ht]
  apply sub_nonpos.mp
  rw [sub_add_eq_sub_sub, h]
  apply le_trans _ (neg_nonpos.mpr hn)
  exact le_of_eq (by ring)

end Exposure
end
end IsingCurrent
