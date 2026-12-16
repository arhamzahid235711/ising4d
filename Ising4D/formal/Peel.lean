import Ising4D.formal.Remote
import Ising4D.formal.Observe
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Removing sources on explored components

The single-current comparison in lem:peel keeps the exact correlation
on the complement of every component meeting the tested set. The local
variation bounds are relative to the original source masses. Consequently
they can be applied before dividing by correlations which may be small or
zero. The two-current application allows an arbitrary joint test.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset
open scoped Classical

variable {E V : Type*}

/-- The union of all components meeting S, including isolated seed vertices. -/
def swept (G : Bonds E V) (S : Set V) (m : Counts E) : Set V :=
  reachFrom G m (fun _ => False) S

theorem mem_swept (G : Bonds E V) (S : Set V) (m : Counts E) (a : V) :
    a ∈ swept G S m ↔ Touch G m (· ∈ S) a := by
  constructor
  · rintro ⟨v,hv,h⟩
    exact ⟨v,hv,h.symm⟩
  · rintro ⟨v,hv,h⟩
    exact ⟨v,hv,h.symm⟩

/-- F is determined by all counts on bonds incident to the swept set. -/
def ReadsSwept (G : Bonds E V) (S : Set V) (F : Counts E → ℝ) : Prop :=
  ∀ m m', (∀ e, incident G (swept G S m) e → m e = m' e) → F m = F m'

theorem readsSwept_of_observes (G : Bonds E V) (S : Set V) (F : Counts E → ℝ)
    (h : Observes (incident G S) F) : ReadsSwept G S F := by
  intro m m' he
  have hsub : S ⊆ swept G S m := fun v hv => ⟨v,hv,Joins.refl _ _ _ _⟩
  exact h _ _ fun e hi => he e (hi.imp (fun z => hsub z) (fun z => hsub z))

private theorem abs_product {F H : Counts E → ℝ} {L R : ℝ}
    (hF : ∀ n, |F n| ≤ L) (hH : ∀ n, |H n| ≤ R) (n : Counts E) :
    |F n * H n| ≤ L * R := by
  rw [abs_mul]
  exact mul_le_mul (hF _) (hH _) (abs_nonneg _) ((abs_nonneg _).trans (hF n))

private theorem subset_bound (P : Counts E → Prop) {F : Counts E → ℝ} {M : ℝ}
    (hF : ∀ n, |F n| ≤ M) (n : Counts E) :
    |if P n then 0 else F n| ≤ M := by
  split
  · exact abs_zero.trans_le ((abs_nonneg _).trans (hF n))
  · exact hF _

variable [Fintype E] [DecidableEq V]

theorem pairW_observe (G : Bonds E V) (J K : E → ℝ) (A B : Bits V)
    (F : Counts E → Counts E → ℝ) {M : ℝ} (hF : ∀ n m, |F n m| ≤ M) :
    pairW G J K A B F = observe G J A (fun n => observe G K B (F n)) := by
  rw [pairW_iterated G J K A B F hF]
  simp only [observe_eq_tsum]

theorem pairW_right_observe (G : Bonds E V) (J K : E → ℝ) (B : Bits V)
    (F : Counts E → ℝ) (hJ : ∀ e, 0 ≤ J e) {M : ℝ} (hF : ∀ m, |F m| ≤ M) :
    pairW G J K 0 B (fun _ m => F m) = observe G K B F := by
  rw [pairW_observe G J K 0 B _ (fun _ m => hF m)]
  simp only [observe_const, correlation_zero G J hJ, one_mul]

theorem summable_observe (G : Bonds E V) (J : E → ℝ) (A : Bits V)
    (F : Counts E → ℝ) {M : ℝ} (hF : ∀ m, |F m| ≤ M) :
    Summable (fun m => W G J A m * F m) := by
  simpa only [W, div_mul_eq_mul_div] using
    (summable_observedRaw G J A F hF).div_const (Z G J 0)

/-- Mass that the single component of a hits S. The original denominator
is the sourceless partition function of J. -/
def singleHit (G : Bonds E V) (J : E → ℝ) (S : Set V) (a x : V) : ℝ :=
  observe G J (pair a x) (fun m => if Touch G m (· ∈ S) a then 1 else 0)

theorem singleHit_nonneg (G : Bonds E V) (J : E → ℝ) (S : Set V) (a x : V)
    (hJ : ∀ e, 0 ≤ J e) : 0 ≤ singleHit G J S a x := by
  apply observe_nonneg G J _ hJ
  intro m
  split <;> simp

variable [Fintype V]

/-- Exact version of lem:peel for a bounded signed test. -/
theorem peel_exact (G : Bonds E V) (J : E → ℝ) (S : Set V) (a x : V)
    (F : Counts E → ℝ) (hJ : ∀ e, 0 ≤ J e) (hr : ReadsSwept G S F)
    {M : ℝ} (hF : ∀ m, |F m| ≤ M) :
    observe G J (pair a x) (fun m => if Touch G m (· ∈ S) a then 0 else F m) =
      observe G J 0 (fun m => F m * remaining G J (swept G S m) a x) := by
  have hs : Exposed G (fun _ m => swept G S m) := by
    simpa only [zero_add, swept] using reachFrom_exposed G (fun _ => False)
      (fun _ => 0) (fun _ _ => S) (fun _ _ _ _ => rfl)
  have h := closed_second_identity G J 0 a x _ (fun _ m => F m) hJ hs
    (fun _ m => reachFrom_closed G m _ S) (fun _ m m' he => hr m m' he)
    (fun _ m => hF m)
  have hR (m : Counts E) := abs_remaining_le G J a x hJ (swept G S m)
  simp only [mem_swept] at h
  rw [pairW_right_observe G J J 0 _ hJ (abs_product hF hR),
    pairW_right_observe G J J (pair a x) _ hJ
      (subset_bound (fun m => Touch G m (· ∈ S) a) hF)] at h
  exact h.symm

/-- Domination for a bounded nonnegative test. -/
theorem peel (G : Bonds E V) (J : E → ℝ) (S : Set V) (a x : V)
    (F : Counts E → ℝ) (hJ : ∀ e, 0 ≤ J e) (hr : ReadsSwept G S F)
    {M : ℝ} (hF : ∀ m, |F m| ≤ M) (hp : ∀ m, 0 ≤ F m) :
    observe G J (pair a x) (fun m => if Touch G m (· ∈ S) a then 0 else F m) ≤
      correlation G J (pair a x) * observe G J 0 F := by
  rw [peel_exact G J S a x F hJ hr hF, mul_comm, ← observe_mul_const]
  apply observe_mono G J 0 hJ
    (abs_product hF (fun m => abs_remaining_le G J a x hJ (swept G S m)))
    (abs_product hF (H := fun _ => correlation G J (pair a x)) (fun _ => le_rfl))
  exact fun m => mul_le_mul_of_nonneg_left (remaining_le _ _ _ _ _ hJ) (hp m)

/-- Nonnegative tests need only be integrable under the sourceless law.
The source integral with avoidance is then summable as a consequence. -/
theorem peel_integrable (G : Bonds E V) (J : E → ℝ) (S : Set V) (a x : V)
    (F : Counts E → ℝ) (hJ : ∀ e, 0 ≤ J e) (hr : ReadsSwept G S F)
    (hp : ∀ m, 0 ≤ F m) (hs : Summable (fun m => W G J 0 m * F m)) :
    Summable (fun m => W G J (pair a x) m *
      (if Touch G m (· ∈ S) a then 0 else F m)) ∧
    observe G J (pair a x) (fun m => if Touch G m (· ∈ S) a then 0 else F m) ≤
      correlation G J (pair a x) * observe G J 0 F := by
  let h := fun m => W G J (pair a x) m * (if Touch G m (· ∈ S) a then 0 else F m)
  have hn : 0 ≤ h := by
    intro m
    exact mul_nonneg (W_nonneg G J _ hJ m) (by split; exact le_rfl; exact hp _)
  have bound (s : Finset (Counts E)) :
      ∑ m ∈ s, h m ≤ correlation G J (pair a x) * observe G J 0 F := by
    let L := ∑ m ∈ s, F m
    let B := fun m => min (F m) L
    have hb (m : Counts E) : 0 ≤ B m :=
      le_min (hp m) (sum_nonneg fun n _ => hp n)
    have hb' (m : Counts E) : |B m| ≤ L := by
      rw [abs_of_nonneg (hb m)]
      exact min_le_right _ _
    have he (m : Counts E) (hm : m ∈ s) : B m = F m :=
      min_eq_left (single_le_sum (fun n _ => hp n) hm)
    have hr' : ReadsSwept G S B := fun m m' e => congrArg (min · L) (hr _ _ e)
    have hobs : observe G J 0 B ≤ observe G J 0 F := by
      rw [observe_eq_tsum, observe_eq_tsum]
      exact (summable_observe G J 0 B hb').tsum_le_tsum
        (fun m => mul_le_mul_of_nonneg_left (min_le_left _ _) (W_nonneg G J 0 hJ m)) hs
    apply le_trans _ ((peel G J S a x B hJ hr' hb' hb).trans
      (mul_le_mul_of_nonneg_left hobs (correlation_nonneg G J _ hJ)))
    rw [observe_eq_tsum]
    refine le_trans (le_of_eq ?_)
      ((summable_observe G J (pair a x) _
        (subset_bound (fun m => Touch G m (· ∈ S) a) hb')).sum_le_tsum s ?_)
    · exact sum_congr rfl fun m hm => by simp only [h, he m hm]
    · intro m _
      exact mul_nonneg (W_nonneg G J _ hJ m) (by split; exact le_rfl; exact hb _)
  have ht := summable_of_sum_le hn bound
  rw [observe_eq_tsum G J (pair a x)]
  exact ⟨ht, ht.tsum_le_of_sum_le bound⟩

/-- The signed difference equals the contribution of the hit minus the
mass removed from the sourceless observation. These two measures have
the same total mass. -/
theorem peel_delta (G : Bonds E V) (J : E → ℝ) (S : Set V) (a x : V)
    (F : Counts E → ℝ) (hJ : ∀ e, 0 ≤ J e) (hr : ReadsSwept G S F)
    {M : ℝ} (hF : ∀ m, |F m| ≤ M) :
    observe G J (pair a x) F - observe G J 0 F * correlation G J (pair a x) =
    observe G J (pair a x) (fun m => if Touch G m (· ∈ S) a then F m else 0) -
    observe G J 0 (fun m =>
      F m * (correlation G J (pair a x) - remaining G J (swept G S m) a x)) := by
  let P := fun m => Touch G m (· ∈ S) a
  let u := correlation G J (pair a x)
  let R := fun m => remaining G J (swept G S m) a x
  have h1 : observe G J (pair a x) (fun m => if P m then F m else 0) =
      observe G J (pair a x) F -
      observe G J (pair a x) (fun m => if P m then 0 else F m) := by
    rw [← observe_sub _ _ _ _ _ hF (subset_bound P hF)]
    congr 1
    funext m
    by_cases h : P m <;> simp [h]
  have h2 : observe G J 0 (fun m => F m * (u - R m)) =
      observe G J 0 F * u - observe G J 0 (fun m => F m * R m) := by
    rw [← observe_mul_const, ← observe_sub _ _ _ _ _
      (abs_product hF (H := fun _ => u) (fun _ => le_rfl))
      (abs_product hF (H := R) (fun m => abs_remaining_le G J a x hJ (swept G S m)))]
    simp only [mul_sub]
  rw [h1, h2, peel_exact G J S a x F hJ hr hF]
  dsimp only [u,R]
  ring

theorem singleHit_deficit (G : Bonds E V) (J : E → ℝ) (S : Set V) (a x : V)
    (hJ : ∀ e, 0 ≤ J e) :
    singleHit G J S a x = observe G J 0 (fun m =>
      correlation G J (pair a x) - remaining G J (swept G S m) a x) := by
  have h := peel_delta G J S a x (fun _ => 1) hJ (fun _ _ _ => rfl)
    (fun _ => le_of_eq abs_one)
  simp only [observe_one, correlation_zero G J hJ, one_mul, sub_self] at h
  exact sub_eq_zero.mp h.symm

omit [Fintype V] in
private theorem weighted_observe_bound (G : Bonds E V) (J : E → ℝ) (A : Bits V)
    (hJ : ∀ e, 0 ≤ J e) (F H : Counts E → ℝ) {M L : ℝ}
    (hF : ∀ m, |F m| ≤ M) (hH : ∀ m, |H m| ≤ L) (hp : ∀ m, 0 ≤ H m) :
    |observe G J A (fun m => F m * H m)| ≤ observe G J A H * M := by
  rw [← observe_mul_const]
  apply observe_abs_mono G J A hJ (abs_product hH (H := fun _ => M) (fun _ => le_rfl))
  intro m
  rw [abs_mul, abs_of_nonneg (hp m), mul_comm (H m)]
  exact mul_le_mul_of_nonneg_right (hF _) (hp _)

private theorem delta_terms (G : Bonds E V) (J : E → ℝ) (S : Set V) (a x : V)
    (F : Counts E → ℝ) (hJ : ∀ e, 0 ≤ J e) {M : ℝ} (hF : ∀ m, |F m| ≤ M) :
    |observe G J (pair a x) (fun m => if Touch G m (· ∈ S) a then F m else 0)| ≤
      singleHit G J S a x * M ∧
    |observe G J 0 (fun m =>
      F m * (correlation G J (pair a x) - remaining G J (swept G S m) a x))| ≤
      singleHit G J S a x * M := by
  constructor
  · let H := fun m => if Touch G m (· ∈ S) a then (1 : ℝ) else 0
    have hH (m : Counts E) : |H m| ≤ 1 := by unfold H; split <;> simp
    have hp (m : Counts E) : 0 ≤ H m := by unfold H; split <;> simp
    have h := weighted_observe_bound G J (pair a x) hJ F H hF hH hp
    simpa [H, mul_ite, singleHit] using h
  · rw [singleHit_deficit G J S a x hJ]
    let D := fun m => correlation G J (pair a x) - remaining G J (swept G S m) a x
    have hd (m : Counts E) : 0 ≤ D m := sub_nonneg.mpr (remaining_le _ _ _ _ _ hJ)
    have hD (m : Counts E) : |D m| ≤ correlation G J (pair a x) := by
      rw [abs_of_nonneg (hd m)]
      exact sub_le_self _ (remaining_nonneg _ _ _ _ _ hJ)
    exact weighted_observe_bound G J 0 hJ F D hF hD hd

/-- Variation against signed tests of size M. -/
theorem peel_tv (G : Bonds E V) (J : E → ℝ) (S : Set V) (a x : V)
    (F : Counts E → ℝ) (hJ : ∀ e, 0 ≤ J e) (hr : ReadsSwept G S F)
    {M : ℝ} (hF : ∀ m, |F m| ≤ M) :
    |observe G J (pair a x) F - observe G J 0 F * correlation G J (pair a x)| ≤
      2 * singleHit G J S a x * M := by
  rw [peel_delta G J S a x F hJ hr hF]
  obtain ⟨hu,hv⟩ := delta_terms G J S a x F hJ hF
  exact (abs_sub _ _).trans ((add_le_add hu hv).trans_eq (by ring))

/-- A test between zero and M has the smaller one-sided oscillation M. -/
theorem peel_tv_nonneg (G : Bonds E V) (J : E → ℝ) (S : Set V) (a x : V)
    (F : Counts E → ℝ) (hJ : ∀ e, 0 ≤ J e) (hr : ReadsSwept G S F)
    {M : ℝ} (hF : ∀ m, |F m| ≤ M) (hp : ∀ m, 0 ≤ F m) :
    |observe G J (pair a x) F - observe G J 0 F * correlation G J (pair a x)| ≤
      singleHit G J S a x * M := by
  rw [peel_delta G J S a x F hJ hr hF]
  obtain ⟨hu,hv⟩ := delta_terms G J S a x F hJ hF
  have h1 : 0 ≤ observe G J (pair a x) (fun m => if Touch G m (· ∈ S) a then F m else 0) :=
    observe_nonneg G J _ hJ (fun m => by split; exact hp m; exact le_rfl)
  have h2 : 0 ≤ observe G J 0 (fun m =>
      F m * (correlation G J (pair a x) - remaining G J (swept G S m) a x)) :=
    observe_nonneg G J 0 hJ fun m =>
      mul_nonneg (hp m) (sub_nonneg.mpr (remaining_le G J _ _ _ hJ))
  rw [abs_of_nonneg h1] at hu
  rw [abs_of_nonneg h2] at hv
  rw [abs_le]
  constructor <;> linarith

/-- Product of the two signed differences in eq:testremote. A joint test
between zero and M may couple the two currents arbitrarily. They can
even have different couplings and different test regions. -/
theorem product_variation (G : Bonds E V) (J K : E → ℝ) (S T : Set V)
    (a x b y : V) (F : Counts E → Counts E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e)
    (hr : ∀ n m n' m', (∀ e, incident G S e → n e = n' e) →
        (∀ e, incident G T e → m e = m' e) → F n m = F n' m')
    {M : ℝ} (hF : ∀ n m, |F n m| ≤ M) (hp : ∀ n m, 0 ≤ F n m) :
    let A := pair a x
    let B := pair b y
    let u := correlation G J A
    let v := correlation G K B
    |pairW G J K A B F - pairW G J K A 0 F * v - pairW G J K 0 B F * u +
      pairW G J K 0 0 F * u * v| ≤ 2 * singleHit G J S a x * singleHit G K T b y * M := by
  dsimp only
  let B := pair b y
  let v := correlation G K B
  let d := fun n => observe G K B (F n) - observe G K 0 (F n) * v
  have hd (n : Counts E) : |d n| ≤ singleHit G K T b y * M := by
    apply peel_tv_nonneg G K T b y (F n) hK _ (hF n) (hp n)
    exact readsSwept_of_observes G T _ (fun m m' h => hr n m n m' (fun _ _ => rfl) h)
  have hds : ReadsSwept G S d := by
    apply readsSwept_of_observes
    intro n n' hn
    have he : F n = F n' := funext fun m => hr n m n' m hn (fun _ _ => rfl)
    simp only [d, he]
  have hh := peel_tv G J S a x d hJ hds hd
  have hobs (A : Bits V) :
      observe G J A d = pairW G J K A B F - pairW G J K A 0 F * v := by
    rw [pairW_observe _ _ _ _ _ _ hF, pairW_observe _ _ _ _ _ _ hF, ← observe_mul_const]
    exact observe_sub G J A (fun n => observe G K B (F n))
      (fun n => observe G K 0 (F n) * v)
      (fun n => observe_abs_le G K B hK (hF n))
      (abs_product (F := fun n => observe G K 0 (F n))
        (fun n => observe_abs_le G K 0 hK (hF n)) (H := fun _ => v) (fun _ => le_rfl))
  rw [hobs, hobs] at hh
  dsimp only [B, v] at hh
  rw [← mul_assoc (2 * singleHit G J S a x)] at hh
  convert hh using 2
  ring

omit [Fintype E] [DecidableEq V] [Fintype V] in
theorem localCluster_inside (G : Bonds E V) (N : Counts E) (I : E → Prop) (v : V) :
    localCluster G N I v ⊆ localCluster G N (fun _ => False) v := by
  intro z h U hu
  exact h U (fun e he _ => hu e he (by simp))

omit [Fintype E] [DecidableEq V] [Fintype V] in
theorem localCluster_observes (G : Bonds E V) (U : Set V) (v : V) (g : Set V → ℝ) :
    Observes (incident G U) (fun N => g (localCluster G N (incident G Uᶜ) v)) := by
  intro N M h
  have he (e : E) (hi : ¬incident G Uᶜ e) : N e = M e :=
    h e (Or.inl (Classical.byContradiction fun z => hi (Or.inl z)))
  apply congrArg g
  ext z
  constructor
  · intro p C hc
    exact p C (fun e hn hi => hc e ((he e hi) ▸ hn) hi)
  · intro p C hc
    exact p C (fun e hm hi => hc e ((he e hi).symm ▸ hm) hi)

omit [Fintype E] [DecidableEq V] [Fintype V] in
theorem localCluster_reads_full (G : Bonds E V) (I : E → Prop) (v : V) (g : Set V → ℝ) :
    ReadsExposed G (fun n m => localCluster G (n+m) (fun _ => False) v)
      (fun n m => g (localCluster G (n+m) I v)) := by
  intro n m m' he
  have h := localCluster_inside G (n+m) I v
  exact congrArg g (localCluster_exposed G I v n m m'
    (fun e hi => he e (hi.imp (fun z => h z) (fun z => h z))))

/-- For the actual local component test in eq:testremote, the upper
comparison costs at most twice the product of the single hit masses,
times the test bound. The local test may be an inverse multiplicity
after the independent comparison component has been fixed. -/
theorem test_remote_local (G : Bonds E V) (J : E → ℝ) (a x b y v : V)
    (U : Set V) (g : Set V → ℝ) (hJ : ∀ e, 0 ≤ J e) {M : ℝ}
    (hg : ∀ C, |g C| ≤ M) (hp : ∀ C, 0 ≤ g C) :
    let A := pair a x
    let B := pair b y
    let F := fun n m => g (localCluster G (n+m) (incident G Uᶜ) v)
    pairW G J J A B (onTotal (fun N => Joined G N v a ∨ Joined G N v b) F) -
      pairW G J J A 0 (onTotal (fun N => Joined G N v a) F) * correlation G J B -
      pairW G J J 0 B (onTotal (fun N => Joined G N v b) F) * correlation G J A ≤
        2 * singleHit G J U a x * singleHit G J U b y * M := by
  let C := fun N => localCluster G N (fun _ => False) v
  let f := fun N => g (localCluster G N (incident G Uᶜ) v)
  have h := test_remote G J a x b y C f hJ (localCluster_exposed G _ v)
    (fun N => localCluster_closed G N _ v) (localCluster_reads_full G _ v g)
    (fun N => hg _)
  have hd : 0 ≤ pairW G J J 0 0 (fun n m => f (n+m) *
      (correlation G J (pair a x) - remaining G J (C (n+m)) a x) *
      (correlation G J (pair b y) - remaining G J (C (n+m)) b y)) := by
    rw [pairW_eq_tsum]
    exact tsum_nonneg fun p => mul_nonneg
      (mul_nonneg (W_nonneg G J 0 hJ _) (W_nonneg G J 0 hJ _))
      (mul_nonneg (mul_nonneg (hp _) (sub_nonneg.mpr (remaining_le _ _ _ _ _ hJ)))
        (sub_nonneg.mpr (remaining_le _ _ _ _ _ hJ)))
  have hr (n m n' m' : Counts E)
      (hn : ∀ e, incident G U e → n e = n' e)
      (hm : ∀ e, incident G U e → m e = m' e) : f (n+m) = f (n'+m') :=
    localCluster_observes G U v g _ _ fun e he => by
      rw [Pi.add_apply, Pi.add_apply, hn e he, hm e he]
  have hV := product_variation G J J U U a x b y (fun n m => f (n+m)) hJ hJ hr
    (fun _ _ => hg _) (fun _ _ => hp _)
  exact h.le.trans ((sub_le_self _ hd).trans ((le_abs_self _).trans hV))

end
end IsingCurrent
