import Ising4D.formal.Deletion
import Mathlib.Data.Fintype.Powerset

/-!
# Switching off an adaptively exposed set

This file proves eq:adaptiveswitch and eq:adaptivesandwich of proofs/adaptive.tex.
The first current is left untouched. The second current can be read on every
edge incident to the chosen set. The third current lives on its actual
complement, with that graph's own sourceless normaliser. A missing terminal
gives zero even for a repeated pair. Every theorem uses source masses, so
the two-point functions need not be strictly positive.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset
open scoped Classical

variable {E V : Type*}

/-- Changing the second current away from this random set leaves the set fixed. -/
def Exposed (G : Bonds E V) (S : Counts E → Counts E → Set V) : Prop :=
  ∀ n m m', (∀ e, incident G (S n m) e → m e = m' e) → S n m = S n m'

/-- A single signed test of all the exposed data. -/
def ReadsExposed (G : Bonds E V) (S : Counts E → Counts E → Set V)
    (f : Counts E → Counts E → ℝ) : Prop :=
  ∀ n m m', (∀ e, incident G (S n m) e → m e = m' e) → f n m = f n m'

/-- The component of a using only positive bonds outside I. -/
def localCluster (G : Bonds E V) (N : Counts E) (I : E → Prop) (a : V) : Set V :=
  {b | Joins G N I a b}

theorem localCluster_closed (G : Bonds E V) (N : Counts E) (I : E → Prop) (a : V) :
    ClosedFor G N I (· ∈ localCluster G N I a) := by
  intro e he hi
  have h := Joins.edge G N I e he hi
  exact ⟨fun p => Joins.trans p h, fun p => Joins.trans p h.symm⟩

theorem localCluster_subset (G : Bonds E V) (N M : Counts E) (I : E → Prop) (a : V)
    (h : ∀ e, incident G (localCluster G N I a) e → N e = M e) :
    localCluster G M I a ⊆ localCluster G N I a := by
  have hc : ClosedFor G M I (· ∈ localCluster G N I a) := by
    intro e he hi
    constructor
    · intro hl
      exact (localCluster_closed G N I a e ((h e (.inl hl)).symm ▸ he) hi).mp hl
    · intro hr
      exact (localCluster_closed G N I a e ((h e (.inr hr)).symm ▸ he) hi).mpr hr
  intro b hb
  exact (hb _ hc).mp (Joins.refl _ _ _ _)

theorem localCluster_exposed (G : Bonds E V) (I : E → Prop) (a : V) :
    Exposed G (fun n m => localCluster G (n+m) I a) := by
  intro n m m' h
  have hc (e : E) (he : incident G (localCluster G (n+m) I a) e) :
      (n+m) e = (n+m') e := by rw [Pi.add_apply, Pi.add_apply, h e he]
  have hs := localCluster_subset G _ _ _ _ hc
  refine Set.Subset.antisymm (localCluster_subset G _ _ _ _ ?_) hs
  exact fun e he => (hc e (he.imp (fun z => hs z) (fun z => hs z))).symm

theorem reads_localCluster (G : Bonds E V) (I : E → Prop) (a : V) (g : Set V → ℝ) :
    ReadsExposed G (fun n m => localCluster G (n+m) I a)
      (fun n m => g (localCluster G (n+m) I a)) :=
  fun n m m' h => congrArg g (localCluster_exposed G I a n m m' h)

variable [Fintype E] [DecidableEq V]

/-- Fubini for bounded signed tests under the two current masses. -/
theorem pairW_iterated (G : Bonds E V) (J K : E → ℝ) (A B : Bits V)
    (f : Counts E → Counts E → ℝ) {M : ℝ} (hf : ∀ n m, |f n m| ≤ M) :
    pairW G J K A B f = ∑' n, W G J A n * ∑' m, W G K B m * f n m := by
  unfold pairW pairRaw
  rw [(summable_pairTerm G J A K B f hf).tsum_prod, ← tsum_div_const]
  refine tsum_congr fun n => ?_
  rw [← tsum_div_const, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [pairTerm, W, W, ← mul_assoc, div_mul_div_comm, div_mul_eq_mul_div]

theorem pairW_mul_const (G : Bonds E V) (J K : E → ℝ) (A B : Bits V)
    (f : Counts E → Counts E → ℝ) (c : ℝ) :
    pairW G J K A B (fun n m => f n m * c) = pairW G J K A B f * c := by
  unfold pairW pairRaw
  rw [div_mul_eq_mul_div, ← tsum_mul_right]
  simp only [pairTerm, mul_assoc]

omit [Fintype E] in
private theorem restrict_bound {α : Type*} (s : Counts E → Counts E → α)
    (f : Counts E → Counts E → ℝ) {M : ℝ} (hf : ∀ n m, |f n m| ≤ M)
    (t : α) (n m : Counts E) : |if s n m = t then f n m else 0| ≤ M := by
  split
  · exact hf _ _
  · exact abs_zero.trans_le ((abs_nonneg _).trans (hf n m))

omit [Fintype E] in
private theorem product_bound {f g : Counts E → Counts E → ℝ} {M L : ℝ}
    (hf : ∀ n m, |f n m| ≤ M) (hg : ∀ n m, |g n m| ≤ L) (n m : Counts E) :
    |f n m * g n m| ≤ M * L := by
  rw [abs_mul]
  exact mul_le_mul (hf _ _) (hg _ _) (abs_nonneg _) ((abs_nonneg _).trans (hf n m))

/-- Partition the mass according to a finite-valued statistic. Absolute
summability is checked separately on each part. -/
theorem pairW_by_selection {α : Type*} [Fintype α] (G : Bonds E V) (J K : E → ℝ)
    (A B : Bits V) (s : Counts E → Counts E → α) (f : Counts E → Counts E → ℝ)
    (g : α → Counts E → Counts E → ℝ) {M : ℝ} (hf : ∀ n m, |f n m| ≤ M)
    (hg : ∀ t, ∃ L, ∀ n m, |g t n m| ≤ L) :
    pairW G J K A B (fun n m => f n m * g (s n m) n m) =
      ∑ t, pairW G J K A B (fun n m => (if s n m = t then f n m else 0) * g t n m) := by
  let H := fun t n m => (if s n m = t then f n m else 0) * g t n m
  have hs (t : α) (_ : t ∈ univ) : Summable (pairTerm G J K A B (H t)) := by
    obtain ⟨_, h⟩ := hg t
    exact summable_pairTerm G J A K B _ (product_bound (restrict_bound s f hf t) h)
  unfold pairW pairRaw
  simp only [div_eq_mul_inv]
  rw [← sum_mul, ← Summable.tsum_finsetSum hs]
  congr 1
  refine tsum_congr fun ⟨n,m⟩ => ?_
  rw [sum_eq_single (s n m)]
  · simp [pairTerm, H]
  · intro t _ ht
    simp [pairTerm, H, Ne.symm ht]
  · simp

/-- R in eq:adaptiveswitch. The averaging current is sourceless on the
complement of S. The path predicate forbids all bonds incident to S. -/
def retained (G : Bonds E V) (J : E → ℝ) (S : Set V) (b y : V) (m : Counts E) : ℝ :=
  if b ∈ S ∨ y ∈ S then 0 else
    ∑' k, W G (eraseSites G S J) 0 k *
      onTotal (fun N => Joins G N (incident G S) b y) (fun _ _ => 1) m k

theorem retained_bounds (G : Bonds E V) (J : E → ℝ) (S : Set V) (b y : V)
    (hJ : ∀ e, 0 ≤ J e) (m : Counts E) :
    0 ≤ retained G J S b y m ∧ retained G J S b y m ≤ 1 := by
  unfold retained
  split
  · exact ⟨le_rfl, zero_le_one⟩
  let K := eraseSites G S J
  have hK := eraseSites_nonneg G S J hJ
  let P := fun N => Joins G N (incident G S) b y
  have hW := W_nonneg G K 0 hK
  have hs := summable_W G K 0
  have ht : Summable (fun k => W G K 0 k * onTotal P (fun _ _ => 1) m k) := by
    apply Summable.of_norm_bounded _ (summable_real_norm hs)
    intro k
    rw [norm_mul, Real.norm_eq_abs (onTotal _ _ _ _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (onTotal_one_bound _ _ _)
  constructor
  · refine tsum_nonneg fun k => mul_nonneg (hW k) ?_
    unfold onTotal
    split <;> simp
  · have hle := ht.tsum_le_tsum
      (fun k => mul_le_of_le_one_right (hW k)
        ((le_abs_self _).trans (onTotal_one_bound P m k))) hs
    rw [tsum_W, correlation_zero _ _ hK] at hle
    exact hle

theorem retained_bound (G : Bonds E V) (J : E → ℝ) (S : Set V) (b y : V)
    (hJ : ∀ e, 0 ≤ J e) (m : Counts E) : |retained G J S b y m| ≤ 1 := by
  obtain ⟨hn, hl⟩ := retained_bounds G J S b y hJ m
  rwa [abs_of_nonneg hn]

variable [Fintype V]

/-- Fix the first current and the value of the exposed set. The extra source
pair is switched between a full current and a third current on the complement.
Every positive third current supplies a path before the switch. -/
theorem fixed_set_switch (G : Bonds E V) (J : E → ℝ) (S : Set V) (b y : V)
    (g : Counts E → ℝ) {M : ℝ} (hg : ∀ m, |g m| ≤ M)
    (hr : ∀ m m', (∀ e, incident G S e → m e = m' e) → g m = g m') :
    (∑' m, W G J 0 m * (g m * remaining G J S b y)) =
      ∑' m, W G J (pair b y) m * (g m * retained G J S b y m) := by
  by_cases hab : b ∈ S ∨ y ∈ S
  · simp [remaining, retained, hab]
  let I := incident G S
  let K := eraseSites G S J
  let P := fun N => Joins G N I b y
  have sw := path_switch G J K I 0 (pair b y) b y (fun _ m => g m)
    (fun e he => by simp [K, eraseSites, eraseBonds, replaceOn, show ¬incident G S e from he])
    (fun _ m m' h => hr m m' h) (fun _ m => hg m)
  have hz : pair b y + pair b y = 0 := by simpa using CurrentSwitch.add_cancel 0 (pair b y)
  rw [zero_add, hz] at sw
  have hF := onTotal_bound P (F := fun m _ => g m) (fun m _ => hg m)
  refine Eq.trans ?_ (sw.trans ?_)
  · rw [pairW_iterated G J K _ _ _ hF]
    refine tsum_congr fun m => congrArg (W G J 0 m * ·) ?_
    rw [remaining, if_neg hab, ← tsum_W, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    by_cases hk : mass G K (pair b y) k = 0
    · simp [W, K, show mass G (eraseSites G S J) (pair b y) k = 0 from hk]
    obtain ⟨hb, hi⟩ := mass_supported _ _ _ _ hk
    have hp : P (m+k) := (movable_iff_joins _ _ _ _ _).mp
      ((movable_iff_counts _ _ _ _ _).mpr
        ⟨k, le_add_self, hb, fun e he => hi e
          (by simp [K, eraseSites, eraseBonds, replaceOn, show incident G S e from he]),
          fun _ h => h.elim⟩)
    rw [onTotal, if_pos hp, mul_comm]
  · rw [pairW_iterated G J K _ _ _ hF]
    refine tsum_congr fun m => congrArg (W G J (pair b y) m * ·) ?_
    rw [retained, if_neg hab, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    by_cases hp : Joins G (m+k) (incident G S) b y <;>
      simp [onTotal, P, I, K, hp, mul_comm]

/-- Eq:adaptiveswitch. The first source A is arbitrary. -/
theorem adaptive_switch (G : Bonds E V) (J : E → ℝ) (A : Bits V) (b y : V)
    (S : Counts E → Counts E → Set V) (f : Counts E → Counts E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hs : Exposed G S) (hr : ReadsExposed G S f)
    {M : ℝ} (hf : ∀ n m, |f n m| ≤ M) :
    pairW G J J A 0 (fun n m => f n m * remaining G J (S n m) b y) =
      pairW G J J A (pair b y) (fun n m => f n m * retained G J (S n m) b y m) := by
  have hL (t : Set V) : ∃ L, ∀ _ _ : Counts E, |remaining G J t b y| ≤ L :=
    ⟨_, fun _ _ => le_rfl⟩
  have hR (t : Set V) : ∃ L, ∀ _ m : Counts E, |retained G J t b y m| ≤ L :=
    ⟨1, fun _ m => retained_bound G J t b y hJ m⟩
  rw [pairW_by_selection G J J A 0 S f (fun t _ _ => remaining G J t b y) hf hL,
    pairW_by_selection G J J A (pair b y) S f (fun t _ m => retained G J t b y m) hf hR]
  refine sum_congr rfl fun t _ => ?_
  let g := fun n m => if S n m = t then f n m else 0
  have hg := restrict_bound S f hf t
  rw [pairW_iterated G J J _ _ _ (product_bound hg (g := fun _ _ => remaining G J t b y)
      (fun _ _ => le_rfl)),
    pairW_iterated G J J _ _ _ (product_bound hg (g := fun _ m => retained G J t b y m)
      (fun _ m => retained_bound G J t b y hJ m))]
  refine tsum_congr fun n => congrArg (W G J A n * ·) (fixed_set_switch G J t b y
    (g n) (hg n) ?_)
  intro m m' h
  by_cases hm : S n m = t
  · have ha : ∀ e, incident G (S n m) e → m e = m' e := by rwa [hm]
    have hm' := (hs n m m' ha).symm.trans hm
    simp only [g, if_pos hm, if_pos hm', hr n m m' ha]
  · have hm' : S n m' ≠ t := by
      intro hh
      have ha : ∀ e, incident G (S n m') e → m' e = m e := by
        rw [hh]
        exact fun e he => (h e he).symm
      exact hm ((hs n m' m ha).symm.trans hh)
    simp only [g, if_neg hm, if_neg hm']

omit [Fintype E] [Fintype V] [DecidableEq V] in
/-- A path lying in a component missing S is still a path off S. -/
theorem joins_of_miss (G : Bonds E V) (m : Counts E) (S : Set V) (b y : V)
    (hm : Disjoint (localCluster G m (fun _ => False) b) S)
    (h : Joined G m b y) : Joins G m (incident G S) b y := by
  have avoid (c : V) (hc : Joined G m b c) : c ∉ S := Set.disjoint_left.mp hm hc
  have hp := (joins_iff_path G m _ b y).mp h
  clear h
  induction hp with
  | refl => exact Joins.refl _ _ _ _
  | tail p q ih =>
    have h := (joins_iff_path G m _ b _).mpr p
    rcases q with ⟨e, he, hi, ⟨rfl, rfl⟩|⟨rfl, rfl⟩⟩
    · have h' := h.trans (Joins.edge G m (fun _ => False) e he hi)
      exact ih.trans (Joins.edge G m _ e he
        (fun z => z.elim (avoid _ h) (avoid _ h')))
    · have h' := h.trans (Joins.edge G m (fun _ => False) e he hi).symm
      exact ih.trans (Joins.edge G m _ e he
        (fun z => z.elim (avoid _ h') (avoid _ h))).symm

theorem retained_of_miss (G : Bonds E V) (J : E → ℝ) (S : Set V) (b y : V)
    (hJ : ∀ e, 0 ≤ J e) (m : Counts E) (hm : G.boundary m = pair b y)
    (hd : Disjoint (localCluster G m (fun _ => False) b) S) :
    retained G J S b y m = 1 := by
  have h := source_joined G m b y hm
  have avoid (c : V) (hc : Joined G m b c) : c ∉ S := Set.disjoint_left.mp hd hc
  have hby : ¬ (b ∈ S ∨ y ∈ S) :=
    fun z => z.elim (avoid b (Joins.refl _ _ _ _)) (avoid y h)
  have hp (k : Counts E) : Joins G (m+k) (incident G S) b y :=
    (joins_of_miss G m S b y hd h).mono le_self_add
  simp only [retained, if_neg hby, onTotal, if_pos (hp _), mul_one,
    tsum_W, correlation_zero _ _ (eraseSites_nonneg G S J hJ)]

/-- Single-current avoidance in the lower bound of eq:adaptivesandwich. -/
def singleMiss (G : Bonds E V) (I : E → Prop) (a b : V) (n m : Counts E) : Prop :=
  Disjoint (localCluster G m (fun _ => False) b) (localCluster G (n+m) I a)

/-- Eq:adaptivesandwich. Choose I to forbid bonds outside the box. This
retains an arbitrary nonnegative bounded test of the exposed data. -/
theorem adaptive_sandwich (G : Bonds E V) (J : E → ℝ) (A : Bits V) (I : E → Prop)
    (a b y : V) (f : Counts E → Counts E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (hr : ReadsExposed G (fun n m => localCluster G (n+m) I a) f)
    {M : ℝ} (hf : ∀ n m, |f n m| ≤ M) (hn : ∀ n m, 0 ≤ f n m) :
    pairW G J J A (pair b y) (fun n m => if singleMiss G I a b n m then f n m else 0) ≤
      pairW G J J A 0 (fun n m => f n m * remaining G J (localCluster G (n+m) I a) b y) ∧
    pairW G J J A 0 (fun n m => f n m * remaining G J (localCluster G (n+m) I a) b y) ≤
      pairW G J J A (pair b y) (onTotal (fun N => ¬Joins G N I a b) f) := by
  let S := fun n m => localCluster G (n+m) I a
  rw [adaptive_switch G J A b y S f hJ (localCluster_exposed G I a) hr hf]
  have hL (n m : Counts E) : |if singleMiss G I a b n m then f n m else 0| ≤ M := by
    split
    · exact hf _ _
    · exact abs_zero.trans_le ((abs_nonneg _).trans (hf n m))
  have hR := product_bound hf (g := fun n m => retained G J (S n m) b y m)
    (fun n m => retained_bound G J (S n m) b y hJ m)
  constructor
  · apply pairW_mono G J J _ _ hJ hJ hL hR
    intro n m _ hm
    split
    next hd => simp only [retained_of_miss G J (S n m) b y hJ m hm hd, mul_one, le_refl]
    next => exact mul_nonneg (hn n m) (retained_bounds _ _ _ _ _ hJ _).1
  · apply pairW_mono G J J _ _ hJ hJ hR (onTotal_bound _ hf)
    intro n m _ _
    by_cases ha : Joins G (n+m) I a b
    · have hb : b ∈ S n m ∨ y ∈ S n m := Or.inl ha
      simp [onTotal, ha, retained, hb]
    · rw [onTotal, if_pos ha]
      exact mul_le_of_le_one_right (hn _ _) (retained_bounds _ _ _ _ _ hJ _).2

/-- On the switched pair law an exposed union of whole components of the
second current is avoided exactly when the second root lies outside it. -/
theorem closed_second_identity (G : Bonds E V) (J : E → ℝ) (A : Bits V) (b y : V)
    (S : Counts E → Counts E → Set V) (f : Counts E → Counts E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hs : Exposed G S)
    (hc : ∀ n m, ClosedFor G m (fun _ => False) (· ∈ S n m))
    (hr : ReadsExposed G S f) {M : ℝ} (hf : ∀ n m, |f n m| ≤ M) :
    pairW G J J A 0 (fun n m => f n m * remaining G J (S n m) b y) =
      pairW G J J A (pair b y) (fun n m => if b ∈ S n m then 0 else f n m) := by
  rw [adaptive_switch G J A b y S f hJ hs hr hf]
  refine pairW_congr_sources G J J _ _ fun n m _ hm => ?_
  by_cases hb : b ∈ S n m
  · simp [retained, hb]
  have hd : Disjoint (localCluster G m (fun _ => False) b) (S n m) := by
    refine Set.disjoint_left.mpr fun c hbc hc' => ?_
    have h : Joined G m b c := hbc
    exact hb ((h _ (hc n m)).mpr hc')
  rw [if_neg hb, retained_of_miss G J _ _ _ hJ _ hm hd, mul_one]

/-- In particular this applies to any exposed union of sum components. -/
theorem closed_set_identity (G : Bonds E V) (J : E → ℝ) (A : Bits V) (b y : V)
    (S : Counts E → Counts E → Set V) (f : Counts E → Counts E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hs : Exposed G S)
    (hc : ∀ n m, ClosedFor G (n+m) (fun _ => False) (· ∈ S n m))
    (hr : ReadsExposed G S f) {M : ℝ} (hf : ∀ n m, |f n m| ≤ M) :
    pairW G J J A 0 (fun n m => f n m * remaining G J (S n m) b y) =
      pairW G J J A (pair b y) (fun n m => if b ∈ S n m then 0 else f n m) :=
  closed_second_identity G J A b y S f hJ hs (fun n m => (hc n m).mono le_add_self) hr hf

/-- Full-cluster case of Jdef with an arbitrary bounded signed test. -/
theorem full_cluster_identity (G : Bonds E V) (J : E → ℝ) (A : Bits V) (a b y : V)
    (hJ : ∀ e, 0 ≤ J e) (f : Counts E → Counts E → ℝ)
    {M : ℝ} (hf : ∀ n m, |f n m| ≤ M)
    (hread : ReadsExposed G (fun n m => localCluster G (n+m) (fun _ => False) a) f) :
    pairW G J J A 0 (fun n m =>
      f n m * remaining G J (localCluster G (n+m) (fun _ => False) a) b y) =
      pairW G J J A (pair b y) (onTotal (fun N => ¬Joined G N a b) f) := by
  rw [closed_set_identity G J A b y _ f hJ (localCluster_exposed G _ a)
    (fun n m => localCluster_closed G (n+m) _ a) hread hf]
  refine pairW_congr_sources G J J _ _ fun n m _ _ => ?_
  by_cases h : Joined G (n+m) a b <;> simp [onTotal, localCluster, h]

theorem cluster_disconnection (G : Bonds E V) (J : E → ℝ) (A : Bits V) (a b y : V)
    (hJ : ∀ e, 0 ≤ J e) :
    pairW G J J A 0 (fun n m =>
      remaining G J (localCluster G (n+m) (fun _ => False) a) b y) =
      pairW G J J A (pair b y) (onTotal (fun N => ¬Joined G N a b) (fun _ _ => 1)) := by
  simpa only [one_mul] using full_cluster_identity G J A a b y hJ (fun _ _ => 1)
    (fun _ _ => le_of_eq abs_one) (fun _ _ _ _ => rfl)

/-- Restrict the first full component to a specified set before taking
the correlation on the complement. -/
theorem cluster_weighted_disconnection (G : Bonds E V) (J : E → ℝ) (A : Bits V)
    (a b y : V) (hJ : ∀ e, 0 ≤ J e) (K : Set V) :
    pairW G J J A (pair b y)
      (onTotal (fun N => localCluster G N (fun _ => False) a = K ∧ ¬Joined G N a b)
        (fun _ _ => 1)) =
      pairW G J J A 0 (onTotal (fun N => localCluster G N (fun _ => False) a = K)
        (fun _ _ => 1)) * remaining G J K b y := by
  let f := onTotal (fun N => localCluster G N (fun _ => False) a = K) (fun _ _ => 1)
  have hr : ReadsExposed G (fun n m => localCluster G (n+m) (fun _ => False) a) f :=
    reads_localCluster G _ a (fun S => if S = K then 1 else 0)
  have h := full_cluster_identity G J A a b y hJ f (onTotal_one_bound _) hr
  rw [← pairW_mul_const]
  refine Eq.trans ?_ (h.symm.trans ?_)
  · refine pairW_congr_sources G J J _ _ fun n m _ _ => ?_
    by_cases hd : Joined G (n+m) a b <;> simp [onTotal, f, hd]
  · refine pairW_congr_sources G J J _ _ fun n m _ _ => ?_
    by_cases hk : localCluster G (n+m) (fun _ => False) a = K <;> simp [f, onTotal, hk]

section Annular

variable {E' V' : Type*}

/-- Union of components meeting a prescribed seed set, with bonds I forbidden. -/
def reachFrom (G : Bonds E' V') (N : Counts E') (I : E' → Prop) (B : Set V') : Set V' :=
  {v | ∃ u ∈ B, Joins G N I u v}

theorem reachFrom_closed (G : Bonds E' V') (N : Counts E') (I : E' → Prop) (B : Set V') :
    ClosedFor G N I (· ∈ reachFrom G N I B) := by
  intro e he hi
  have h := Joins.edge G N I e he hi
  constructor
  · rintro ⟨u,hu,p⟩
    exact ⟨u,hu,p.trans h⟩
  · rintro ⟨u,hu,p⟩
    exact ⟨u,hu,p.trans h.symm⟩

/-- Exposure can be iterated. The new bonds may come from the second
current alone, or include any extra counts fixed by the first current. -/
theorem reachFrom_exposed (G : Bonds E' V') (I : E' → Prop)
    (T : Counts E' → Counts E') (S : Counts E' → Counts E' → Set V') (hs : Exposed G S) :
    Exposed G (fun n m => reachFrom G (T n + m) I (S n m)) := by
  intro n m m' h
  have hsub : S n m ⊆ reachFrom G (T n + m) I (S n m) :=
    fun u hu => ⟨u,hu,Joins.refl _ _ _ _⟩
  have hfix := hs n m m' (fun e he => h e (he.imp (fun z => hsub z) (fun z => hsub z)))
  have hcluster (u : V') (hu : u ∈ S n m) :
      localCluster G (T n + m) I u = localCluster G (T n + m') I u := by
    have hinc : localCluster G (T n + m) I u ⊆ reachFrom G (T n + m) I (S n m) :=
      fun _ hv => ⟨u,hu,hv⟩
    exact localCluster_exposed G I u (T n) m m' (fun e he => h e (he.imp (fun z => hinc z) (fun z => hinc z)))
  dsimp only
  rw [← hfix]
  ext v
  constructor
  · rintro ⟨u,hu,p⟩
    exact ⟨u,hu,(Set.ext_iff.mp (hcluster u hu) v).mp p⟩
  · rintro ⟨u,hu,p⟩
    exact ⟨u,hu,(Set.ext_iff.mp (hcluster u hu) v).mpr p⟩

/-- K₀ in eq:annular-avoidance. Start at the first single component in H,
then use sum paths with both endpoints in H on every bond. -/
def annularSites (G : Bonds E' V') (H : Set V') (a : V') (n m : Counts E') : Set V' :=
  reachFrom G (n+m) (incident G Hᶜ) (localCluster G n (fun _ => False) a ∩ H)

/-- U in eq:annular-avoidance. Close K₀ under the full second current. -/
def annularUnion (G : Bonds E' V') (H : Set V') (a : V') (n m : Counts E') : Set V' :=
  reachFrom G m (fun _ => False) (annularSites G H a n m)

theorem annularUnion_exposed (G : Bonds E' V') (H : Set V') (a : V') :
    Exposed G (annularUnion G H a) := by
  have hk : Exposed G (annularSites G H a) :=
    reachFrom_exposed G (incident G Hᶜ) id
      (fun n _ => localCluster G n (fun _ => False) a ∩ H) (fun _ _ _ _ => rfl)
  simpa only [zero_add, annularUnion] using
    reachFrom_exposed G (fun _ => False) (fun _ => 0) _ hk

/-- A sum path inside H between the two designated single components.
A common vertex counts as a path, including a repeated terminal. -/
def annularEvent (G : Bonds E' V') (H : Set V') (a b : V') (n m : Counts E') : Prop :=
  ∃ u ∈ localCluster G n (fun _ => False) a ∩ H,
    ∃ v ∈ localCluster G m (fun _ => False) b ∩ H, Joins G (n+m) (incident G Hᶜ) u v

theorem annularEvent_iff (G : Bonds E' V') (H : Set V') (a b : V') (n m : Counts E') :
    annularEvent G H a b n m ↔ b ∈ annularUnion G H a n m := by
  constructor
  · rintro ⟨u,hu,v,⟨hv,_⟩,p⟩
    exact ⟨v,⟨u,hu,p⟩,Joins.symm hv⟩
  · rintro ⟨v,⟨u,hu,p⟩,hv⟩
    have hc : ClosedFor G (n+m) (incident G Hᶜ) (· ∈ H) := by
      intro e _ hi
      have hl : G.left e ∈ H := Classical.byContradiction fun h => hi (.inl h)
      have hr : G.right e ∈ H := Classical.byContradiction fun h => hi (.inr h)
      exact iff_of_true hl hr
    exact ⟨u,hu,v,⟨hv.symm,(p _ hc).mp hu.2⟩,p⟩

omit [Fintype V] in
theorem pairW_difference (G : Bonds E V) (J K : E → ℝ) (A B : Bits V)
    (F H : Counts E → Counts E → ℝ) {L R : ℝ}
    (hF : ∀ n m, |F n m| ≤ L) (hH : ∀ n m, |H n m| ≤ R) :
    pairW G J K A B (fun n m => F n m - H n m) =
      pairW G J K A B F - pairW G J K A B H := by
  unfold pairW pairRaw
  rw [← sub_div, ← (summable_pairTerm G J A K B F hF).tsum_sub
    (summable_pairTerm G J A K B H hH)]
  simp only [pairTerm, mul_sub]

/-- Eq:annular-avoidance, with an arbitrary first source vector. -/
theorem annular_avoidance (G : Bonds E V) (J : E → ℝ) (A : Bits V)
    (a b y : V) (H : Set V) (hJ : ∀ e, 0 ≤ J e) :
    pairW G J J A (pair b y) (eventTest (annularEvent G H a b)) =
      pairW G J J A 0 (fun n m => correlation G J (pair b y) -
        remaining G J (annularUnion G H a n m) b y) := by
  let S := annularUnion G H a
  let P := fun n m => if b ∈ S n m then (0 : ℝ) else 1
  have hc := closed_second_identity G J A b y S (fun _ _ => 1) hJ
    (annularUnion_exposed G H a) (fun n m => reachFrom_closed G m _ _)
    (fun _ _ _ _ => rfl) (fun _ _ => le_of_eq abs_one)
  simp only [one_mul] at hc
  have hL (n m : Counts E) : |remaining G J (S n m) b y| ≤ correlation G J (pair b y) := by
    rw [abs_of_nonneg (remaining_nonneg _ _ _ _ _ hJ)]
    exact remaining_le G J _ b y hJ
  have hP (n m : Counts E) : |P n m| ≤ 1 := by unfold P; split <;> simp
  have he : pairW G J J A 0 (fun _ _ => correlation G J (pair b y)) =
      pairW G J J A (pair b y) (fun _ _ => 1) := by
    have h := pairW_mul_const G J J A 0 (fun _ _ => 1) (correlation G J (pair b y))
    simpa only [one_mul, pairW_one, correlation_zero _ _ hJ, mul_one] using h
  rw [pairW_difference G J J A 0 _ _ (fun _ _ => le_rfl) hL, hc, he,
    ← pairW_difference G J J A (pair b y) (fun _ _ => 1) P (fun _ _ => le_of_eq abs_one) hP]
  refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
  by_cases hb : b ∈ annularUnion G H a n m <;>
    simp [eventTest, annularEvent_iff, P, S, hb]

end Annular
end
end IsingCurrent
