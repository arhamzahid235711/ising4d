import Ising4D.formal.Detector
import Ising4D.formal.ClusterExchange

/-!
# A stray crossing and the component of a single source

When the single component of a is K, the remaining counts have the
sourceless law on the complement of K. We prove this with a tested
toggle of every unit off K. Its boundary is zero on the *total* of
a full and a depleted current. No source probability is divided out.

Crossings off the single component can then be bounded by adding an
independent sourceless current on exactly this depleted graph.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset
open scoped Classical

variable {E V : Type*} [Fintype E] [DecidableEq V]
variable (G : Bonds E V) (J : E → ℝ)

private theorem expose_movable (K : Set V) (a x : V) (N : Counts E)
    (h : G.boundary N = pair a x ∧ cluster G N a = K ∧ a ∈ K ∧ x ∈ K) :
    Movable G (incident G K) (fun e => ¬ incident G K e) 0 N := by
  have hc : ClosedFor G N (fun _ => False) (· ∈ K) := by
    rw [← h.2.1]
    exact component_closed G N a
  have hb := boundary_keepAt G K N hc
  rw [h.1, cut_covers_pair (· ∈ K) h.2.2.1 h.2.2.2] at hb
  apply (movable_iff_counts _ _ _ _ _).mpr
  refine ⟨keepAt G K 0 N, ?_, ?_, ?_, ?_⟩
  · exact le_add_self.trans_eq (keepAt_sum G K N)
  · apply add_left_cancel (a := pair a x)
    conv_lhs => lhs; rw [← hb]
    rw [← Bonds.boundary_add, keepAt_sum, h.1, add_zero]
  · intro e hi
    simp [keepAt,replaceOn,hi]
  · intro e hi
    simp [keepAt,replaceOn,hi]

variable [Fintype V]

private theorem expose_support (K : Set V) (a x : V) (F : Counts E → Counts E → ℝ) :
    pairW G J (eraseSites G K J) (pair a x) 0
      (onTotal (fun N => G.boundary N = pair a x ∧ cluster G N a = K ∧ a ∈ K ∧ x ∈ K) F) =
    pairW G J (eraseSites G K J) (pair a x) 0
      (fun n m => if cluster G n a = K then F n m else 0) := by
  unfold pairW pairRaw
  congr 1
  refine tsum_congr fun ⟨n,m⟩ => ?_
  by_cases hn : mass G J (pair a x) n = 0
  · simp [pairTerm,hn]
  by_cases hm : mass G (eraseSites G K J) 0 m = 0
  · simp [pairTerm,hm]
  obtain ⟨hb,_⟩ := mass_supported _ _ _ _ hn
  obtain ⟨hc,hs⟩ := mass_supported _ _ _ _ hm
  have h (e) (he : incident G K e) : (n+m) e = n e := by
    rw [Pi.add_apply, hs e (by simp [eraseSites,eraseBonds,replaceOn,he]),add_zero]
  have hi : (G.boundary (n+m) = pair a x ∧ cluster G (n+m) a = K ∧ a ∈ K ∧ x ∈ K) ↔
      cluster G n a = K := by
    constructor
    · exact fun h' => cluster_eq_of_incident G K a _ _ h h'.2.1
    · intro hk
      refine ⟨by rw [Bonds.boundary_add,hb,hc,add_zero],
        cluster_eq_of_incident G K a _ _ (fun e he => (h e he).symm) hk,?_,?_⟩
      · exact hk ▸ mem_cluster_self G n a
      · exact hk ▸ ((mem_cluster G n a x).mpr (source_joined G n a x hb))
  simp only [pairTerm,onTotal,hi]

/-- Exact complement law for any bounded signed test of off-K counts.
The normaliser in the last factor is that of the actual complement. -/
theorem single_exterior_resample (K : Set V) (a x : V) (F : Counts E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hr : Observes (fun e => ¬ incident G K e) F)
    {M : ℝ} (hf : ∀ n, |F n| ≤ M) :
    observe G J (pair a x) (fun n => if cluster G n a = K then F n else 0) =
    observe G J (pair a x) (fun n => if cluster G n a = K then 1 else 0) *
      observe G (eraseSites G K J) 0 F := by
  let L := eraseSites G K J
  let O := fun e => ¬ incident G K e
  let P := fun N => G.boundary N = pair a x ∧ cluster G N a = K ∧ a ∈ K ∧ x ∈ K
  have h1 : replaceOn O J L = J := by
    funext e
    by_cases h : incident G K e <;> simp [L,O,eraseSites,eraseBonds,replaceOn,h]
  have h2 : replaceOn O L J = L := by
    funext e
    by_cases h : incident G K e <;> simp [L,O,eraseSites,eraseBonds,replaceOn,h]
  have hs := weighted_switch G J L (incident G K) O (pair a x) 0 0 P
    (fun _ _ m => F m) (fun _ he ho => (ho he).elim)
    (fun _ _ m _ m' _ h => hr m m' h) (fun _ _ m => hf m) (expose_movable G K a x)
  rw [h1,h2,add_zero,add_zero] at hs
  have sw : pairW G J L (pair a x) 0 (onTotal P (fun n _ => F n)) =
      pairW G J L (pair a x) 0 (onTotal P (fun _ m => F m)) := by
    rw [pairW,pairW,hs]
  rw [expose_support G J K a x,expose_support G J K a x] at sw
  have hb (n m : Counts E) : |if cluster G n a = K then F m else 0| ≤ M := by
    split
    · exact hf _
    · exact abs_zero.trans_le ((abs_nonneg _).trans (hf m))
  rw [pairW_observe _ _ _ _ _ _ (fun n _ => hb n n),pairW_observe _ _ _ _ _ _ hb] at sw
  have hL := eraseSites_nonneg G K J hJ
  simp only [observe_const, correlation_zero G (eraseSites G K J) hL, one_mul] at sw
  refine sw.trans ?_
  rw [← observe_mul_const]
  apply congrArg (observe G J (pair a x))
  funext n
  by_cases h : cluster G n a = K
  · simp [h,L]
  · simp [h,L,observe_const]

omit [Fintype V] in
theorem observe_by_selection {α : Type*} [Fintype α] (A : Bits V) (s : Counts E → α)
    (F : Counts E → ℝ) {M : ℝ} (hf : ∀ n, |F n| ≤ M) :
    observe G J A F =
    ∑ i, observe G J A (fun n => if s n = i then F n else 0) := by
  have h (i : α) (_ : i ∈ univ) :
      Summable (fun n => W G J A n * if s n = i then F n else 0) := by
    refine summable_observe G J A _ (M := M) fun n => ?_
    split
    · exact hf n
    · exact abs_zero.trans_le ((abs_nonneg _).trans (hf n))
  simp only [observe_eq_tsum]
  rw [← Summable.tsum_finsetSum h]
  refine tsum_congr fun n => ?_
  simp [← mul_sum]


omit [Fintype E] [DecidableEq V] in
theorem neutralCount_nonneg (I : E → Prop) (Q : Set V → Prop) (a x b y : V)
    (n m : Counts E) : 0 ≤ neutralCount G I Q a x b y n m := by
  refine sum_nonneg fun S _ => ?_
  unfold neutralIndicator onTotal
  split_ifs <;> simp

omit [Fintype E] [DecidableEq V] in
theorem neutralCount_bound (I : E → Prop) (Q : Set V → Prop) (a x b y : V)
    (n m : Counts E) : |neutralCount G I Q a x b y n m| ≤ Fintype.card (Set V) := by
  rw [abs_of_nonneg (neutralCount_nonneg G I Q a x b y n m)]
  calc
    _ ≤ ∑ _ : Set V, (1 : ℝ) := by
      refine sum_le_sum fun S _ => ?_
      split
      · exact (le_abs_self _).trans (neutralIndicator_bound _ _ _ _ _ _ _ _ _)
      · exact zero_le_one
    _ = _ := by simp

namespace Detector

variable (r : V → ℕ)

omit [Fintype E] [DecidableEq V] [Fintype V] in
theorem arms_mono (C : Cut) {n m : Counts E} (h : n ≤ m) :
    Arms G r C n ⊆ Arms G r C m := by
  rintro x ⟨hx,y,hy,p⟩
  exact ⟨hx,y,hy,p.mono h⟩

omit [Fintype E] [DecidableEq V] [Fintype V] in
theorem stray_off_source (C : Cut) (n : Counts E) (a : V) (K : Set V)
    (hk : cluster G n a = K) (hs : Stray G r C a n) :
    (Arms G r C (keepAt G K 0 n)).Nonempty := by
  obtain ⟨x,⟨hx,y,hy,p⟩,hn⟩ := hs
  let I := belt G r C.m C.l
  have hc (z : V) (hz : z ∈ K) : z ∈ (localCluster G n I x)ᶜ := by
    rw [← hk] at hz
    exact fun h => hn (Joins.trans hz ((Joins.symm h).relax fun _ h' => h'.elim))
  have q : Joins G n (fun e => I e ∨ incident G K e) x y := by
    apply (joins_within_localCluster G n I x y p).relax
    intro e he
    exact he.imp_right fun h => h.imp (hc _) (hc _)
  have he (e : E) (he : ¬ (I e ∨ incident G K e)) : n e = keepAt G K 0 n e := by
    simp [keepAt,replaceOn,(not_or.mp he).2]
  exact ⟨x,hx,y,hy,((joins_congr _ _ _ _ x y he).mp q).relax fun _ h => Or.inl h⟩

omit [Fintype E] [DecidableEq V] [Fintype V] in
/-- Both cross sections lie inside the tested belt. Their distance
to its boundaries is needed for the short-path estimates. -/
theorem arm_sections (hr : Height G r) (C : Cut) (hg : 4*C.m ≤ C.l) (n : Counts E)
    (h : (Arms G r C n).Nonempty) :
    ∃ u v, r u = 2*C.m ∧ r v = C.l/2 ∧ Joins G n (belt G r C.m C.l) u v := by
  obtain ⟨x,hx,y,hy,p⟩ := h
  obtain ⟨v,hv,pv⟩ := hit_upper G r hr n _ _ _ (C.l/2) (by omega) (by omega) p
  obtain ⟨u,hu,pu⟩ := hit_lower G r hr n _ _ _ (2*C.m) (by omega) (by omega) pv.symm
  exact ⟨u,v,hu,hv,pu.symm.relax fun _ he => Or.inl (Or.inl he)⟩

/-- A neutral count on the actual complementary graph. This is the
quantity bounded by neutral_crossing_bound with both pairs repeated. -/
def offCost (C : Cut) (a : V) : ℝ :=
  pairW G J J 0 0 (neutralCount G (belt G r C.m C.l)
    (MeetsBoth (univ.filter fun z => r z = 2*C.m) (univ.filter fun z => r z = C.l/2)) a a a a)

/-- A second sourceless current is added only after fixing the graph.
Any original arm still crosses in the sum on this same graph. -/
theorem arm_neutral (hr : Height G r) (C : Cut) (hg : 4*C.m ≤ C.l)
    (a : V) (hJ : ∀ e, 0 ≤ J e) :
    observe G J 0 (fun n => if (Arms G r C n).Nonempty then 1 else 0) ≤
    offCost G J r C a := by
  let F := fun n => if (Arms G r C n).Nonempty then (1 : ℝ) else 0
  let I := belt G r C.m C.l
  let P := univ.filter fun z => r z = 2*C.m
  let Q := univ.filter fun z => r z = C.l/2
  have hf (n) : |F n| ≤ 1 := by unfold F; split <;> simp
  rw [← pairW_right_observe G J J 0 F hJ hf]
  refine pairW_mono _ _ _ _ _ hJ hJ (fun _ n => hf n)
    (neutralCount_bound _ _ _ _ _ _ _) fun m n _ _ => ?_
  by_cases hp : (Arms G r C n).Nonempty
  · rw [show F n = 1 from if_pos hp]
    obtain ⟨x,y,hx,hy,p⟩ := arm_sections G r hr C hg n hp
    let S := localCluster G (m+n) I x
    have hs : MeetsBoth P Q S :=
      ⟨⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩,Joins.refl _ _ _ _⟩,
        ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩,p.mono le_add_self⟩⟩
    have hn (T : Set V) (_ : T ∈ univ) :
        0 ≤ if MeetsBoth P Q T then neutralIndicator G I a a a a T m n else 0 := by
      unfold neutralIndicator onTotal
      split_ifs <;> simp
    apply le_trans _ (single_le_sum hn (mem_univ S))
    have ht : LocalComponent G I (m+n) S := ⟨x,rfl⟩
    simp [hs,neutralIndicator,OffSource,onTotal,ht]
  · rw [show F n = 0 from if_neg hp]
    exact neutralCount_nonneg _ _ _ _ _ _ _ _ _

/-- The stray event costs the uniform bound on all depleted graphs times
the original source correlation. This includes zero strengths and pairs
with identical endpoints. -/
theorem stray_bound (hr : Height G r) (C : Cut) (hg : 4*C.m ≤ C.l)
    (a x : V) (hJ : ∀ e, 0 ≤ J e)
    {δ : ℝ} (h : ∀ K : Set V, offCost G (eraseSites G K J) r C a ≤ δ) :
    observe G J (pair a x) (fun n => if Stray G r C a n then 1 else 0) ≤
      correlation G J (pair a x) * δ := by
  let s := fun n => cluster G n a
  let f := fun n => if Stray G r C a n then (1 : ℝ) else 0
  have hf (n) : |f n| ≤ 1 := by unfold f; split <;> simp
  rw [observe_by_selection G J _ s f hf,← observe_one,
    observe_by_selection G J _ s _ (fun _ => le_of_eq abs_one),sum_mul]
  refine sum_le_sum fun K _ => ?_
  let F := fun n => if (Arms G r C (keepAt G K 0 n)).Nonempty then (1 : ℝ) else 0
  have hF (n) : |F n| ≤ 1 := by unfold F; split <;> simp
  have hread : Observes (fun e => ¬incident G K e) F := by
    intro n m he
    have hk : keepAt G K 0 n = keepAt G K 0 m := by
      funext e
      by_cases h' : incident G K e
      · simp [keepAt,replaceOn,h']
      · simp [keepAt,replaceOn,h',he e h']
    simp only [F,hk]
  have hL := eraseSites_nonneg G K J hJ
  have hcost : observe G (eraseSites G K J) 0 F ≤ δ := by
    refine le_trans ?_ ((arm_neutral G _ r hr C hg a hL).trans (h K))
    refine observe_mono _ _ _ hL hF (R := 1) (fun n => by split <;> simp) fun n => ?_
    have hle : keepAt G K 0 n ≤ n := le_add_self.trans_eq (keepAt_sum G K n)
    by_cases hv : (Arms G r C (keepAt G K 0 n)).Nonempty
    · rw [show F n = 1 from if_pos hv,if_pos (hv.mono (arms_mono G r C hle))]
    · rw [show F n = 0 from if_neg hv]
      split <;> simp
  apply le_trans _ (mul_le_mul_of_nonneg_left hcost (observe_nonneg G J (pair a x) hJ
    (F := fun n => if cluster G n a = K then 1 else 0) (fun _ => by dsimp; split <;> simp)))
  rw [← single_exterior_resample G J K a x F hJ hread hF]
  refine observe_mono _ _ _ hJ (L := 1) (R := 1) ?_ ?_ ?_
  · intro n
    split
    · exact hf _
    · simp
  · intro n
    split
    · exact hF _
    · simp
  · intro n
    by_cases hk : cluster G n a = K
    · by_cases hs : Stray G r C a n
      · simp [s,hk,f,F,hs,stray_off_source G r C n a K hk hs]
      · simp only [s,hk,f,if_neg hs,if_true,F]
        split <;> simp
    · simp [s,hk]

end Detector

end
end IsingCurrent
