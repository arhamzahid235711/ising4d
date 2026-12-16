import Ising4D.formal.PalmWeights

/-!
# Joint tests, independent copies and localisation errors

A separated estimate here always quantifies over *joint* bounded
tests of the two observations. Tensorisation costs the sum of the
errors for each independent arm. Replacing a detector by the desired
observation costs twice its error probability on each side of the
comparison.
-/

namespace IsingLattice.PalmWeights

open Filter
open scoped Classical Topology
noncomputable section

variable {α γ A B C D : Type*} {P : PalmWeights α} {Q : PalmWeights γ}
  {X : α → A} {Y : α → B} {Z : γ → C} {T : γ → D} {δ ε η : ℝ}

def Split (P : PalmWeights α) (X : α → A) (Y : α → B) (δ : ℝ) : Prop :=
  ∀ f : A → B → ℝ, (∀ a b, |f a b| ≤ 1) →
    |P.avg (fun i => f (X i) (Y i)) -
      P.avg (fun i => P.avg (fun j => f (X i) (Y j)))| ≤ δ

theorem Split.map (h : P.Split X Y δ) (g : A → C) (k : B → D) :
    P.Split (fun i => g (X i)) (fun i => k (Y i)) δ :=
  fun f hf => h (fun x y => f (g x) (k y)) fun _ _ => hf _ _

private theorem chain {a b c δ ε : ℝ} (h : |a-b| ≤ δ) (k : |b-c| ≤ ε) : |a-c| ≤ δ+ε :=
  (abs_sub_le a b c).trans (add_le_add h k)

/-- The two input pairs of observations need not have the same law. -/
theorem Split.prod (hP : P.Split X Y δ) (hQ : Q.Split Z T ε) :
    (P.prod Q).Split (fun p => (X p.1,Z p.2)) (fun p => (Y p.1,T p.2)) (δ+ε) := by
  intro f hf
  let g (a : A) (b : B) := Q.avg (fun j => Q.avg (fun k => f (a,Z j) (b,T k)))
  have hg : ∀ a b, |g a b| ≤ 1 :=
    fun a b => Q.avg_abs fun _ => Q.avg_abs fun _ => hf _ _
  have h₁ : |P.avg (fun i => Q.avg (fun j => f (X i,Z j) (Y i,T j))) -
      P.avg (fun i => g (X i) (Y i))| ≤ ε :=
    P.avg_diff (fun i => Q.avg_abs fun j => hf _ _) (fun i => hg _ _)
      (fun i => hQ (fun z t => f (X i,z) (Y i,t)) (fun z t => hf _ _))
  have h₂ := hP g hg
  rw [add_comm]
  refine le_trans (le_of_eq ?_) (chain h₁ h₂)
  congr 2
  · exact (P.avg_prod Q (fun p => hf (X p.1,Z p.2) (Y p.1,T p.2)))
  · rw [P.avg_prod Q (fun p => (P.prod Q).avg_abs
        (fun q => hf (X p.1,Z p.2) (Y q.1,T q.2)))]
    congr 1
    funext i
    trans Q.avg (fun j => P.avg (fun k => Q.avg (fun l => f (X i,Z j) (Y k,T l))))
    · congr 1
      funext j
      exact P.avg_prod Q (fun p => hf (X i,Z j) (Y p.1,T p.2))
    · exact Q.avg_comm P (F := fun j k => Q.avg (fun l => f (X i,Z j) (Y k,T l)))
        (fun j k => Q.avg_abs fun l => hf _ _)

/-- A bad event is evaluated under the original law. -/
def failure (P : PalmWeights α) (E : α → Prop) : ℝ :=
  P.avg (fun i => if E i then 1 else 0)

theorem bad_bound (E : α → Prop) (i : α) : |if E i then (1:ℝ) else 0| ≤ 1 := by
  split <;> simp

theorem failure_le {E F : α → Prop} (h : ∀ i, E i → F i) : P.failure E ≤ P.failure F := by
  refine P.avg_le (bad_bound E) (bad_bound F) fun i => ?_
  by_cases he : E i
  · simp [he,h i he]
  · by_cases hf : F i <;> simp [he,hf]

theorem failure_prod {E : α → Prop} {F : γ → Prop} :
    (P.prod Q).failure (fun p => E p.1 ∨ F p.2) ≤ P.failure E + Q.failure F := by
  let f (p : α × γ) : ℝ := if E p.1 then 1 else 0
  let g (p : α × γ) : ℝ := if F p.2 then 1 else 0
  have hf : ∀ p, |f p| ≤ 1 := fun p => bad_bound E p.1
  have hg : ∀ p, |g p| ≤ 1 := fun p => bad_bound F p.2
  have hl : ∀ p, |f p + g p| ≤ 1+1 := fun p =>
    (abs_add _ _).trans (add_le_add (hf p) (hg p))
  have ha : (P.prod Q).avg f = P.failure E := by
    rw [avg_prod _ _ hf]
    unfold failure
    congr 1
    funext i
    exact Q.avg_const (if E i then 1 else 0)
  have hb : (P.prod Q).avg g = Q.failure F := by
    rw [avg_prod _ _ hg]
    exact P.avg_const (Q.avg (fun j => if F j then 1 else 0))
  rw [← ha,← hb,← avg_add _ hf hg]
  refine avg_le _ (bad_bound _) hl fun p => ?_
  by_cases h : E p.1 <;> by_cases k : F p.2 <;> simp [f,g,h,k]

/-- One replacement, with equality required only on the good event. -/
theorem avg_replace {E : α → Prop} {f g : α → ℝ} (hf : ∀ i, |f i| ≤ 1)
    (hg : ∀ i, |g i| ≤ 1) (he : ∀ i, ¬ E i → f i = g i) :
    |P.avg f - P.avg g| ≤ 2 * P.failure E := by
  let b (i : α) : ℝ := if E i then 1 else 0
  have hu : ∀ i, |2 * b i| ≤ 2 := fun i => by
    by_cases h : E i <;> simp [b,h]
  have h : ∀ i, |f i - g i| ≤ 2 * b i := by
    intro i
    by_cases h : E i
    · simp only [b,if_pos h,mul_one]
      exact (abs_sub _ _).trans (by linarith [hf i,hg i])
    · simp [b,h,he i h]
  have hd : ∀ i, |f i - g i| ≤ 1+1 :=
    fun i => (abs_sub _ _).trans (add_le_add (hf i) (hg i))
  have ht := P.avg_le (f := fun i => |f i - g i|)
    (fun i => by rw [abs_abs]; exact hd i) hu h
  rw [avg_mul] at ht
  rw [← avg_sub _ hf hg]
  refine le_trans ?_ ht
  apply abs_le.mpr
  constructor
  · have hh := P.avg_le (f := fun i => (-1)*|f i - g i|) (M := 1+1)
      (fun i => by simp only [abs_mul,abs_neg,abs_one,one_mul,abs_abs]; exact hd i)
      hd (fun i => by simpa using neg_abs_le (f i - g i))
    rwa [avg_mul,neg_one_mul] at hh
  · exact P.avg_le hd (fun i => by rw [abs_abs]; exact hd i) fun i => le_abs_self _

theorem failure_union {E F : α → Prop} :
    P.failure (fun i => E i ∨ F i) ≤ P.failure E + P.failure F := by
  have hl (i : α) :
      |(if E i then (1:ℝ) else 0) + (if F i then (1:ℝ) else 0)| ≤ 1+1 :=
    (abs_add _ _).trans (add_le_add (bad_bound E i) (bad_bound F i))
  rw [failure,failure,failure,← avg_add _ (bad_bound E) (bad_bound F)]
  refine avg_le _ (bad_bound _) hl fun i => ?_
  by_cases h : E i <;> by_cases k : F i <;> simp [h,k]

/-- Mismatches refer to the actual sampled state. No estimate after
conditioning on its component or on a marked visit is assumed. -/
theorem Split.replace (hP : P.Split X Y δ) (X' : α → A) (Y' : α → B)
    {E F : α → Prop} (hX : ∀ i, ¬ E i → X' i = X i) (hY : ∀ i, ¬ F i → Y' i = Y i)
    (hE : P.failure E ≤ ε) (hF : P.failure F ≤ η) :
    P.Split X' Y' (δ + 4*(ε+η)) := by
  intro f hf
  have h₁ : |P.avg (fun i => f (X' i) (Y' i)) - P.avg (fun i => f (X i) (Y i))| ≤
      2*(ε+η) := by
    apply le_trans (avg_replace (E := fun i => E i ∨ F i)
      (fun i => hf (X' i) (Y' i)) (fun i => hf (X i) (Y i))
      (fun i hi => by rw [hX i (not_or.mp hi).1,hY i (not_or.mp hi).2]))
    exact mul_le_mul_of_nonneg_left (failure_union.trans (add_le_add hE hF)) (by norm_num)
  have h₂ : |P.avg (fun i => P.avg (fun j => f (X i) (Y j))) -
      P.avg (fun i => P.avg (fun j => f (X' i) (Y' j)))| ≤ 2*(ε+η) := by
    rw [← P.avg_prod P (F := fun p => f (X p.1) (Y p.2)) (fun _ => hf _ _),
      ← P.avg_prod P (F := fun p => f (X' p.1) (Y' p.2)) (fun _ => hf _ _)]
    apply le_trans (avg_replace (E := fun p : α × α => E p.1 ∨ F p.2)
      (fun p => hf (X p.1) (Y p.2)) (fun p => hf (X' p.1) (Y' p.2))
      (fun p hi => by rw [hX p.1 (not_or.mp hi).1,hY p.2 (not_or.mp hi).2]))
    exact mul_le_mul_of_nonneg_left (failure_prod.trans (add_le_add hE hF)) (by norm_num)
  exact le_trans (chain h₁ (chain (hP f hf) h₂)) (le_of_eq (by ring))

variable {I : Type*} {l : Filter I} {W : I → Type*} (R : ∀ i, PalmWeights (W i))
  (V : ∀ i, W i → α)

theorem eventually_prod_point
    (he : ∀ x, ∀ᶠ i in l, (R i).point (V i) x = P.w x) (x : α × α) :
    ∀ᶠ i in l, ((R i).prod (R i)).point (fun p => (V i p.1,V i p.2)) x =
      (P.prod P).w x := by
  rcases x with ⟨x,y⟩
  filter_upwards [he x,he y] with i hx hy
  rw [point_prod, hx, hy]
  rfl

/-- Joint testing also passes through the independent product.
This uses tightness of the actual component distribution. -/
theorem split_limit [l.NeBot]
    (he : ∀ x, ∀ᶠ i in l, (R i).point (V i) x = P.w x)
    (hk : ∀ᶠ i in l, (R i).Split (fun z => X (V i z)) (fun z => Y (V i z)) δ) :
    P.Split X Y δ := by
  intro f hf
  have h₁ := avg_tendsto R V P he (fun x => f (X x) (Y x)) (fun _ => hf _ _)
  have h₂ := avg_tendsto (fun i => (R i).prod (R i)) (fun i p => (V i p.1,V i p.2)) (P.prod P)
    (eventually_prod_point R V he) (fun p => f (X p.1) (Y p.2)) (fun _ => hf _ _)
  rw [← P.avg_prod P (F := fun p => f (X p.1) (Y p.2)) (fun _ => hf _ _)]
  apply le_of_tendsto (h₁.sub h₂).abs
  filter_upwards [hk] with i hi
  change |(R i).avg (fun z => f (X (V i z)) (Y (V i z))) -
    ((R i).prod (R i)).avg (fun p => f (X (V i p.1)) (Y (V i p.2)))| ≤ δ
  rw [avg_prod _ _ (fun p => hf (X (V i p.1)) (Y (V i p.2)))]
  exact hi f hf

end
end IsingLattice.PalmWeights
