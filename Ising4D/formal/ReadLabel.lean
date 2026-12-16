import Ising4D.formal.TwoCut
import Ising4D.formal.Terminal

/-!
# Reading the terminal label beyond a cut

A single current with source pair ax has exactly one odd vertex
strictly beyond N+1 if the root lies inside N and x lies beyond N+1.
This remains true through arbitrary reductions of positive couplings.
We use an option type for the invisible case, which includes a repeated
label at the root. A joint endpoint test can therefore be evaluated
using exterior counts only, up to a specified omitted terminal mass.
-/

namespace IsingCurrent.Detector

noncomputable section

open Finset Endpoint
open scoped Classical

variable {E V Γ : Type*} {α : Sort*}

def Uses (I : E → Prop) (F : Counts E → Counts E → α) : Prop :=
  ∀ n m n' m', (∀ e, I e → n e = n' e) → (∀ e, I e → m e = m' e) → F n m = F n' m'

theorem Uses.enlarge {I K : E → Prop} {F : Counts E → Counts E → α}
    (h : Uses I F) (hk : ∀ e, I e → K e) : Uses K F :=
  fun n m n' m' hn hm => h n m n' m' (fun e he => hn e (hk e he))
    (fun e he => hm e (hk e he))

theorem Uses.opposite {I : E → Prop} {P : Event E} (hp : Uses I P) :
    Uses I (Detector.opposite P) :=
  fun n m n' m' hn hm => congrArg Not (hp n m n' m' hn hm)

theorem Uses.avoid {I : E → Prop} {P Q : Event E} (hp : Uses I P) (hq : Uses I Q) :
    Uses I (Detector.avoid P Q) := by
  intro n m n' m' hn hm
  unfold Detector.avoid
  rw [hp n m n' m' hn hm,hq n m n' m' hn hm]

theorem Uses.eventTest {I : E → Prop} {P : Event E} (hp : Uses I P) :
    Uses I (IsingCurrent.eventTest P) := by
  intro n m n' m' hn hm
  exact if_congr (Iff.of_eq (hp n m n' m' hn hm)) rfl rfl

theorem Uses.mul {I : E → Prop} {F H : Counts E → Counts E → ℝ}
    (hf : Uses I F) (hh : Uses I H) : Uses I (fun n m => F n m * H n m) :=
  fun n m n' m' hn hm => congrArg₂ (· * ·) (hf n m n' m' hn hm) (hh n m n' m' hn hm)

theorem uses_sure (I : E → Prop) : Uses I sure := fun _ _ _ _ _ _ => rfl

variable (G : Bonds E V) (r : V → ℕ)

def inside (R : ℕ) (e : E) : Prop := ¬ above G r R e
def outside (R : ℕ) (e : E) : Prop := ¬ below G r (R+1) e

theorem uses_local (s R : ℕ) (a b : V) (hs : s ≤ R) :
    Uses (inside G r R) (Local G r s a b) := by
  intro n m n' m' hn hm
  apply congrArg Not
  apply propext
  apply joins_congr
  intro e he
  have hi : inside G r R e := by
    unfold inside above
    unfold above at he
    omega
  rw [Pi.add_apply, Pi.add_apply, hn e hi, hm e hi]

private theorem arms_agree (C : Cut) (n m : Counts E)
    (h : ∀ e, ¬ belt G r C.m C.l e → n e = m e) :
    Arms G r C n = Arms G r C m := by
  ext x
  simp only [Arms,Set.mem_setOf_eq,joins_congr G n m _ x _ h]

private theorem passage_uses (C : Cut) (I K : E → Prop)
    (ha : ∀ e, ¬ belt G r C.m C.l e → I e) (hp : ∀ e, ¬ K e → I e) :
    Uses I (fun n m => Passage G (n+m) K (Arms G r C n) (Arms G r C m)) := by
  intro n m n' m' hn hm
  have h (e) (he : ¬ K e) : (n+m) e = (n'+m') e := by
    rw [Pi.add_apply,Pi.add_apply,hn e (hp e he),hm e (hp e he)]
  simp only [Passage,arms_agree G r C n n' (fun e he => hn e (ha e he)),
    arms_agree G r C m m' (fun e he => hm e (ha e he)),joins_congr G _ _ _ _ _ h]

theorem uses_exterior (C : Cut) (N : ℕ) (h : N < C.m) :
    Uses (outside G r N) (Exterior G r C) := by
  apply passage_uses
  · intro e he
    unfold outside below
    unfold belt above below at he
    omega
  · intro e he
    unfold outside below
    unfold below at he
    omega

theorem uses_capped (C : Cut) (R : ℕ) (h : C.l ≤ R) :
    Uses (inside G r R) (Capped G r C R) := by
  apply passage_uses
  · intro e he
    unfold inside above
    unfold belt above below at he
    omega
  · intro e he
    exact fun hv => he (Or.inr hv)

private def select (S : Set V) : Option V :=
  if h : S.Nonempty then some h.choose else none

section Label

variable [Fintype E] [DecidableEq V]

/-- A fixed value on arbitrary counts, unique on the relevant support. -/
def label (N : ℕ) (n : Counts E) : Option V :=
  select {v | N+1 < r v ∧ G.boundary n v = 1}

theorem label_source (N : ℕ) (a x : V) (ha : r a ≤ N) (n : Counts E)
    (hn : G.boundary n = pair a x) :
    label G r N n = if N+1 < r x then some x else none := by
  let S : Set V := {v | N+1 < r v ∧ G.boundary n v = 1}
  have hS (v : V) : v ∈ S ↔ N+1 < r v ∧ v = x := by
    by_cases ht : N+1 < r v
    · have hv : v ≠ a := by intro h; subst v; omega
      by_cases h : v = x
      · subst v
        simp [S,hn,pair,site,ht,hv]
      · simp [S,hn,pair,site,ht,hv,h]
    · simp [S,ht]
  change select S = _
  by_cases hx : N+1 < r x
  · have h : S.Nonempty := ⟨x,(hS _).mpr ⟨hx,rfl⟩⟩
    rw [select,dif_pos h,if_pos hx,(hS h.choose).mp h.choose_spec |>.2]
  · have h : ¬ S.Nonempty := by
      rintro ⟨v,hv⟩
      obtain ⟨hh,rfl⟩ := (hS v).mp hv
      exact hx hh
    rw [select,dif_neg h,if_neg hx]

theorem label_uses (hr : Height G r) (N : ℕ) (n m : Counts E)
    (h : ∀ e, outside G r N e → n e = m e) : label G r N n = label G r N m := by
  apply congrArg select
  ext v
  by_cases hv : N+1 < r v
  · have hb : G.boundary n v = G.boundary m v := by
      refine sum_congr rfl fun e he => ?_
      have hi : outside G r N e := by
        obtain ⟨hl,hu⟩ := hr e
        unfold outside below
        rcases (G.mem_inc _ _).mp he with h|h <;> rw [h] at hv <;> omega
      rw [h e hi]
    simp [hb]
  · simp [hv]

variable [AddCommGroup Γ] (ι : V ↪ Γ)

def readTest (N : ℕ) (f : Γ → ℝ) (n m : Counts E) : ℝ :=
  match label G r N n, label G r N m with
  | some x, some y => f (ι x - ι y)
  | _, _ => 0

theorem readTest_uses (hr : Height G r) (N : ℕ) (f : Γ → ℝ) :
    Uses (outside G r N) (readTest G r ι N f) := by
  intro n m n' m' hn hm
  unfold readTest
  rw [label_uses G r hr N n n' hn,label_uses G r hr N m m' hm]

theorem readTest_bound (N : ℕ) (f : Γ → ℝ) (hf : ∀ v, |f v| ≤ 1) (n m : Counts E) :
    |readTest G r ι N f n m| ≤ 1 := by
  unfold readTest
  split
  · exact hf _
  · simp

theorem readTest_source (N : ℕ) (a x b y : V) (ha : r a ≤ N) (hb : r b ≤ N)
    (n m : Counts E) (hn : G.boundary n = pair a x) (hm : G.boundary m = pair b y)
    (f : Γ → ℝ) :
    readTest G r ι N f n m =
      if N+1 < r x ∧ N+1 < r y then f (ι x - ι y) else 0 := by
  unfold readTest
  rw [label_source G r N a x ha n hn,label_source G r N b y hb m hm]
  by_cases hx : N+1 < r x <;> by_cases hy : N+1 < r y <;> simp [hx,hy]


end Label

section Draw

variable [Fintype E] [Fintype V] [LinearOrder V] [AddCommGroup Γ]
variable (J : E → ℝ) (ι : V ↪ Γ) (w : ℝ) (a b : V)

/-- A joint integral with both labels summed against the same fixed
external weight. F reads the counts and neither label directly. -/
def draw (F : Counts E → Counts E → ℝ) : ℝ :=
  ∑ x, ∑ y, w ^ 2 * pairW G J J (pair a x) (pair b y) F

def masked (N : ℕ) (P : Event E) (f : Γ → ℝ) (n m : Counts E) : ℝ :=
  eventTest P n m * readTest G r ι N f n m

def unread (N : ℕ) : ℝ :=
  ∑ x, ∑ y, w ^ 2 * (correlation G J (pair a x) * correlation G J (pair b y)) *
    (if N+1 < r x ∧ N+1 < r y then 0 else 1)

def row (a : V) : ℝ :=
  ∑ x, w * correlation G J (pair a x)

def nearRow (a : V) (N : ℕ) : ℝ :=
  ∑ x, if r x ≤ N+1 then w * correlation G J (pair a x) else 0

theorem row_terminal (a : V) :
    row G J w a = terminalRow G J ∅ a (fun _ => w) := by
  simp [row,terminalRow_eq_sum,terminalWeight]

theorem draw_event (P : Event E) :
    draw G J w a b (eventTest P) = massAt G J w a b P := rfl

theorem draw_one : draw G J w a b (fun _ _ => 1) = total G J ι w a b (fun _ => 1) := by
  simp only [draw,total,pairW_one,mul_one]

theorem total_rows :
    total G J ι w a b (fun _ => 1) = row G J w a * row G J w b := by
  simp only [total,row,sum_mul,mul_one]
  simp only [mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring

theorem signal_sure (f : Γ → ℝ) : signal G J ι w a b sure f = total G J ι w a b f := by
  have h (x y : V) : pairEvent G J a x b y sure =
      correlation G J (pair a x) * correlation G J (pair b y) := by
    unfold pairEvent
    rw [← pairW_one]
    refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
    simp [eventTest,sure]
  simp only [signal,total,h]

theorem cov_sure (f : Γ → ℝ) : cov G J ι w a b sure f = 0 := by
  rw [cov_eq,← signal_one G J ι,signal_sure,signal_sure,sub_self]

theorem massAt_le (hJ : ∀ e, 0 ≤ J e) (P : Event E) :
    massAt G J w a b P ≤ total G J ι w a b (fun _ => 1) := by
  rw [← massAt_compl G J ι w a b P]
  exact le_add_of_nonneg_right (massAt_nonneg G J w a b hJ _)

theorem signal_bound (hJ : ∀ e, 0 ≤ J e) (P : Event E) (f : Γ → ℝ)
    (hf : ∀ v, |f v| ≤ 1) :
    |signal G J ι w a b P f| ≤ massAt G J w a b P := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  have h := mul_nonneg (sq_nonneg w) (pairEvent_nonneg G J a x b y hJ P)
  rw [abs_mul,abs_of_nonneg h]
  exact mul_le_of_le_one_right h (hf _)

theorem unread_nonneg (hJ : ∀ e, 0 ≤ J e) (N : ℕ) :
    0 ≤ unread G r J w a b N := by
  refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
  refine mul_nonneg (mul_nonneg (sq_nonneg w) (mul_nonneg
    (correlation_nonneg G J (pair a x) hJ) (correlation_nonneg G J (pair b y) hJ))) ?_
  split <;> simp

theorem unread_bound (hJ : ∀ e, 0 ≤ J e) (N : ℕ) :
    unread G r J w a b N ≤
      nearRow G r J w a N * row G J w b + row G J w a * nearRow G r J w b N := by
  simp only [unread,row,nearRow,sum_mul]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  have h := mul_nonneg (sq_nonneg w) (mul_nonneg
    (correlation_nonneg G J (pair a x) hJ) (correlation_nonneg G J (pair b y) hJ))
  by_cases hx : N+1 < r x <;> by_cases hy : N+1 < r y <;>
    simp only [← not_lt,hx,hy,and_true,and_false,if_true,if_false,not_true_eq_false,
      not_false_eq_true] <;> linarith only [h]

omit [Fintype V] in
theorem masked_uses (hr : Height G r) (N : ℕ) (P : Event E)
    (hp : Uses (outside G r N) P) (f : Γ → ℝ) :
    Uses (outside G r N) (masked G r ι N P f) :=
  hp.eventTest.mul (readTest_uses G r ι hr N f)

omit [Fintype V] in
theorem masked_bound (N : ℕ) (P : Event E) (f : Γ → ℝ)
    (hf : ∀ v, |f v| ≤ 1) (n m : Counts E) :
    |masked G r ι N P f n m| ≤ 1 := by
  rw [masked,abs_mul]
  exact mul_le_one₀ (eventTest_bound _ _ _) (abs_nonneg _) (readTest_bound G r ι N f hf n m)

theorem masked_exact (N : ℕ) (ha : r a ≤ N) (hb : r b ≤ N) (P : Event E) (f : Γ → ℝ) :
    draw G J w a b (masked G r ι N P f) =
    ∑ x, ∑ y, w^2 * pairEvent G J a x b y P *
      (if N+1 < r x ∧ N+1 < r y then f (ι x - ι y) else 0) := by
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [mul_assoc,pairEvent,← pairW_mul_const]
  apply congrArg (w^2 * ·)
  refine pairW_congr_sources _ _ _ _ _ fun n m hn hm => ?_
  rw [masked,readTest_source G r ι N a x b y ha hb n m hn hm]

/-- Visibility error under the full weighted mass. P may be any joint
event of both currents, with no lower bound on its mass. -/
theorem signal_read (N : ℕ) (ha : r a ≤ N) (hb : r b ≤ N)
    (hJ : ∀ e, 0 ≤ J e) (P : Event E) (f : Γ → ℝ) (hf : ∀ v, |f v| ≤ 1) :
    |signal G J ι w a b P f - draw G J w a b (masked G r ι N P f)| ≤
      unread G r J w a b N := by
  rw [masked_exact G r J ι w a b N ha hb]
  simp only [signal,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  by_cases h : N+1 < r x ∧ N+1 < r y
  · simp [h]
  rw [if_neg h,if_neg h,mul_zero,sub_zero,mul_one,abs_mul,
    abs_of_nonneg (mul_nonneg (sq_nonneg w) (pairEvent_nonneg G J a x b y hJ P))]
  apply (mul_le_of_le_one_right
    (mul_nonneg (sq_nonneg w) (pairEvent_nonneg G J a x b y hJ P)) (hf _)).trans
  rw [← pairEvent_compl G J a x b y P]
  exact mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (pairEvent_nonneg G J a x b y hJ _)) (sq_nonneg w)

end Draw

end
end IsingCurrent.Detector
