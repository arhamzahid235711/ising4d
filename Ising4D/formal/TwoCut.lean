import Ising4D.formal.Stray
import Ising4D.formal.Endpoint

/-!
# Transmitting a weighted endpoint difference past two cuts

All measures here are finite current masses on actual finite graphs,
with a single full terminal weight w. The centring uses total mass:
an event P has centred integral M E[f;P] - E[f] E[1;P]. This makes
sense on a free box and also at mass zero.

The deterministic detector supplies a pathwise indicator inequality.
The second cut allows the small intermediate loss to be multiplied
by a second exterior probability. The final comparison retains the
earlier survival factor before any normalisation. Numerical estimates
for the displayed defects remain analytic inputs.
-/

namespace IsingCurrent.Detector

noncomputable section

open CurrentSwitch Finset Endpoint
open scoped Classical

variable {E V Γ : Type*}

abbrev Event (E : Type*) := Counts E → Counts E → Prop

def avoid (P Q : Event E) : Event E := fun n m => P n m ∧ ¬ Q n m
def both (P Q : Event E) : Event E := fun n m => P n m ∧ Q n m
def opposite (P : Event E) : Event E := fun n m => ¬ P n m

variable (G : Bonds E V) (r : V → ℕ)

def FarApart (a b : V) : Event E := fun n m => ¬ Joined G (n+m) a b
def Local (R : ℕ) (a b : V) : Event E := fun n m =>
  ¬ Joins G (n+m) (above G r R) a b

def Bad (C D : Cut) (a b : V) : Event E := fun n m =>
  Stray G r C a n ∨ Stray G r C b m ∨
  ¬ (Direct G r C a n ∧ Direct G r D a n) ∨
  ¬ (Direct G r C b m ∧ Direct G r D b m) ∨
  ¬ Clear G r C a b n m ∨ ¬ Clear G r D a b n m

theorem local_early (s R : ℕ) (a b : V) (hs : s ≤ R) (n m : Counts E)
    (h : Local G r R a b n m) : Local G r s a b n m := by
  intro p
  apply h
  apply p.relax
  intro e he
  unfold above at he ⊢
  omega

def oneIf (P : Prop) : ℝ := if P then 1 else 0

private theorem indicator_case (A R L O U V B : Prop)
    (har : A → R) (hrl : R → L) (huo : U → O)
    (h₁ : ¬ B → A → ¬ O) (h₂ : ¬ B → R → ¬ A → O)
    (h₃ : ¬ B → O → ¬ U → V) :
    |oneIf A - oneIf (L ∧ ¬ O) + oneIf ((L ∧ ¬ R) ∧ ¬ U)| ≤
    oneIf B + oneIf ((L ∧ ¬ R) ∧ V) := by
  unfold oneIf
  by_cases hr : R
  · have hl := hrl hr
    by_cases hb : B
    · by_cases ha : A <;> by_cases ho : O <;> simp [hb,hl,hr,ha,ho]
    · by_cases ha : A
      · simp [hb,hl,hr,ha,h₁ hb ha]
      · simp [hb,hl,hr,ha,h₂ hb hr ha]
  have ha := mt har hr
  by_cases hl : L
  · by_cases ho : O
    · by_cases hu : U
      · split_ifs <;> simp_all
      · by_cases hb : B
        · by_cases hv : V <;> simp [ha,hr,hl,ho,hu,hb,hv]
        · simp [ha,hr,hl,ho,hu,hb,h₃ hb ho hu]
    · have hu := mt huo ho
      by_cases hb : B <;> by_cases hv : V <;> simp [ha,hr,hl,ho,hu,hb,hv]
  · by_cases hb : B <;> simp [ha,hl,hb]

/-- The intermediate loss is local through D.R after replacing the
first detector by its truncation. The price is a *joint* late event. -/
theorem indicator_balance (hr : Height G r) (C D : Cut) (hCD : C.l ≤ D.m)
    (a b : V) (ha : r a ≤ C.m) (hb : r b ≤ C.m)
    (L : Event E) (hl : ∀ n m, Local G r C.R a b n m → L n m) (n m : Counts E) :
    let loss := avoid L (Local G r C.R a b)
    |eventTest (FarApart G a b) n m -
        eventTest (avoid L (Exterior G r C)) n m +
        eventTest (avoid loss (Capped G r C D.R)) n m| ≤
      eventTest (Bad G r C D a b) n m +
        eventTest (both loss (Exterior G r D)) n m := by
  refine indicator_case (FarApart G a b n m) (Local G r C.R a b n m) (L n m)
    (Exterior G r C n m) (Capped G r C D.R n m) (Exterior G r D n m)
    (Bad G r C D a b n m) ?_ (hl n m) (capped_exterior G r C D.R n m) ?_ ?_ ?_
  · exact fun hn p => hn (p.relax fun _ hf => hf.elim)
  · intro h hs ho
    exact h ((false_positive G r C a b n m ho hs).imp_right Or.inl)
  · intro h hp hs
    unfold Bad at h
    push_neg at h
    exact first_cut G r hr C a b n m ha hb h.2.2.1.1 h.2.2.2.1.1 h.2.2.2.2.1
      (not_not.mp hs) hp
  · intro h ho hu
    unfold Bad at h
    push_neg at h
    exact second_cut G r hr C D a b n m hCD ha hb h.2.2.1.2 h.2.2.2.1.2 h.2.2.2.2.2 ho hu

section Events

variable [Fintype E] [DecidableEq V] (J : E → ℝ)

private theorem abs_pairW (A B : Bits V) (hJ : ∀ e, 0 ≤ J e)
    (F H : Counts E → Counts E → ℝ) {M : ℝ}
    (hH : ∀ n m, |H n m| ≤ M) (h : ∀ n m, |F n m| ≤ H n m) :
    |pairW G J J A B F| ≤ pairW G J J A B H := by
  have hF (n m : Counts E) : |F n m| ≤ M :=
    (h n m).trans ((le_abs_self _).trans (hH n m))
  rw [pairW_observe _ _ _ _ _ _ hF,pairW_observe _ _ _ _ _ _ hH]
  exact observe_abs_mono _ _ _ hJ (fun n => observe_abs_le G J B hJ (hH n))
    (fun n => observe_abs_mono G J B hJ (hH n) (h n))

def pairEvent (a x b y : V) (P : Event E) : ℝ :=
  pairW G J J (pair a x) (pair b y) (eventTest P)

theorem pairEvent_nonneg (a x b y : V) (hJ : ∀ e, 0 ≤ J e) (P : Event E) :
    0 ≤ pairEvent G J a x b y P := by
  unfold pairEvent
  rw [pairW_eq_tsum]
  refine tsum_nonneg fun p => mul_nonneg (mul_nonneg
    (W_nonneg G J _ hJ p.1) (W_nonneg G J _ hJ p.2)) ?_
  unfold eventTest
  split <;> simp

theorem pairEvent_compl (a x b y : V) (P : Event E) :
    pairEvent G J a x b y P + pairEvent G J a x b y (opposite P) =
      correlation G J (pair a x) * correlation G J (pair b y) := by
  unfold pairEvent
  rw [← pairW_add _ _ _ _ _ _ _ (eventTest_bound _) (eventTest_bound _),← pairW_one]
  refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
  by_cases hp : P n m <;> simp [eventTest,opposite,hp]

theorem pairEvent_balance (a x b y : V) (hJ : ∀ e, 0 ≤ J e)
    (A B C D L : Event E)
    (h : ∀ n m, |eventTest A n m - eventTest B n m + eventTest C n m| ≤
        eventTest D n m + eventTest L n m) :
    |pairEvent G J a x b y A - pairEvent G J a x b y B + pairEvent G J a x b y C| ≤
      pairEvent G J a x b y D + pairEvent G J a x b y L := by
  have hb (P Q : Event E) (n m : Counts E) :
      |eventTest P n m - eventTest Q n m| ≤ 1 + (1 : ℝ) :=
    (abs_sub _ _).trans (add_le_add (eventTest_bound _ _ _) (eventTest_bound _ _ _))
  unfold pairEvent
  rw [← pairW_difference _ _ _ _ _ _ _ (eventTest_bound _) (eventTest_bound _),
    ← pairW_add _ _ _ _ _ _ _ (hb _ _) (eventTest_bound _),
    ← pairW_add _ _ _ _ _ _ _ (eventTest_bound _) (eventTest_bound _)]
  refine abs_pairW _ _ _ _ hJ _ _ (M := 1 + 1) ?_ h
  exact fun n m => (abs_add_le _ _).trans
    (add_le_add (eventTest_bound _ _ _) (eventTest_bound _ _ _))


theorem pairEvent_union (a x b y : V) (hJ : ∀ e, 0 ≤ J e) (P Q : Event E) :
    pairEvent G J a x b y (fun n m => P n m ∨ Q n m) ≤
    pairEvent G J a x b y P + pairEvent G J a x b y Q := by
  unfold pairEvent
  rw [← pairW_add _ _ _ _ _ _ _ (eventTest_bound _) (eventTest_bound _)]
  refine pairW_mono _ _ _ _ _ hJ hJ (eventTest_bound _) (R := 1+1) ?_ ?_
  · exact fun n m => (abs_add_le _ _).trans
      (add_le_add (eventTest_bound _ _ _) (eventTest_bound _ _ _))
  · intro n m _ _
    by_cases hp : P n m <;> by_cases hq : Q n m <;> simp [eventTest,hp,hq]

theorem pairEvent_first (a x b y : V) (P : Counts E → Prop) :
    pairEvent G J a x b y (fun n _ => P n) =
    observe G J (pair a x) (fun n => if P n then 1 else 0) * correlation G J (pair b y) := by
  unfold pairEvent
  rw [pairW_observe _ _ _ _ _ _ (eventTest_bound _)]
  change observe G J (pair a x) (fun n => observe G J (pair b y)
    (fun _ => if P n then 1 else 0)) = _
  simp only [observe_const,observe_const_mul,mul_comm]

theorem pairEvent_second (a x b y : V) (P : Counts E → Prop) :
    pairEvent G J a x b y (fun _ m => P m) =
    correlation G J (pair a x) * observe G J (pair b y) (fun m => if P m then 1 else 0) := by
  unfold pairEvent
  rw [pairW_observe _ _ _ _ _ _ (eventTest_bound _)]
  exact observe_const G J (pair a x) (observe G J (pair b y) (fun m => if P m then 1 else 0))

variable [Fintype V]

/-- Detour mass of just one single current, in its original normalisation. -/
def detour (C D : Cut) (a x : V) : ℝ := observe G J (pair a x)
    (fun n => oneIf (¬ (Direct G r C a n ∧ Direct G r D a n)))

/-- Crossings of the middle annulus away from both source components. -/
def middleCost (C : Cut) (a x b y : V) : ℝ :=
  pairW G J J (pair a x) (pair b y) (neutralCount G (belt G r C.l C.M)
    (MeetsBoth (univ.filter fun z => r z = C.u) (univ.filter fun z => r z = C.v)) a x b y)

theorem pairEvent_middle (C : Cut) (a x b y : V) (hJ : ∀ e, 0 ≤ J e) :
    pairEvent G J a x b y (opposite (Clear G r C a b)) ≤
    middleCost G r J C a x b y := by
  refine pairW_mono _ _ _ _ _ hJ hJ (eventTest_bound _)
    (neutralCount_bound _ _ _ _ _ _ _) fun n m _ _ => ?_
  unfold eventTest opposite
  split
  · next h => exact not_clear_count G r C a x b y n m h
  · exact neutralCount_nonneg _ _ _ _ _ _ _ _ _

/-- Both types of false positives cost a uniform depleted-graph bound.
The two middle defects use the original pair, once per annulus. -/
theorem pairEvent_bad (hr : Height G r) (C D : Cut) (hg : 4*C.m ≤ C.l)
    (a x b y : V) (hJ : ∀ e, 0 ≤ J e)
    {δ ε : ℝ} (ha : ∀ K : Set V, offCost G (eraseSites G K J) r C a ≤ δ)
    (hb : ∀ K : Set V, offCost G (eraseSites G K J) r C b ≤ ε) :
    pairEvent G J a x b y (Bad G r C D a b) ≤
      correlation G J (pair a x) * correlation G J (pair b y) * (δ+ε) +
      detour G r J C D a x * correlation G J (pair b y) +
      correlation G J (pair a x) * detour G r J C D b y +
      middleCost G r J C a x b y + middleCost G r J D a x b y := by
  let P : Event E := fun n _ => Stray G r C a n
  let Q : Event E := fun _ m => Stray G r C b m
  let S : Event E := fun n _ => ¬ (Direct G r C a n ∧ Direct G r D a n)
  let T : Event E := fun _ m => ¬ (Direct G r C b m ∧ Direct G r D b m)
  let U := opposite (Clear G r C a b)
  let W := opposite (Clear G r D a b)
  have hP : pairEvent G J a x b y P ≤
      correlation G J (pair a x) * δ * correlation G J (pair b y) := by
    rw [pairEvent_first G J a x b y (Stray G r C a)]
    exact mul_le_mul_of_nonneg_right (stray_bound G J r hr C hg a x hJ ha)
      (correlation_nonneg G J _ hJ)
  have hQ : pairEvent G J a x b y Q ≤
      correlation G J (pair a x) * (correlation G J (pair b y) * ε) := by
    rw [pairEvent_second G J a x b y (Stray G r C b)]
    exact mul_le_mul_of_nonneg_left (stray_bound G J r hr C hg b y hJ hb)
      (correlation_nonneg G J _ hJ)
  have hS : pairEvent G J a x b y S = detour G r J C D a x * correlation G J (pair b y) :=
    pairEvent_first G J a x b y (fun n => ¬ (Direct G r C a n ∧ Direct G r D a n))
  have hT : pairEvent G J a x b y T = correlation G J (pair a x) * detour G r J C D b y :=
    pairEvent_second G J a x b y (fun m => ¬ (Direct G r C b m ∧ Direct G r D b m))
  let union := fun P Q : Event E => pairEvent_union G J a x b y hJ P Q
  have hW := (union U W).trans (add_le_add
    (pairEvent_middle G r J C a x b y hJ) (pairEvent_middle G r J D a x b y hJ))
  have ht := (union T _).trans (add_le_add hT.le hW)
  have hs := (union S _).trans (add_le_add hS.le ht)
  have hq := (union Q _).trans (add_le_add hQ hs)
  apply le_trans ((union P _).trans (add_le_add hP hq))
  exact le_of_eq (by ring)


end Events

section Tested

variable [Fintype E] [Fintype V] [LinearOrder V] [AddCommGroup Γ]
variable (J : E → ℝ) (ι : V ↪ Γ) (w : ℝ) (a b : V)

/-- Both actual terminal labels remain in the weighted sum. -/
def massAt (P : Event E) : ℝ :=
  ∑ x, ∑ y, w ^ 2 * pairEvent G J a x b y P

def signal (P : Event E) (f : Γ → ℝ) : ℝ :=
  ∑ x, ∑ y, w ^ 2 * pairEvent G J a x b y P * f (ι x - ι y)

theorem massAt_nonneg (hJ : ∀ e, 0 ≤ J e) (P : Event E) :
    0 ≤ massAt G J w a b P :=
  sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (sq_nonneg w) (pairEvent_nonneg G J a x b y hJ _)

theorem massAt_compl (P : Event E) :
    massAt G J w a b P + massAt G J w a b (opposite P) =
      total G J ι w a b (fun _ => 1) := by
  simp only [massAt,total,← sum_add_distrib,← mul_add,pairEvent_compl,mul_one]

theorem signal_compl (P : Event E) (f : Γ → ℝ) :
    signal G J ι w a b P f + signal G J ι w a b (opposite P) f =
    total G J ι w a b f := by
  simp only [signal,total,← sum_add_distrib,← add_mul,← mul_add,pairEvent_compl]

theorem signal_one (P : Event E) :
    signal G J ι w a b P (fun _ => 1) = massAt G J w a b P := by
  simp only [signal,massAt,mul_one]

theorem signal_apart (f : Γ → ℝ) :
    signal G J ι w a b (FarApart G a b) f = apart G J ι w a b f := rfl

/-- Test centred without dividing by the finite total mass. -/
def centred (f : Γ → ℝ) (v : Γ) : ℝ :=
  total G J ι w a b (fun _ => 1) * f v - total G J ι w a b f

def cov (P : Event E) (f : Γ → ℝ) : ℝ :=
  signal G J ι w a b P (centred G J ι w a b f)

theorem centred_bound (hJ : ∀ e, 0 ≤ J e) (f : Γ → ℝ) (hf : ∀ v, |f v| ≤ 1) (v : Γ) :
    |centred G J ι w a b f v| ≤ 2 * total G J ι w a b (fun _ => 1) := by
  have h := total_bound G J ι w a b hJ f hf
  have hm := (abs_nonneg _).trans h
  unfold centred
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg hm,two_mul]
  exact add_le_add (mul_le_of_le_one_right hm (hf _)) h

theorem cov_eq (P : Event E) (f : Γ → ℝ) :
    cov G J ι w a b P f =
      total G J ι w a b (fun _ => 1) * signal G J ι w a b P f -
        massAt G J w a b P * total G J ι w a b f := by
  unfold cov signal centred massAt
  simp only [mul_sum,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring

theorem cov_apart (f : Γ → ℝ) :
    cov G J ι w a b (FarApart G a b) f =
      total G J ι w a b (fun _ => 1) * apart G J ι w a b f -
        apart G J ι w a b (fun _ => 1) * total G J ι w a b f := by
  rw [cov_eq,← signal_one G J ι,signal_apart,signal_apart]

theorem cov_opposite (P : Event E) (f : Γ → ℝ) :
    cov G J ι w a b (opposite P) f = - cov G J ι w a b P f := by
  rw [cov_eq,cov_eq,← massAt_compl G J ι w a b P,← signal_compl G J ι w a b P f]
  ring

theorem signal_balance (hJ : ∀ e, 0 ≤ J e) (A B C D L : Event E)
    (h : ∀ n m, |eventTest A n m - eventTest B n m + eventTest C n m| ≤
        eventTest D n m + eventTest L n m)
    (f : Γ → ℝ) {M : ℝ} (hf : ∀ v, |f v| ≤ M) :
    |signal G J ι w a b A f - signal G J ι w a b B f + signal G J ι w a b C f| ≤
      M * (massAt G J w a b D + massAt G J w a b L) := by
  simp only [signal,massAt,← sum_add_distrib,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [← sub_mul,← add_mul,← mul_sub,← mul_add,← mul_add,
    abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm M]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (pairEvent_balance G J a x b y hJ A B C D L h) (sq_nonneg w))
    (hf _) (abs_nonneg _)
    (mul_nonneg (sq_nonneg _) (add_nonneg (pairEvent_nonneg G J a x b y hJ _)
      (pairEvent_nonneg G J a x b y hJ _)))


/-- All three mixing errors remain explicit. The second term inside
the parentheses is the product of the intermediate and late masses. -/
def cutError (C D : Cut) (L : Event E) (p : ℝ) (f : Γ → ℝ) : ℝ :=
  let loss := avoid L (Local G r C.R a b)
  let later := Exterior G r D
  let product := massAt G J w a b loss * massAt G J w a b later
  2 * total G J ι w a b (fun _ => 1) *
    (massAt G J w a b (Bad G r C D a b) +
      (product + |massAt G J w a b (both loss later) - product|)) +
    |cov G J ι w a b (avoid L (Exterior G r C)) f -
      p * cov G J ι w a b (opposite (Exterior G r C)) f| +
    |cov G J ι w a b (avoid loss (Capped G r C D.R)) f|

/-- Finite current version of eq:covtrans with an arbitrary predicted
early mass p. Use the actual early mass for adjacent roots, and p=1
when the early event is certain. No division by the total mass occurs. -/
theorem cut_covariance (hr : Height G r) (C D : Cut) (hCD : C.l ≤ D.m)
    (ha : r a ≤ C.m) (hb : r b ≤ C.m) (hJ : ∀ e, 0 ≤ J e)
    (L : Event E) (hl : ∀ n m, Local G r C.R a b n m → L n m)
    (p : ℝ) (f : Γ → ℝ) (hf : ∀ v, |f v| ≤ 1) :
    |cov G J ι w a b (FarApart G a b) f +
      p * cov G J ι w a b (Exterior G r C) f| ≤
    cutError G r J ι w a b C D L p f := by
  let loss := avoid L (Local G r C.R a b)
  let O := Exterior G r C
  let U := Capped G r C D.R
  let V := Exterior G r D
  let A := FarApart G a b
  let M := total G J ι w a b (fun _ => 1)
  let prod := massAt G J w a b loss * massAt G J w a b V
  have hc : |cov G J ι w a b A f - cov G J ι w a b (avoid L O) f +
      cov G J ι w a b (avoid loss U) f| ≤
      2 * M * (massAt G J w a b (Bad G r C D a b) + massAt G J w a b (both loss V)) :=
    signal_balance G J ι w a b hJ _ _ _ _ _
      (indicator_balance G r hr C D hCD a b ha hb L hl)
      _ (centred_bound G J ι w a b hJ f hf)
  have hm : 0 ≤ M := (abs_nonneg _).trans (total_bound G J ι w a b hJ f hf)
  have hq : massAt G J w a b (both loss V) ≤ prod +
      |massAt G J w a b (both loss V) - prod| := by
    linarith only [le_abs_self (massAt G J w a b (both loss V) - prod)]
  let X := cov G J ι w a b A f
  let Y := cov G J ι w a b (avoid L O) f
  let Z := cov G J ι w a b (avoid loss U) f
  let W := cov G J ι w a b (opposite O) f
  have heq : X + p * cov G J ι w a b O f = (X - Y + Z) + (Y - p * W) - Z := by
    unfold W
    rw [cov_opposite]
    ring
  apply le_trans (le_of_eq (congrArg abs heq))
  apply (abs_sub _ _).trans
  refine add_le_add ?_ le_rfl
  apply (abs_add_le _ _).trans
  refine add_le_add ?_ le_rfl
  exact hc.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hq)
    (mul_nonneg (by norm_num) hm))


/-- Sufficient quantitative inputs at one cut. Only the intermediate
mass and the second exterior probability require first-order bounds.
The other errors must be small on the unnormalised scale p ε². -/
theorem cutError_bound (C D : Cut) (L : Event E) {p ε : ℝ} (f : Γ → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hp : 0 ≤ p) (hε : 0 ≤ ε)
    (hm : total G J ι w a b (fun _ => 1) ≤ 1)
    (hbad : massAt G J w a b (Bad G r C D a b) ≤ p * ε ^ 2)
    (hloss : massAt G J w a b (avoid L (Local G r C.R a b)) ≤ p * ε)
    (hlater : massAt G J w a b (Exterior G r D) ≤ ε)
    (hjoint : let loss := avoid L (Local G r C.R a b)
              let later := Exterior G r D
              |massAt G J w a b (both loss later) -
                massAt G J w a b loss * massAt G J w a b later| ≤ p * ε ^ 2)
    (hearly : |cov G J ι w a b (avoid L (Exterior G r C)) f -
        p * cov G J ι w a b (opposite (Exterior G r C)) f| ≤ p * ε ^ 2)
    (hlocal : |cov G J ι w a b
        (avoid (avoid L (Local G r C.R a b)) (Capped G r C D.R)) f| ≤ p * ε ^ 2) :
    cutError G r J ι w a b C D L p f ≤ 8 * p * ε ^ 2 := by
  have hprod := mul_le_mul hloss hlater (massAt_nonneg G J w a b hJ _)
    (mul_nonneg hp hε)
  have hsum := add_le_add hbad (add_le_add hprod hjoint)
  have hmain := mul_le_mul (mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ 2 by norm_num)) hsum
    (add_nonneg (massAt_nonneg _ _ _ _ _ hJ _) (add_nonneg
      (mul_nonneg (massAt_nonneg _ _ _ _ _ hJ _) (massAt_nonneg _ _ _ _ _ hJ _))
      (abs_nonneg _))) (by norm_num)
  exact (add_le_add (add_le_add hmain hearly) hlocal).trans_eq (by ring)

omit [Fintype E] [Fintype V] [LinearOrder V] [AddCommGroup Γ] in
private theorem transfer {X Y U V p α β δ : ℝ} (hp : 0 ≤ p)
    (hx : |X + p*U| ≤ α) (hy : |Y + V| ≤ β) (h : |Y| ≤ δ) :
    |X| ≤ α + p * (|U-V| + β + δ) := by
  calc
    _ = |(X+p*U) - p*((U-V) + (Y+V) - Y)| := by congr 1; ring
    _ ≤ |X+p*U| + |p*((U-V) + (Y+V) - Y)| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul,abs_of_nonneg hp]
      refine add_le_add hx (mul_le_mul_of_nonneg_left ?_ hp)
      exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl hy)) h)

def sure : Event E := fun _ _ => True

/-- Transfer from c,d to a,b for one specified test. The earlier
disconnection factor multiplies all errors from c,d. -/
theorem two_cut (hr : Height G r) (C D : Cut) (hCD : C.l ≤ D.m)
    (s : ℕ) (hs : s ≤ C.R) (c d : V)
    (ha : r a ≤ C.m) (hb : r b ≤ C.m) (hc : r c ≤ C.m) (hd : r d ≤ C.m)
    (hJ : ∀ e, 0 ≤ J e) (f : Γ → ℝ) (hf : ∀ v, |f v| ≤ 1)
    {δ : ℝ} (hfar : |cov G J ι w c d (FarApart G c d) f| ≤ δ) :
    let p := massAt G J w a b (Local G r s a b)
    let O := Exterior G r C
    |cov G J ι w a b (FarApart G a b) f| ≤
    cutError G r J ι w a b C D (Local G r s a b) p f +
      p * (|cov G J ι w a b O f - cov G J ι w c d O f| +
        cutError G r J ι w c d C D sure 1 f + δ) := by
  have h₁ := cut_covariance G r J ι w a b hr C D hCD ha hb hJ
    (Local G r s a b) (local_early G r s C.R a b hs)
    (massAt G J w a b (Local G r s a b)) f hf
  have h₂ := cut_covariance G r J ι w c d hr C D hCD hc hd hJ sure
    (fun _ _ _ => trivial) 1 f hf
  rw [one_mul] at h₂
  exact transfer (massAt_nonneg G J w a b hJ _) h₁ h₂ hfar

/-- Entire finite comparison with the separated-root input evaluated
by the exact charge decomposition of Endpoint. Upper comparisons are
made before summing the endpoints. The lower bound is only on siteMass
after integrating both terminal labels. -/
theorem two_cut_defect (hr : Height G r) (C D : Cut) (hCD : C.l ≤ D.m)
    (s : ℕ) (hs : s ≤ C.R) (c d : V)
    (ha : r a ≤ C.m) (hb : r b ≤ C.m) (hc : r c ≤ C.m) (hd : r d ≤ C.m)
    (hJ : ∀ e, 0 ≤ J e) {price τ : ℝ} (hw : 0 ≤ w) (hprice : 0 ≤ price) (hτ : 0 ≤ τ)
    {π : Γ → ℝ} (hπ : HasSum π 1) (hp : ∀ v, 0 ≤ π v)
    (hleg : ∀ u v, w * correlation G J (pair u v) ≤ π (ι v - ι u))
    (Good : V → V → V → Prop)
    (hg : ∀ z x y, Good z x y →
      contact G J w c d z x y ≤ (price + τ) * fourLegs G J w c d z x y)
    (keep : V → Prop) (cost : V → ℝ)
    (hl : ∀ z, keep z → pole G J price c d z - siteMass G J w c d z ≤ cost z)
    (f : Γ → ℝ) (hf : ∀ v, |f v| ≤ 1) :
    let p := massAt G J w a b (Local G r s a b)
    let O := Exterior G r C
    let M := total G J ι w c d (fun _ => 1)
    let δ := ∑ z, if keep z then cost z else pole G J price c d z
    |total G J ι w a b (fun _ => 1) * apart G J ι w a b f -
      apart G J ι w a b (fun _ => 1) * total G J ι w a b f| ≤
    cutError G r J ι w a b C D (Local G r s a b) p f +
      p * (|cov G J ι w a b O f - cov G J ι w c d O f| +
        cutError G r J ι w c d C D sure 1 f +
        (2 * M * (2 * discarded G J w c d Good τ + δ) +
          (∑ z, pole G J price c d z) * (2 * (shiftCost π (ι d - ι c) + (1 - M))))) := by
  have hfar := current_defect G J ι c d hJ hw hprice hτ hπ hp hleg Good hg keep cost hl f hf
  dsimp only at hfar ⊢
  rw [← cov_apart] at hfar
  rw [← cov_apart]
  exact two_cut G r J ι w a b hr C D hCD s hs c d ha hb hc hd hJ f hf hfar


/-- Consequence at the two indicated scales. The factor p is only
compared with the true survival mass in the last inequality. -/
theorem wave_bound (hr : Height G r) (C D : Cut) (hCD : C.l ≤ D.m)
    (s : ℕ) (hs : s ≤ C.R) (c d : V)
    (ha : r a ≤ C.m) (hb : r b ≤ C.m) (hc : r c ≤ C.m) (hd : r d ≤ C.m)
    (hJ : ∀ e, 0 ≤ J e) (f : Γ → ℝ) (hf : ∀ v, |f v| ≤ 1)
    {ε K : ℝ}
    (hp : massAt G J w a b (Local G r s a b) ≤ K * apart G J ι w a b (fun _ => 1))
    (h₁ : let L := Local G r s a b
          let p := massAt G J w a b L
          cutError G r J ι w a b C D L p f ≤ 8 * p * ε ^ 2)
    (h₂ : cutError G r J ι w c d C D sure 1 f ≤ 8 * 1 * ε ^ 2)
    (ho : |cov G J ι w a b (Exterior G r C) f - cov G J ι w c d (Exterior G r C) f| ≤ ε ^ 2)
    (hfar : |cov G J ι w c d (FarApart G c d) f| ≤ ε ^ 2) :
    |total G J ι w a b (fun _ => 1) * apart G J ι w a b f -
      apart G J ι w a b (fun _ => 1) * total G J ι w a b f| ≤
    18 * K * apart G J ι w a b (fun _ => 1) * ε ^ 2 := by
  rw [← cov_apart]
  have h := two_cut G r J ι w a b hr C D hCD s hs c d ha hb hc hd hJ f hf hfar
  apply (h.trans (add_le_add h₁
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ho h₂) le_rfl)
      (massAt_nonneg G J w a b hJ _)))).trans
  have hp' := mul_le_mul_of_nonneg_right hp (sq_nonneg ε)
  linarith only [hp']

end Tested

end
end IsingCurrent.Detector
