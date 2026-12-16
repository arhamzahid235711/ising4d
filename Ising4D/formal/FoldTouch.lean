import Ising4D.formal.FoldSwitch

/-!
# The exact mass reaching a plane

Switch the marked source x to its mirror. Every switched source
configuration joins the two closed half-spaces and therefore hits
the plane. This recovers the reflected correlation without any
division by a source mass.
-/

namespace IsingCurrent.Folding

open CurrentSwitch Finset
open scoped Classical
noncomputable section

variable {E V : Type*} [Fintype E] [DecidableEq V] {G : Bonds E V} {R : Mirror V}
variable {J : E → ℝ} {A : Bits V}

theorem massOn_summable (hJ : ∀ e, 0 ≤ J e) (A : Bits V) (P : Counts E → Prop) :
    Summable (fun n => W G J A n * (if P n then 1 else 0)) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (summable_W G J A)
  · split <;> simp [W_nonneg G J A hJ n]
  · split <;> simp [W_nonneg G J A hJ n]

theorem massOn_nonneg (hJ : ∀ e, 0 ≤ J e) (P : Counts E → Prop) :
    0 ≤ massOn G J A P :=
  tsum_nonneg fun n => mul_nonneg (W_nonneg _ _ _ hJ n) (by split <;> simp)

theorem massOn_mono (hJ : ∀ e, 0 ≤ J e) {P Q : Counts E → Prop}
    (h : ∀ n, G.boundary n = A → P n → Q n) :
    massOn G J A P ≤ massOn G J A Q := by
  refine (massOn_summable hJ A P).tsum_le_tsum (fun n => ?_) (massOn_summable hJ A Q)
  by_cases hn : G.boundary n = A
  · refine mul_le_mul_of_nonneg_left ?_ (W_nonneg G J A hJ n)
    by_cases hp : P n
    · rw [if_pos hp,if_pos (h n hn hp)]
    · rw [if_neg hp]
      split <;> simp
  · simp [W,mass,hn]

theorem massOn_congr {P Q : Counts E → Prop}
    (h : ∀ n, G.boundary n = A → (P n ↔ Q n)) :
    massOn G J A P = massOn G J A Q := by
  refine tsum_congr fun n => ?_
  by_cases hn : G.boundary n = A
  · exact congrArg (W G J A n * ·) (if_congr (h _ hn) rfl rfl)
  · simp [W,mass,hn]

theorem massOn_full {P : Counts E → Prop} (h : ∀ n, G.boundary n = A → P n) :
    massOn G J A P = correlation G J A := by
  rw [massOn_congr (Q := fun _ => True) (fun n hn => iff_true_intro (h n hn))]
  simp [massOn,tsum_W]

theorem massOn_dry (hJ : ∀ e, 0 ≤ J e) (A : Bits V) (P : Counts E → Prop) :
    massOn G J A (fun n => ¬P n) = correlation G J A - massOn G J A P := by
  rw [eq_sub_iff_add_eq,massOn,massOn,← (massOn_summable hJ A (fun n => ¬P n)).tsum_add
    (massOn_summable hJ A P),← tsum_W]
  exact tsum_congr fun n => by by_cases h : P n <;> simp [h]

theorem massOn_by {T : Type*} [Fintype T] (hJ : ∀ e, 0 ≤ J e) (A : Bits V)
    (s : Counts E → T) (P : Counts E → Prop) :
    massOn G J A P = ∑ v, massOn G J A (fun n => s n = v ∧ P n) := by
  have hs (v : T) (_ : v ∈ univ) := massOn_summable (G := G) hJ A (fun n => s n = v ∧ P n)
  unfold massOn
  rw [← Summable.tsum_finsetSum hs]
  refine tsum_congr fun n => ?_
  rw [sum_eq_single_of_mem (s n) (mem_univ _) (fun v _ h => by simp [Ne.symm h])]
  simp

variable [Fintype V] (D : Folding G R)

/-- A test of the uncoloured doubled current can also be specified by
its behaviour on equal doubled configurations. -/
theorem same_switch (J : E → ℝ) (hb : D.balanced J) (A : Bits V) (Q : Counts E → Prop)
    (x : V) (hx : 0 ≤ R.height x) (hp : ∀ n, Q n → D.touch n x)
    (hq : ∀ n m, D.doubled n = D.doubled m → (Q n ↔ Q m)) :
    massOn G J A Q = massOn G J (A + pair x (R.reflect x)) Q := by
  let P := fun N => ∃ n, D.doubled n = N ∧ Q n
  have he (n) : P (D.doubled n) ↔ Q n := by
    constructor
    · rintro ⟨m,hm,h⟩
      exact (hq _ _ hm).mp h
    · exact fun h => ⟨n,rfl,h⟩
  have ht := D.tested_switch J hb A P x hx (fun n h => hp _ ((he n).mp h))
  simpa only [he] using ht

theorem touch_mass (J : E → ℝ) (a x : V) (hb : D.balanced J)
    (ha : 0 ≤ R.height a) (hx : 0 ≤ R.height x) :
    massOn G J (pair a x) (fun n => D.touch n x) = correlation G J (pair a (R.reflect x)) := by
  have hs := D.same_switch J hb (pair a x) (fun n => D.touch n x) x hx
    (fun _ h => h) (fun n m h => by simp only [touch,h])
  rw [pair_chain] at hs
  refine hs.trans (massOn_full fun n hn => ?_)
  have h := source_joined G n a (R.reflect x) hn
  have ht := D.crossing n _ _ ha (by rw [R.neg]; omega) h
  exact (D.touch_reflect n x).mp ((D.touch_iff n (h.mono (D.le_doubled n))).mp ht)

theorem folded_touch (J : E → ℝ) (a : V) (_hJ : ∀ e, 0 ≤ J e)
    (hb : D.balanced J) (ha : 0 ≤ R.height a) :
    (∑' n, W G J 0 n * (if D.touch n a then (1:ℝ) else 0)) =
      correlation G J (pair a (R.reflect a)) := by
  have h := D.touch_mass J a a hb ha ha
  rw [pair_self] at h
  exact h

theorem dry_mass (J : E → ℝ) (a x : V) (hJ : ∀ e, 0 ≤ J e) (hb : D.balanced J)
    (ha : 0 ≤ R.height a) (hx : 0 ≤ R.height x) :
    massOn G J (pair a x) (fun n => ¬D.touch n x) =
      correlation G J (pair a x) - correlation G J (pair a (R.reflect x)) := by
  rw [massOn_dry hJ,D.touch_mass J a x hb ha hx]

end
end IsingCurrent.Folding
