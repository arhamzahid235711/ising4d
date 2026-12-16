import Ising4D.formal.FoldExposure

/-!
# The finite reflected exit inequality

First expose the wet set, inserting a,x on its complement. Then
fix the reflected closure K of the x-component and switch y with
its mirror. Only after the switch drop the hit condition on y.
The exterior pair is charged to the ordinary correlation while
retaining the full dry mass of the first pair.
-/

namespace IsingCurrent.Folding

open CurrentSwitch Finset
open scoped Classical
noncomputable section

variable {E V : Type*} [Fintype E] [DecidableEq V] {G : Bonds E V} {R : Mirror V}
variable {J : E → ℝ} {A : Bits V}

theorem by_shape {T : Type*} [Fintype T] (hJ : ∀ e, 0 ≤ J e) (A : Bits V)
    (S : Counts E → T) (f : T → ℝ) :
    (∑' n, W G J A n * f (S n)) = ∑ K, massOn G J A (fun n => S n = K) * f K := by
  have hs (K : T) (_ : K ∈ univ) :=
    (massOn_summable (G := G) hJ A (fun n => S n = K)).mul_right (f K)
  simp only [massOn,← tsum_mul_right]
  rw [← Summable.tsum_finsetSum hs]
  refine tsum_congr fun n => ?_
  rw [sum_eq_single_of_mem (S n) (mem_univ _) (fun K _ h => by simp [Ne.symm h])]
  simp

theorem massOn_impossible {P : Counts E → Prop} (h : ∀ n, G.boundary n = A → ¬P n) :
    massOn G J A P = 0 := by
  rw [massOn_congr (Q := fun _ => False) (fun n hn => iff_false_intro (h n hn))]
  simp [massOn]

variable [Fintype V] (D : Folding G R)

def exitEvent (a x y : V) (n : Counts E) : Prop :=
  a ∉ D.wet n ∧ x ∉ D.wet n ∧ y ∈ D.wet n

omit [Fintype V] in
theorem fixed_wet (J : E → ℝ) (a x y : V) (hJ : ∀ e, 0 ≤ J e) (K : Set V) :
    massOn G J (pair a x) (fun n => D.wet n = K ∧ D.exitEvent a x y n) =
      massOn G J 0 (fun n => D.wet n = K) * if y ∈ K then remaining G J K a x else 0 := by
  by_cases hs : a ∉ K ∧ x ∉ K ∧ y ∈ K
  · have hc : cut (· ∈ K) (0 : Bits V) = 0 := by ext v; simp [cut]
    have he := external_pair G J 0 a x K D.wet D.wet_exposed D.wet_closed hc hs.1 hs.2.1 hJ
    rw [zero_add] at he
    rw [if_pos hs.2.2,← he]
    refine massOn_congr fun n _ => ⟨And.left,fun hk => ⟨hk,?_⟩⟩
    rw [exitEvent,hk]
    exact hs
  · have hz : (if y ∈ K then remaining G J K a x else 0) = 0 := by
      split
      · rename_i hy
        exact remaining_of_deleted G J K a x (Classical.byContradiction fun hn =>
          hs ⟨(not_or.mp hn).1,(not_or.mp hn).2,hy⟩)
      · rfl
    rw [hz,mul_zero]
    refine massOn_impossible fun n _ h => hs ?_
    simpa only [exitEvent,h.1] using h.2

theorem wet_exit (J : E → ℝ) (a x y : V) (hJ : ∀ e, 0 ≤ J e) :
    (∑' n, W G J 0 n * (if D.touch n y then remaining G J (D.wet n) a x else 0)) =
      massOn G J (pair a x) (D.exitEvent a x y) := by
  have ht := by_shape (G := G) hJ 0 D.wet
    (fun K => if y ∈ K then remaining G J K a x else 0)
  rw [massOn_by hJ (pair a x) D.wet]
  simp_rw [D.fixed_wet J a x y hJ]
  exact ht

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem closure_dry (n m : Counts E) (x : V) (h : D.closure m x = D.closure n x)
    (hd : ¬D.touch n x) : ¬D.touch m x := by
  rintro ⟨z,hz,he⟩
  have hm : z ∈ D.closure m x := Or.inl he
  rw [h] at hm
  exact hd ((D.closure_wet n x z hm).mp (D.touch_plane n hz))

theorem fixed_exit (J : E → ℝ) (a x y : V) (K : Set V) (hJ : ∀ e, 0 ≤ J e)
    (hb : D.balanced J) (hy : 0 ≤ R.height y) :
    massOn G J (pair a x) (fun n => D.closure n x = K ∧ D.exitEvent a x y n) ≤
      massOn G J (pair a x) (fun n => D.closure n x = K ∧ ¬D.touch n x) *
        correlation G J (pair y (R.reflect y)) := by
  by_cases h : ∃ n, G.boundary n = pair a x ∧ D.closure n x = K ∧ D.exitEvent a x y n
  · obtain ⟨n,hn,rfl,h₀,hx,ht⟩ := h
    have ha : a ∈ D.closure n x :=
      Or.inl ((source_joined G n a x hn).mono (D.le_doubled n)).symm
    have h₁ : y ∉ D.closure n x := fun h =>
      hx ((D.closure_wet n x y h).mp ht)
    have h₂ : R.reflect y ∉ D.closure n x := mt (D.closure_mirror n x y).mp h₁
    have hA : cut (· ∈ D.closure n x) (pair a x) = pair a x :=
      cut_covers_pair _ ha (D.closure_self n x)
    have hs := D.same_switch J hb (pair a x)
      (fun m => D.closure m x = D.closure n x ∧ D.exitEvent a x y m) y hy
      (fun _ h => h.2.2.2) (fun _ _ he => by simp only [exitEvent,wet,touch,closure,he])
    have hd : massOn G J (pair a x) (fun m => D.closure m x = D.closure n x ∧ ¬D.touch m x) =
        massOn G J (pair a x) (fun m => D.closure m x = D.closure n x) :=
      massOn_congr fun m _ => ⟨And.left,fun he => ⟨he,D.closure_dry n m x he hx⟩⟩
    rw [hs,hd]
    refine (massOn_mono hJ (Q := fun m => D.closure m x = D.closure n x)
      (fun _ _ h => h.1)).trans ?_
    rw [external_pair G J (pair a x) y _ _ (fun m => D.closure m x)
      (D.closure_exposed x) (fun m => D.closure_closed m x) hA h₁ h₂ hJ]
    exact mul_le_mul_of_nonneg_left ((remaining_antitone G J y (R.reflect y) hJ
      (Set.empty_subset _)).trans_eq (remaining_empty _ _ _ _)) (massOn_nonneg hJ _)
  · have hz : massOn G J (pair a x) (fun n => D.closure n x = K ∧ D.exitEvent a x y n) = 0 :=
      massOn_impossible fun n hn hk => h ⟨n,hn,hk⟩
    rw [hz]
    exact mul_nonneg (massOn_nonneg hJ _) (correlation_nonneg _ _ _ hJ)

/-- Single-bond comparison behind the reflected current inequality.
No division by a small source mass is used. -/
theorem folded_exit (J : E → ℝ) (a x y : V) (hJ : ∀ e, 0 ≤ J e) (hb : D.balanced J)
    (ha : 0 ≤ R.height a) (hx : 0 ≤ R.height x) (hy : 0 ≤ R.height y) :
    (∑' n, W G J 0 n * (if D.touch n y then remaining G J (D.wet n) a x else 0)) ≤
      (correlation G J (pair a x) - correlation G J (pair a (R.reflect x))) *
        correlation G J (pair y (R.reflect y)) := by
  rw [D.wet_exit J a x y hJ,← D.dry_mass J a x hJ hb ha hx,
    massOn_by hJ (pair a x) (fun n => D.closure n x) (D.exitEvent a x y),
    massOn_by hJ (pair a x) (fun n => D.closure n x) (fun n => ¬D.touch n x),sum_mul]
  exact sum_le_sum fun K _ => D.fixed_exit J a x y K hJ hb hy

end
end IsingCurrent.Folding
