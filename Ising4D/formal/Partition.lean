import Ising4D.formal.Insertion

/-!
# Partition function defect across two bond sets

In the sourceless pair on the full and doubly deleted graphs, the
probability of admitting a tested zero-boundary toggle is exactly the
ratio of the singly deleted partition functions to the two original
normalisers. A failure requires a component meeting both regions.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset

variable {E V : Type*} [Fintype E] [DecidableEq V]

/-- Existence of a labelled toggle can equivalently be checked on counts. -/
theorem movable_iff_counts (G : Bonds E V) (I O : E → Prop) (D : Bits V) (N : Counts E) :
    Movable G I O D N ↔ ∃ t : Counts E,
      t ≤ N ∧ G.boundary t = D ∧ (∀ e, I e → t e = 0) ∧ (∀ e, O e → t e = N e) := by
  classical
  constructor
  · rintro ⟨c, hb, hi, ho⟩
    rw [Bonds.unroll_boundary] at hb
    refine ⟨tally c, tally_le _, hb, ?_, ?_⟩
    · intro e he
      have h (i : Fin (N e)) : c ⟨e,i⟩ = 0 := hi _ he
      simp [tally, h]
    · intro e he
      have h (i : Fin (N e)) : c ⟨e,i⟩ = 1 := ho _ he
      simp [tally, h]
  · rintro ⟨t, ht, hb, hi, ho⟩
    obtain ⟨c, hc⟩ := exists_tally ht
    refine ⟨c, by rw [Bonds.unroll_boundary, hc, hb], ?_, ?_⟩
    · intro u hu
      exact Classical.byContradiction fun h =>
        (tally_pos c u h).ne' (by rw [hc, hi _ hu])
    · intro u hu
      have he : second c u = 0 := Classical.byContradiction fun h =>
        (tally_pos (second c) u h).ne' (by
          rw [tally_second, hc, Pi.sub_apply, ho _ hu, tsub_self])
      exact (sub_eq_zero.mp he).symm

/-- Griffiths' product comparison before discarding the toggle event. -/
theorem griffiths_exact (G : Bonds E V) (J : E → ℝ) (A B : Bits V) :
    correlation G J A * correlation G J B =
      pairW G J J (A+B) 0 (onTotal
        (Movable G (fun _ => False) (fun _ => False) B) (fun _ _ => 1)) := by
  let P := Movable G (fun _ => False) (fun _ => False) B
  have h := fixed_edge_switch G J J (fun _ => False) A B B P (fun _ _ => 1)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => le_of_eq abs_one) (fun _ h => h)
  have hz : B + B = 0 := by simpa using CurrentSwitch.add_cancel 0 B
  rw [hz] at h
  rw [← pairW_one]
  apply Eq.trans _ h
  refine pairW_congr_sources _ _ _ _ _ fun n m _ hm => ?_
  have hp : P (n+m) := (movable_iff_counts _ _ _ _ _).mpr
    ⟨m, le_add_self, hm, fun _ h => h.elim, fun _ h => h.elim⟩
  exact (if_pos hp).symm

theorem griffiths (G : Bonds E V) (J : E → ℝ) (A B : Bits V)
    (hJ : ∀ e, 0 ≤ J e) :
    correlation G J A * correlation G J B ≤ correlation G J (A+B) := by
  rw [griffiths_exact]
  calc
    _ ≤ pairW G J J (A+B) 0 (fun _ _ => 1) := by
      apply pairW_mono G J J _ _ hJ hJ (onTotal_one_bound _) (fun _ _ => le_of_eq abs_one)
      intro n m _ _
      exact (le_abs_self _).trans (onTotal_one_bound _ n m)
    _ = _ := by
      have hz : correlation G J 0 = 1 := div_self (Z_pos G J hJ).ne'
      rw [pairW_one, hz, mul_one]

def eraseBonds (I : E → Prop) (J : E → ℝ) : E → ℝ := replaceOn I J 0

omit [Fintype E] in
theorem eraseBonds_nonneg (I : E → Prop) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (e : E) :
    0 ≤ eraseBonds I J e := by
  unfold eraseBonds replaceOn
  split
  · exact le_rfl
  · exact hJ _

theorem mass_supported (G : Bonds E V) (J : E → ℝ) (A : Bits V) (n : Counts E)
    (h : mass G J A n ≠ 0) :
    G.boundary n = A ∧ ∀ e, J e = 0 → n e = 0 := by
  unfold mass at h
  split at h
  next ha =>
    refine ⟨ha, ?_⟩
    intro e he
    by_contra hn
    apply h
    exact prod_eq_zero (mem_univ e) (by simp [he, hn])
  next => exact (h rfl).elim

/-- On the singly deleted graphs every pair of positive mass has a witness,
namely the second current. -/
theorem deletion_movable (G : Bonds E V) (J : E → ℝ) (I O : E → Prop)
    (A : Bits V) (n m : Counts E)
    (hn : mass G (eraseBonds O J) A n ≠ 0) (hm : mass G (eraseBonds I J) 0 m ≠ 0) :
    Movable G I O 0 (n+m) := by
  obtain ⟨_,hO⟩ := mass_supported _ _ _ _ hn
  obtain ⟨hb,hI⟩ := mass_supported _ _ _ _ hm
  apply (movable_iff_counts _ _ _ _ _).mpr
  refine ⟨m, le_add_self, hb, ?_, ?_⟩
  · exact fun e he => hI e (by simp [eraseBonds, replaceOn, he])
  · intro e he
    rw [Pi.add_apply, hO e (by simp [eraseBonds, replaceOn, he]), zero_add]

/-- Exact identity of cor:partitiondefect. -/
theorem partition_defect (G : Bonds E V) (J : E → ℝ) (I O : E → Prop)
    (hIO : ∀ e, I e → ¬ O e) :
    Z G (eraseBonds O J) 0 * Z G (eraseBonds I J) 0 /
      (Z G J 0 * Z G (eraseBonds (fun e => I e ∨ O e) J) 0) =
    pairW G J (eraseBonds (fun e => I e ∨ O e) J) 0 0
      (onTotal (Movable G I O 0) (fun _ _ => 1)) := by
  let K := eraseBonds (fun e => I e ∨ O e) J
  have hK (e : E) (hi : ¬I e) (ho : ¬O e) : J e = K e := by
    simp [K, eraseBonds, replaceOn, hi, ho]
  have h := weighted_switch G J K I O 0 0 0 (Movable G I O 0)
    (fun _ _ _ => 1) hK (fun _ _ _ _ _ _ _ => rfl)
    (fun _ _ _ => le_of_eq abs_one) (fun _ hp => hp)
  have h1 : replaceOn O J K = eraseBonds O J := by
    funext e
    by_cases he : O e <;> simp [K, eraseBonds, replaceOn, he]
  have h2 : replaceOn O K J = eraseBonds I J := by
    funext e
    by_cases he : O e
    · have hi : ¬I e := fun hi => hIO e hi he
      simp [K, eraseBonds, replaceOn, he, hi]
    · by_cases hi : I e <;> simp [K, eraseBonds, replaceOn, he, hi]
  rw [h1, h2, zero_add] at h
  rw [pairW, h, ← pairRaw_one]
  congr 1
  unfold pairRaw
  refine tsum_congr fun ⟨n,m⟩ => ?_
  by_cases hn : mass G (eraseBonds O J) 0 n = 0
  · simp [pairTerm, hn]
  by_cases hm : mass G (eraseBonds I J) 0 m = 0
  · simp [pairTerm, hm]
  simp only [pairTerm, onTotal, if_pos (deletion_movable _ _ _ _ 0 _ _ hn hm)]

theorem movable_of_separated (G : Bonds E V) (I O : E → Prop) (L R : V → Prop)
    (hi : ∀ e, I e → L (G.left e)) (ho : ∀ e, O e → R (G.left e)) (n m : Counts E)
    (hn : G.boundary n = 0) (hm : G.boundary m = 0)
    (hsep : Separated G (n+m) L R) : Movable G I O 0 (n+m) := by
  let S := Touch G (n+m) R
  have hS := touch_closed G (n+m) R
  refine movable_from_components G I O _ n m S S
    (hS.mono le_self_add) (hS.mono le_add_self)
    (fun e he => ⟨hsep _ (hi e he), hsep _ (hi e he)⟩)
    (fun e he => ⟨touch_of_mem _ _ (ho e he), touch_of_mem _ _ (ho e he)⟩) ?_
  have hz : cut S (0 : Bits V) = 0 := by funext v; simp [cut]
  rw [hn, hm, hz, zero_add]

theorem pairW_empty (G : Bonds E V) (J K : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (hK : ∀ e, 0 ≤ K e) : pairW G J K 0 0 (fun _ _ => 1) = 1 := by
  rw [pairW_one, correlation, correlation, div_self (Z_pos G J hJ).ne',
    div_self (Z_pos G K hK).ne', mul_one]

theorem pairW_complement (G : Bonds E V) (J K : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (hK : ∀ e, 0 ≤ K e) (P : Counts E → Prop) :
    1 - pairW G J K 0 0 (onTotal (fun N => ¬ P N) (fun _ _ => 1)) =
      pairW G J K 0 0 (onTotal P (fun _ _ => 1)) := by
  have h := pairW_split G J K 0 0 (fun _ => True) P
    (fun _ _ => 1) (fun _ _ => le_of_eq abs_one)
  simp only [true_and] at h
  have he : onTotal (fun _ : Counts E => True) (fun _ _ => 1) = fun _ _ => 1 := by
    funext n m
    simp [onTotal]
  rw [he, pairW_empty G J K hJ hK] at h
  exact sub_eq_iff_eq_add.mpr h

theorem partition_bounds (G : Bonds E V) (J : E → ℝ) (I O : E → Prop) (L R : V → Prop)
    (hJ : ∀ e, 0 ≤ J e) (hIO : ∀ e, I e → ¬ O e)
    (hi : ∀ e, I e → L (G.left e)) (ho : ∀ e, O e → R (G.left e)) :
    let K := eraseBonds (fun e => I e ∨ O e) J
    let r := Z G (eraseBonds O J) 0 * Z G (eraseBonds I J) 0 / (Z G J 0 * Z G K 0)
    1 - pairW G J K 0 0 (onTotal (fun N => ¬ Separated G N L R) (fun _ _ => 1)) ≤ r ∧
      r ≤ 1 := by
  dsimp only
  have hK := eraseBonds_nonneg (fun e => I e ∨ O e) J hJ
  rw [partition_defect G J I O hIO, pairW_complement G J _ hJ hK (fun N => Separated G N L R)]
  constructor
  · apply pairW_mono G J _ 0 0 hJ hK (onTotal_one_bound _) (onTotal_one_bound _)
    intro n m hn hm
    by_cases hs : Separated G (n+m) L R
    · simp [onTotal, hs, movable_of_separated G I O L R hi ho n m hn hm hs]
    · simp [onTotal, hs]
      split <;> simp
  · refine le_trans ?_ (pairW_empty G J _ hJ hK).le
    apply pairW_mono G J _ 0 0 hJ hK (onTotal_one_bound _) (fun _ _ => le_of_eq abs_one)
    intro n m _ _
    exact (le_abs_self _).trans (onTotal_one_bound _ n m)

/-- An arbitrary joint test of two restrictions under one sourceless law
versus its value under independent copies. -/
theorem sourceless_mixing (G : Bonds E V) (J : E → ℝ) (I O : E → Prop) (L R : V → Prop)
    (hJ : ∀ e, 0 ≤ J e) (hi : ∀ e, I e → L (G.left e)) (ho : ∀ e, O e → R (G.left e))
    (F : Counts E → Counts E → ℝ)
    (hF : ∀ x y x' y', (∀ e, I e → x e = x' e) → (∀ e, O e → y e = y' e) →
      F x y = F x' y') {M : ℝ} (hBound : ∀ x y, |F x y| ≤ M) :
    |pairW G J J 0 0 (fun n _ => F n n) - pairW G J J 0 0 F| ≤
      2 * M * pairW G J J 0 0 (onTotal (fun N => ¬Separated G N L R) (fun _ _ => 1)) := by
  have hm (N : Counts E) (_ : True) : Movable G (fun _ => False) (fun _ => False) 0 N := by
    refine ⟨0, ?_, fun _ _ => rfl, fun _ h => h.elim⟩
    funext v
    simp [Graph.boundary]
  have ht (H : Counts E → Counts E → ℝ) : onTotal (fun _ => True) H = H := by
    funext n m
    simp [onTotal]
  have h := weighted_switch_error G J I O 0 0 0 (fun _ => True) (fun _ => F)
    hJ (fun _ => hF) (fun _ => hBound) hm
  simp only [ht, zero_add, true_and] at h
  apply h.trans
  have hM : 0 ≤ M := (abs_nonneg _).trans (hBound 0 0)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg zero_le_two hM)
  apply pairW_mono G J J 0 0 hJ hJ (onTotal_one_bound _) (onTotal_one_bound _)
  intro n m hn hm'
  by_cases hs : Separated G (n+m) L R
  · simp [onTotal, hs, movable_of_separated G I O L R hi ho n m hn hm' hs]
  · simp [onTotal, hs]
    split <;> simp

end
end IsingCurrent
