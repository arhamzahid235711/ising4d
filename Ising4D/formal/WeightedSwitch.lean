import Ising4D.formal.Coloring

/-!
# Weighted switching for two finite Ising currents

A single joint test can read the total everywhere, the first current on I
and the first current on O. Switching transfers its O input to the second
current. Couplings need agree only away from I and O. On O the two
couplings are exchanged along with the counts. On I they are held fixed.
This includes zero bonds. The exact exchange is for raw source masses,
since exchanging couplings need not preserve sourceless normalisers.

For equal couplings we also bound the error of the tested switch by twice
the test bound times the switched mass of exceptional totals. No source
correlation occurs in the denominator.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset

variable {E V : Type*}

/-- Exchange two functions on a set of bonds. -/
def replaceOn {α : Type*} (O : E → Prop) (x y : E → α) : E → α := by
  classical
  exact fun e => if O e then y e else x e

@[simp] theorem replace_same {α : Type*} (O : E → Prop) (x : E → α) :
    replaceOn O x x = x := by
  funext e
  simp [replaceOn]

@[simp] theorem replace_none {α : Type*} (x y : E → α) :
    replaceOn (fun _ => False) x y = x := by
  funext e
  simp [replaceOn]

/-- Restrict a test by a condition on the total alone. -/
def onTotal (P : Counts E → Prop) (F : Counts E → Counts E → ℝ)
    (n m : Counts E) : ℝ := by
  classical
  exact if P (n + m) then F n m else 0

theorem onTotal_bound (P : Counts E → Prop) {F : Counts E → Counts E → ℝ}
    {M : ℝ} (hF : ∀ n m, |F n m| ≤ M) (n m : Counts E) : |onTotal P F n m| ≤ M := by
  unfold onTotal
  split
  · exact hF _ _
  · rw [abs_zero]
    exact (abs_nonneg _).trans (hF n m)

theorem onTotal_one_bound (P : Counts E → Prop) (n m : Counts E) :
    |onTotal P (fun _ _ => 1) n m| ≤ 1 :=
  onTotal_bound P (fun _ _ => le_of_eq abs_one) n m

/-- No product condition is imposed on F. -/
def Joint (I O : E → Prop) (F : Counts E → Counts E → Counts E → ℝ) : Prop :=
  ∀ N x y x' y', (∀ e, I e → x e = x' e) → (∀ e, O e → y e = y' e) →
    F N x y = F N x' y'

theorem tally_agree {N : Counts E} (x y : Bits (Copies N)) (I : E → Prop)
    (h : ∀ u : Copies N, I u.1 → x u = y u) (e : E) (he : I e) :
    tally x e = tally y e := by
  have h' (i : Fin (N e)) : x ⟨e,i⟩ = y ⟨e,i⟩ := h _ he
  simp [tally, h']

variable [Fintype E] [DecidableEq V]

/-- A property of the uncoloured total. A witness is used for all colourings. -/
def Movable (G : Bonds E V) (I O : E → Prop) (D : Bits V) (N : Counts E) : Prop :=
  ∃ t, GoodToggle (G.unroll N) (fun u => I u.1) (fun u => O u.1) D t

theorem labelWeight_exchange (J K : E → ℝ) (O : E → Prop) {N : Counts E}
    (c : Bits (Copies N)) :
    labelWeight J K N (replaceOn O (tally c) (tally (second c))) =
      labelWeight (replaceOn O J K) (replaceOn O K J) N (tally c) := by
  rw [tally_second]
  apply prod_congr rfl
  intro e _
  by_cases he : O e
  · simp [replaceOn, he, tsub_tsub_cancel_of_le (tally_le c e), mul_comm]
  · simp [replaceOn, he]

theorem labelWeight_reads (J K : E → ℝ) (I O : E → Prop)
    (hJK : ∀ e, ¬ I e → ¬ O e → J e = K e) (N : Counts E)
    (F : Counts E → Counts E → Counts E → ℝ) (hF : Joint I O F) :
    Reads (fun u : Copies N => I u.1) (fun u => O u.1)
      (fun x y =>
        labelWeight J K N (replaceOn O (tally x) (tally y)) * F N (tally x) (tally y)) := by
  intro x y x' y' hx hy
  have hi := tally_agree x x' I hx
  have ho := tally_agree y y' O hy
  dsimp only
  rw [hF N _ _ _ _ hi ho]
  congr 1
  apply prod_congr rfl
  intro e _
  by_cases he : O e
  · simp [replaceOn, he, ho e he]
  by_cases hi' : I e
  · simp [replaceOn, he, hi e hi']
  simp only [replaceOn, if_neg he, hJK e hi' he, ← pow_add,
    Nat.add_sub_of_le (tally_le x e), Nat.add_sub_of_le (tally_le x' e)]

/-- Switching at a fixed total. The sums run over the actual first counts.
No boundedness or positivity is needed on this finite fibre. -/
theorem fixed_total_switch [DecidableEq E] (G : Bonds E V) (J K : E → ℝ) (I O : E → Prop)
    (A B D : Bits V) (P : Counts E → Prop) (F : Counts E → Counts E → Counts E → ℝ)
    (hJK : ∀ e, ¬ I e → ¬ O e → J e = K e) (hF : Joint I O F)
    (hP : ∀ N, P N → Movable G I O D N) (N : Counts E) :
    (∑ n ∈ splits N, pairTerm G J K A B
      (onTotal P (fun n m => F (n+m) n n)) (n,N-n)) =
    ∑ n ∈ splits N, pairTerm G (replaceOn O J K) (replaceOn O K J) (A+D) (B+D)
      (onTotal P (fun n m => F (n+m) n m)) (n,N-n) := by
  classical
  rw [split_eq_color, split_eq_color]
  by_cases hp : P N
  · have h := constrained_switch (G.unroll N) (fun u => I u.1) (fun u => O u.1)
      A B D _ (labelWeight_reads J K I O hJK N F hF) (hP N hp)
    simpa only [onTotal, tally_add_second, if_pos hp, replace_same, labelWeight_exchange]
      using h
  · simp [onTotal, tally_add_second, hp, restricted]

/-- Tested switching with factorial weights on all counts. The test may
depend arbitrarily on both exposed regions and the uncoloured total. -/
theorem weighted_switch (G : Bonds E V) (J K : E → ℝ) (I O : E → Prop)
    (A B D : Bits V) (P : Counts E → Prop) (F : Counts E → Counts E → Counts E → ℝ)
    (hJK : ∀ e, ¬ I e → ¬ O e → J e = K e)
    (hF : Joint I O F) {M : ℝ} (hBound : ∀ N n m, |F N n m| ≤ M)
    (hP : ∀ N, P N → Movable G I O D N) :
    pairRaw G J K A B (onTotal P (fun n m => F (n+m) n n)) =
    pairRaw G (replaceOn O J K) (replaceOn O K J) (A+D) (B+D)
      (onTotal P (fun n m => F (n+m) n m)) := by
  classical
  have hL := onTotal_bound P (F := fun n m => F (n+m) n n) (fun n m => hBound (n+m) n n)
  have hR := onTotal_bound P (F := fun n m => F (n+m) n m) (fun n m => hBound (n+m) n m)
  unfold pairRaw
  rw [tsum_by_total _ (summable_pairTerm G J A K B _ hL),
      tsum_by_total _ (summable_pairTerm G _ (A+D) _ (B+D) _ hR)]
  exact tsum_congr (fixed_total_switch G J K I O A B D P F hJK hF hP)

/-- Unequal graphs. Off the common region the test may specify an exact
first count. The second count there is determined by this and the total. -/
theorem fixed_edge_switch (G : Bonds E V) (J K : E → ℝ) (I : E → Prop)
    (A B D : Bits V) (P : Counts E → Prop) (F : Counts E → Counts E → ℝ)
    (hJK : ∀ e, ¬ I e → J e = K e)
    (hF : ∀ N x x', (∀ e, I e → x e = x' e) → F N x = F N x')
    {M : ℝ} (hBound : ∀ N n, |F N n| ≤ M)
    (hP : ∀ N, P N → Movable G I (fun _ => False) D N) :
    pairW G J K A B (onTotal P (fun n m => F (n+m) n)) =
      pairW G J K (A+D) (B+D) (onTotal P (fun n m => F (n+m) n)) := by
  have h := weighted_switch G J K I (fun _ => False) A B D P
    (fun N n _ => F N n) (fun e he _ => hJK e he)
    (fun N x _ x' _ hx _ => hF N x x' hx)
    (fun N n _ => hBound N n) hP
  rw [replace_none, replace_none] at h
  rw [pairW, pairW, h]

theorem weighted_switch_same (G : Bonds E V) (J : E → ℝ) (I O : E → Prop)
    (A B D : Bits V) (P : Counts E → Prop) (F : Counts E → Counts E → Counts E → ℝ)
    (hF : Joint I O F) {M : ℝ} (hBound : ∀ N n m, |F N n m| ≤ M)
    (hP : ∀ N, P N → Movable G I O D N) :
    pairW G J J A B (onTotal P (fun n m => F (n+m) n n)) =
      pairW G J J (A+D) (B+D) (onTotal P (fun n m => F (n+m) n m)) := by
  have h := weighted_switch G J J I O A B D P F (fun _ _ _ => rfl) hF hBound hP
  rw [replace_same] at h
  rw [pairW, pairW, h]

section Bounds

variable (G : Bonds E V) (J K : E → ℝ) (A B : Bits V)

theorem pairW_congr_sources {F H : Counts E → Counts E → ℝ}
    (h : ∀ n m, G.boundary n = A → G.boundary m = B → F n m = H n m) :
    pairW G J K A B F = pairW G J K A B H := by
  unfold pairW pairRaw
  congr 1
  refine tsum_congr fun ⟨n,m⟩ => ?_
  by_cases hn : G.boundary n = A
  · by_cases hm : G.boundary m = B
    · simp only [pairTerm, h n m hn hm]
    · simp [pairTerm, mass, hm]
  · simp [pairTerm, mass, hn]

theorem pairRaw_mono (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e)
    {F H : Counts E → Counts E → ℝ} {L R : ℝ}
    (hF : ∀ n m, |F n m| ≤ L) (hH : ∀ n m, |H n m| ≤ R)
    (h : ∀ n m, G.boundary n = A → G.boundary m = B → F n m ≤ H n m) :
    pairRaw G J K A B F ≤ pairRaw G J K A B H := by
  refine (summable_pairTerm G J A K B F hF).tsum_le_tsum ?_
    (summable_pairTerm G J A K B H hH)
  rintro ⟨n,m⟩
  by_cases hn : G.boundary n = A
  · by_cases hm : G.boundary m = B
    · exact mul_le_mul_of_nonneg_left (h n m hn hm)
        (mul_nonneg (mass_nonneg G J A hJ n) (mass_nonneg G K B hK m))
    · simp [pairTerm, mass, hm]
  · simp [pairTerm, mass, hn]

theorem pairW_mono (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e)
    {F H : Counts E → Counts E → ℝ} {L R : ℝ}
    (hF : ∀ n m, |F n m| ≤ L) (hH : ∀ n m, |H n m| ≤ R)
    (h : ∀ n m, G.boundary n = A → G.boundary m = B → F n m ≤ H n m) :
    pairW G J K A B F ≤ pairW G J K A B H :=
  div_le_div_of_nonneg_right (pairRaw_mono G J K A B hJ hK hF hH h)
    (mul_pos (Z_pos G J hJ) (Z_pos G K hK)).le

theorem pairW_add (F H : Counts E → Counts E → ℝ) {L R : ℝ}
    (hF : ∀ n m, |F n m| ≤ L) (hH : ∀ n m, |H n m| ≤ R) :
    pairW G J K A B (fun n m => F n m + H n m) =
      pairW G J K A B F + pairW G J K A B H := by
  unfold pairW pairRaw
  rw [← add_div, ← (summable_pairTerm G J A K B F hF).tsum_add
    (summable_pairTerm G J A K B H hH)]
  simp only [pairTerm, mul_add]

theorem pairW_split (P Q : Counts E → Prop) (F : Counts E → Counts E → ℝ)
    {M : ℝ} (hF : ∀ n m, |F n m| ≤ M) :
    pairW G J K A B (onTotal P F) =
      pairW G J K A B (onTotal (fun N => P N ∧ Q N) F) +
      pairW G J K A B (onTotal (fun N => P N ∧ ¬ Q N) F) := by
  rw [← pairW_add _ _ _ _ _ _ _ (onTotal_bound _ hF) (onTotal_bound _ hF)]
  refine pairW_congr_sources G J K A B fun n m _ _ => ?_
  by_cases hp : P (n+m) <;> by_cases hq : Q (n+m) <;> simp [onTotal, hp, hq]

theorem pairW_abs_bound (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e)
    (P : Counts E → Prop) (F : Counts E → Counts E → ℝ)
    {M : ℝ} (hF : ∀ n m, |F n m| ≤ M) :
    |pairW G J K A B (onTotal P F)| ≤
      M * pairW G J K A B (onTotal P (fun _ _ => 1)) := by
  have h := summable_pairTerm G J A K B _ (onTotal_bound P hF)
  have h' := summable_pairTerm G J A K B _ (onTotal_one_bound P)
  have hZ := mul_pos (Z_pos G J hJ) (Z_pos G K hK)
  rw [pairW, abs_div, abs_of_pos hZ, pairW, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hZ.le
  unfold pairRaw
  rw [← Real.norm_eq_abs, ← h'.tsum_mul_left]
  apply (norm_tsum_le_tsum_norm (summable_real_norm h)).trans
  refine (summable_real_norm h).tsum_le_tsum ?_ (h'.mul_left M)
  rintro ⟨n,m⟩
  have h0 := mul_nonneg (mass_nonneg G J A hJ n) (mass_nonneg G K B hK m)
  simp only [pairTerm, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
  by_cases hp : P (n+m)
  · simp only [onTotal, if_pos hp, mul_one]
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (hF _ _) h0
  · simp [onTotal, hp]

end Bounds

/-- The only extra input here is an ordinary untested toggle on P. The
exceptional mass on the right is in the switched source law, before
division by either source correlation. -/
theorem weighted_switch_error (G : Bonds E V) (J : E → ℝ) (I O : E → Prop)
    (A B D : Bits V) (P : Counts E → Prop) (F : Counts E → Counts E → Counts E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hF : Joint I O F) {M : ℝ}
    (hBound : ∀ N n m, |F N n m| ≤ M)
    (hP : ∀ N, P N → Movable G (fun _ => False) (fun _ => False) D N) :
    |pairW G J J A B (onTotal P (fun n m => F (n+m) n n)) -
      pairW G J J (A+D) (B+D) (onTotal P (fun n m => F (n+m) n m))| ≤
      2 * M * pairW G J J (A+D) (B+D)
        (onTotal (fun N => P N ∧ ¬ Movable G I O D N) (fun _ _ => 1)) := by
  let Q := Movable G I O D
  let Bad := fun N => P N ∧ ¬ Q N
  have hg := weighted_switch_same G J I O A B D (fun N => P N ∧ Q N) F
    hF hBound (fun _ h => h.2)
  have hb := fixed_edge_switch G J J (fun _ => False) A B D Bad (fun _ _ => 1)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => le_of_eq abs_one)
    (fun N h => hP N h.1)
  have hL (n m : Counts E) := hBound (n+m) n n
  have hR (n m : Counts E) := hBound (n+m) n m
  rw [pairW_split _ _ _ _ _ P Q _ hL, pairW_split _ _ _ _ _ P Q _ hR, hg,
    add_sub_add_left_eq_sub]
  apply (abs_sub _ _).trans
  apply (add_le_add (pairW_abs_bound G J J A B hJ hJ Bad _ hL)
    (pairW_abs_bound G J J (A+D) (B+D) hJ hJ Bad _ hR)).trans
  rw [hb, mul_assoc, two_mul]

end
end IsingCurrent
