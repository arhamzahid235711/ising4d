import Ising4D.formal.Partition

/-!
# Deleting vertices, with the designated terminals retained as data

Setting the incident couplings to zero does not erase a repeated terminal.
The paper requires both designated vertices to survive before constructing
their binary source sum. We implement this convention explicitly.

The comparison for deletion of any set of bonds follows directly from a
weighted switch. It holds without a finite type of vertices.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch

variable {E V : Type*}

def incident (G : Bonds E V) (S : Set V) (e : E) : Prop :=
  G.left e ∈ S ∨ G.right e ∈ S

def eraseSites (G : Bonds E V) (S : Set V) (J : E → ℝ) : E → ℝ :=
  eraseBonds (incident G S) J

theorem eraseSites_nonneg (G : Bonds E V) (S : Set V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (e : E) : 0 ≤ eraseSites G S J e :=
  eraseBonds_nonneg _ _ hJ e

@[simp] theorem eraseSites_empty (G : Bonds E V) (J : E → ℝ) :
    eraseSites G ∅ J = J := by
  funext e
  simp [eraseSites, eraseBonds, incident, replaceOn]

theorem eraseSites_twice (G : Bonds E V) (J : E → ℝ) (S T : Set V) :
    eraseSites G T (eraseSites G S J) = eraseSites G (S ∪ T) J := by
  funext e
  by_cases h : incident G T e
  · have h' : incident G (S ∪ T) e :=
      h.imp (fun a => Or.inr a) (fun a => Or.inr a)
    simp [eraseSites, eraseBonds, replaceOn, h, h']
  · have h' : incident G (S ∪ T) e ↔ incident G S e := by
      unfold incident at *
      simp only [Set.mem_union]
      tauto
    by_cases hs : incident G S e
    · simp [eraseSites, eraseBonds, replaceOn, h, hs, h'.mpr hs]
    · simp [eraseSites, eraseBonds, replaceOn, h, hs, mt h'.mp hs]

variable [Fintype E] [DecidableEq V]

def remaining (G : Bonds E V) (J : E → ℝ) (S : Set V) (x y : V) : ℝ := by
  classical
  exact if x ∈ S ∨ y ∈ S then 0 else correlation G (eraseSites G S J) (pair x y)

theorem correlation_nonneg (G : Bonds E V) (J : E → ℝ) (A : Bits V)
    (hJ : ∀ e, 0 ≤ J e) : 0 ≤ correlation G J A :=
  div_nonneg (Z_nonneg G J A hJ) (Z_pos G J hJ).le

theorem correlation_zero (G : Bonds E V) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) :
    correlation G J 0 = 1 :=
  div_self (Z_pos G J hJ).ne'

theorem remaining_nonneg (G : Bonds E V) (J : E → ℝ) (S : Set V) (x y : V)
    (hJ : ∀ e, 0 ≤ J e) : 0 ≤ remaining G J S x y := by
  unfold remaining
  split
  · exact le_rfl
  · exact correlation_nonneg _ _ _ (eraseSites_nonneg _ _ _ hJ)

theorem remaining_empty (G : Bonds E V) (J : E → ℝ) (x y : V) :
    remaining G J ∅ x y = correlation G J (pair x y) := by
  simp [remaining]

theorem remaining_of_deleted (G : Bonds E V) (J : E → ℝ) (S : Set V) (x y : V)
    (h : x ∈ S ∨ y ∈ S) : remaining G J S x y = 0 := by
  simp [remaining, h]

theorem remaining_self (G : Bonds E V) (J : E → ℝ) (S : Set V) (x : V)
    (hJ : ∀ e, 0 ≤ J e) (hx : x ∉ S) : remaining G J S x x = 1 := by
  simp [remaining, hx, correlation_zero _ _ (eraseSites_nonneg G S J hJ)]

theorem remaining_comm (G : Bonds E V) (J : E → ℝ) (S : Set V) (x y : V) :
    remaining G J S x y = remaining G J S y x := by
  by_cases h : x ∈ S ∨ y ∈ S
  · simp [remaining, h, h.symm]
  · have h' : ¬ (y ∈ S ∨ x ∈ S) := fun hv => h hv.symm
    simp [remaining, h, h', pair_comm x y]

/-- Every positive mass in the smaller graph provides an admissible toggle.
On the other side the same event is retained. -/
theorem eraseBonds_exact (G : Bonds E V) (J : E → ℝ) (I : E → Prop)
    (A : Bits V) (hJ : ∀ e, 0 ≤ J e) :
    correlation G (eraseBonds I J) A =
      pairW G J (eraseBonds I J) A 0 (onTotal
        (Movable G I (fun _ => False) A) (fun _ _ => 1)) := by
  let K := eraseBonds I J
  let P := Movable G I (fun _ => False) A
  have sw := fixed_edge_switch G J K I 0 A A P (fun _ _ => 1)
    (fun e he => by simp [K, eraseBonds, replaceOn, he])
    (fun _ _ _ _ => rfl) (fun _ _ => le_of_eq abs_one) (fun _ h => h)
  have hA : A + A = 0 := by simpa using CurrentSwitch.add_cancel 0 A
  rw [zero_add, hA] at sw
  have h0 : pairW G J K 0 A (fun _ _ => 1) = correlation G K A := by
    rw [pairW_one, correlation_zero _ _ hJ, one_mul]
  refine h0.symm.trans (Eq.trans ?_ sw)
  unfold pairW pairRaw
  congr 1
  refine tsum_congr fun ⟨n,m⟩ => ?_
  by_cases hm : mass G K A m = 0
  · simp [pairTerm, hm]
  obtain ⟨ha, hs⟩ := mass_supported _ _ _ _ hm
  have hp : P (n+m) := (movable_iff_counts _ _ _ _ _).mpr
    ⟨m, le_add_self, ha, fun e he => hs e (by simp [K, eraseBonds, replaceOn, he]),
      fun _ h => h.elim⟩
  simp only [pairTerm, onTotal, if_pos hp]

theorem eraseBonds_le (G : Bonds E V) (J : E → ℝ) (I : E → Prop)
    (A : Bits V) (hJ : ∀ e, 0 ≤ J e) :
    correlation G (eraseBonds I J) A ≤ correlation G J A := by
  have hK := eraseBonds_nonneg I J hJ
  rw [eraseBonds_exact G J I A hJ]
  calc
    _ ≤ pairW G J (eraseBonds I J) A 0 (fun _ _ => 1) := by
      apply pairW_mono G J _ _ _ hJ hK (onTotal_one_bound _) (fun _ _ => le_of_eq abs_one)
      intro n m _ _
      exact (le_abs_self _).trans (onTotal_one_bound _ n m)
    _ = _ := by rw [pairW_one, correlation_zero _ _ hK, mul_one]

theorem remaining_antitone (G : Bonds E V) (J : E → ℝ) (x y : V)
    (hJ : ∀ e, 0 ≤ J e) : Antitone (fun S => remaining G J S x y) := by
  intro S T hST
  change remaining G J T x y ≤ remaining G J S x y
  by_cases ht : x ∈ T ∨ y ∈ T
  · rw [remaining_of_deleted _ _ _ _ _ ht]
    exact remaining_nonneg _ _ _ _ _ hJ
  have hs : ¬(x ∈ S ∨ y ∈ S) := fun h => ht (h.imp (fun hz => hST hz) (fun hz => hST hz))
  simp only [remaining, if_neg ht, if_neg hs]
  have h := eraseBonds_le G (eraseSites G S J) (incident G T) (pair x y)
    (eraseSites_nonneg G S J hJ)
  change correlation G (eraseSites G T (eraseSites G S J)) _ ≤ _ at h
  rw [eraseSites_twice, Set.union_eq_right.mpr hST] at h
  exact h

theorem remaining_le (G : Bonds E V) (J : E → ℝ) (S : Set V) (x y : V)
    (hJ : ∀ e, 0 ≤ J e) : remaining G J S x y ≤ correlation G J (pair x y) := by
  rw [← remaining_empty]
  exact remaining_antitone _ _ _ _ hJ (Set.empty_subset S)

end
end IsingCurrent
