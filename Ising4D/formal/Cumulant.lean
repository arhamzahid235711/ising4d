import Ising4D.formal.Partition
import Mathlib.Tactic.Linarith

/-!
# The fourth cumulant and the bond rule

The two-current interaction mass is minus half the fourth cumulant.
The covariance of a spin pair with a bond product splits into the two
disconnection masses. All assertions use arbitrary finite graphs with
nonnegative couplings and include repeated terminal labels.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset

variable {E V : Type*}

/-- Each component is closed. -/
theorem component_closed (G : Bonds E V) (N : Counts E) (b : V) :
    ClosedFor G N (fun _ => False) (Joined G N b) := by
  intro e he hi
  have p := Joins.edge G N (fun _ => False) e he hi
  exact ⟨fun h => h.trans p, fun h => h.trans p.symm⟩

variable [Fintype E] [DecidableEq V]

omit [Fintype E] in
theorem pair_four (a x b y : V) :
    pair a x + pair b y = pair x y + pair a b := by
  unfold pair
  ac_rfl

/-- Unnormalised two-current mass of a condition on the total, with both
currents on the same graph. -/
def eventMass (G : Bonds E V) (J : E → ℝ) (A B : Bits V) (P : Counts E → Prop) : ℝ :=
  pairW G J J A B (onTotal P (fun _ _ => 1))

theorem eventMass_true (G : Bonds E V) (J : E → ℝ) (A B : Bits V) :
    eventMass G J A B (fun _ => True) = correlation G J A * correlation G J B := by
  rw [eventMass, ← pairW_one]
  refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
  simp [onTotal]

theorem eventMass_nonneg (G : Bonds E V) (J : E → ℝ) (A B : Bits V)
    (P : Counts E → Prop) (hJ : ∀ e, 0 ≤ J e) :
    0 ≤ eventMass G J A B P := by
  rw [eventMass, pairW_eq_tsum]
  refine tsum_nonneg fun p => mul_nonneg
    (mul_nonneg (W_nonneg G J A hJ p.1) (W_nonneg G J B hJ p.2)) ?_
  unfold onTotal
  split <;> simp

theorem eventMass_congr (G : Bonds E V) (J : E → ℝ) (A B : Bits V)
    {P Q : Counts E → Prop}
    (h : ∀ n m, G.boundary n = A → G.boundary m = B → (P (n+m) ↔ Q (n+m))) :
    eventMass G J A B P = eventMass G J A B Q := by
  refine pairW_congr_sources _ _ _ _ _ fun n m hn hm => ?_
  by_cases hp : P (n+m)
  · simp only [onTotal, if_pos hp, if_pos ((h n m hn hm).mp hp)]
  · simp only [onTotal, if_neg hp, if_neg (mt (h n m hn hm).mpr hp)]

theorem eventMass_split (G : Bonds E V) (J : E → ℝ) (A B : Bits V)
    (P Q : Counts E → Prop) :
    eventMass G J A B P = eventMass G J A B (fun N => P N ∧ Q N)
      + eventMass G J A B (fun N => P N ∧ ¬ Q N) :=
  pairW_split G J J A B P Q (fun _ _ => 1) (fun _ _ => le_of_eq abs_one)

theorem eventMass_compl (G : Bonds E V) (J : E → ℝ) (A B : Bits V)
    (P : Counts E → Prop) :
    eventMass G J A B P + eventMass G J A B (fun N => ¬ P N) =
    correlation G J A * correlation G J B := by
  have h := eventMass_split G J A B (fun _ => True) P
  simpa only [eventMass_true, true_and] using h.symm

theorem eventMass_swap (G : Bonds E V) (J : E → ℝ) (A B : Bits V)
    (P : Counts E → Prop) :
    eventMass G J A B P = eventMass G J B A P := by
  rw [eventMass, eventMass, pairW_eq_tsum, pairW_eq_tsum,
    ← (Equiv.prodComm (Counts E) (Counts E)).tsum_eq]
  refine tsum_congr fun ⟨n,m⟩ => ?_
  change W G J A m * W G J B n * onTotal P _ m n =
    W G J B n * W G J A m * onTotal P _ n m
  rw [mul_comm (W G J A m)]
  unfold onTotal
  rw [add_comm m n]

/-- Mass of the two source pairs in a single component. -/
def interaction (G : Bonds E V) (J : E → ℝ) (a x b y : V) : ℝ :=
  eventMass G J (pair a x) (pair b y) (fun N => Joined G N a b)

/-- Mass of the two source pairs in separate components. -/
def disconnection (G : Bonds E V) (J : E → ℝ) (a x b y : V) : ℝ :=
  eventMass G J (pair a x) (pair b y) (fun N => ¬ Joined G N a b)

theorem interaction_add_disconnection (G : Bonds E V) (J : E → ℝ) (a x b y : V) :
    interaction G J a x b y + disconnection G J a x b y =
      correlation G J (pair a x) * correlation G J (pair b y) :=
  eventMass_compl G J (pair a x) (pair b y) _

theorem disconnection_nonneg (G : Bonds E V) (J : E → ℝ) (a x b y : V)
    (hJ : ∀ e, 0 ≤ J e) : 0 ≤ disconnection G J a x b y :=
  eventMass_nonneg _ _ _ _ _ hJ

theorem interaction_nonneg (G : Bonds E V) (J : E → ℝ) (a x b y : V)
    (hJ : ∀ e, 0 ≤ J e) : 0 ≤ interaction G J a x b y :=
  eventMass_nonneg _ _ _ _ _ hJ

def fourthCumulant (G : Bonds E V) (J : E → ℝ) (a x b y : V) : ℝ :=
  correlation G J (pair a x + pair b y)
  - correlation G J (pair a x) * correlation G J (pair b y)
  - correlation G J (pair a b) * correlation G J (pair x y)
  - correlation G J (pair a y) * correlation G J (pair b x)

variable [Fintype V]

/-- Parity in the component of b. If a is elsewhere then precisely one
of x,y joins b, and otherwise x and y are either both there or both absent.
Labels may coincide. -/
theorem four_component (G : Bonds E V) (N : Counts E) (x y a b : V)
    (hN : G.boundary N = pair x y + pair a b) :
    (Joined G N a b → (Joined G N b x ↔ Joined G N b y)) ∧
    (¬ Joined G N a b → (Joined G N b x ↔ ¬ Joined G N b y)) := by
  classical
  have hz := even_on_closed G N _ (component_closed G N b)
  rw [hN] at hz
  have hba : Joined G N b a ↔ Joined G N a b := ⟨Joins.symm, Joins.symm⟩
  have hbb : Joined G N b b := Joins.refl _ _ _ _
  simp only [pair, Pi.add_apply, site, sum_add_distrib, sum_ite_eq', mem_filter,
    mem_univ, true_and, hbb, hba, if_true] at hz
  by_cases h : Joined G N a b <;> by_cases hx : Joined G N b x <;>
    by_cases hy : Joined G N b y <;> simp [h, hx, hy] at hz ⊢

/-- Switch a prescribed second pair into the first current, retaining every
condition on the total. -/
theorem eventMass_pair (G : Bonds E V) (J : E → ℝ) (A : Bits V)
    (b y : V) (P : Counts E → Prop) :
    eventMass G J A (pair b y) P =
    eventMass G J (A + pair b y) 0 (fun N => P N ∧ Joined G N b y) := by
  let Q := fun N => P N ∧ Joined G N b y
  have sw := fixed_edge_switch G J J (fun _ => False) A (pair b y) (pair b y) Q
    (fun _ _ => 1) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => le_of_eq abs_one)
    (fun N h => movable_of_joins G N _ b y h.2)
  have hz : pair b y + pair b y = 0 := by simpa using CurrentSwitch.add_cancel 0 (pair b y)
  rw [hz] at sw
  apply Eq.trans _ sw
  refine eventMass_congr G J A (pair b y) (P := P) (Q := Q) fun n m _ hm => ?_
  exact ⟨fun h => ⟨h, (source_joined G m b y hm).mono le_add_self⟩, And.left⟩

theorem interaction_exchange (G : Bonds E V) (J : E → ℝ) (a x b y : V) :
    interaction G J a x b y = interaction G J a y b x := by
  rw [interaction, interaction, eventMass_pair, eventMass_pair, pair_four a x b y,
    pair_four a y b x, pair_comm y x]
  refine eventMass_congr _ _ _ _ fun n m hn hm => ?_
  have hp := four_component G (n+m) x y a b (by rw [Bonds.boundary_add, hn, hm, add_zero])
  exact and_congr_right fun h => (hp.1 h).symm

theorem interaction_reverse (G : Bonds E V) (J : E → ℝ) (a x b y : V) :
    interaction G J a x b y = interaction G J x a b y := by
  rw [interaction, interaction, pair_comm x a]
  refine eventMass_congr _ _ _ _ fun n m hn _ => ?_
  have h := (source_joined G n a x hn).mono (show n ≤ n+m from le_self_add)
  exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

omit [Fintype V] in
theorem interaction_swap (G : Bonds E V) (J : E → ℝ) (a x b y : V) :
    interaction G J a x b y = interaction G J b y a x := by
  rw [interaction, interaction, eventMass_swap]
  exact eventMass_congr _ _ _ _ fun _ _ _ _ => ⟨Joins.symm,Joins.symm⟩

/-- The covariance formula in eq:bondrule. Differentiability of the spin
correlation is a separate step. -/
theorem bond_rule (G : Bonds E V) (J : E → ℝ) (x y a b : V)
    (hJ : ∀ e, 0 ≤ J e) :
    correlation G J (pair x y + pair a b) -
      correlation G J (pair x y) * correlation G J (pair a b) =
    disconnection G J a x b y + disconnection G J a y b x := by
  let A := pair x y + pair a b
  let P := fun N => ¬ Joined G N a b
  have hc : correlation G J (pair x y) * correlation G J (pair a b) =
      eventMass G J A 0 (fun N => Joined G N a b) := by
    rw [← eventMass_true, eventMass_pair]
    simp only [A, true_and]
  have h0 : correlation G J 0 = 1 := div_self (Z_pos G J hJ).ne'
  have ht := eventMass_compl G J A 0 (fun N => Joined G N a b)
  rw [h0, mul_one] at ht
  rw [hc, ← ht, add_sub_cancel_left, eventMass_split G J A 0 P (fun N => Joined G N b y),
    disconnection, disconnection, eventMass_pair, eventMass_pair, pair_four a x b y,
    pair_four a y b x, pair_comm y x]
  congr 1
  refine eventMass_congr _ _ _ _ fun n m hn hm => ?_
  have hp := four_component G (n+m) x y a b (by rw [Bonds.boundary_add, hn, hm, add_zero])
  exact and_congr_right fun h => (hp.2 h).symm

/-- Eq. (Idef), including repeated vertices. -/
theorem interaction_eq_cumulant (G : Bonds E V) (J : E → ℝ) (a x b y : V)
    (hJ : ∀ e, 0 ≤ J e) :
    interaction G J a x b y = -(1/2) * fourthCumulant G J a x b y := by
  unfold fourthCumulant
  rw [pair_four, mul_comm (correlation G J (pair a b))]
  linarith only [bond_rule G J x y a b hJ, interaction_exchange G J a x b y,
    interaction_add_disconnection G J a x b y, interaction_add_disconnection G J a y b x]

end
end IsingCurrent
