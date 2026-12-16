import Ising4D.formal.PriceExtend
import Ising4D.formal.CutCosts

/-!
# Cutting an unnormalised disconnection on a depleted graph

The two terminal rows can differ. Each may contain zeros at every
deleted label, including the root. A cut on this graph has two
one-sided costs. Only the lower estimate needs the price of extending
the inner detector through the finite annulus.
-/

namespace IsingCurrent.Price

noncomputable section
open Detector Finset ConnectedHit Simultaneous Triple Ordered Trail
open scoped Classical

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
variable (G : Bonds E V) (J : E → ℝ) (a b : V) (h k : V → ℝ)

/-- Product of the unnormalised current rows, tested jointly. -/
def tested (P : Event E) : ℝ := average h k fun x y => pairEvent G J a x b y P

/-- The inner disconnection and failure of the exterior detector. -/
def restricted (r : V → ℕ) (d : ℕ) (C : Cut) : ℝ :=
  tested G J a b h k (avoid (Local G r d a b) (Exterior G r C))

theorem tested_apart :
    tested G J a b h k (FarApart G a b) = apart G J a b h k ∅ := by
  rw [apart,after_empty]
  rfl

theorem tested_local (r : V → ℕ) (d : ℕ) :
    tested G J a b h k (Local G r d a b) = localJ G J a b h k r d := rfl

theorem average_amount (δ : ℝ) :
    average h k (fun x y => correlation G J (pair a x) * correlation G J (pair b y) * δ) =
    amount G J h a ∅ * amount G J k b ∅ * δ := by
  simp only [average,amount,Ordered.row,remaining_empty,sum_mul,mul_sum,mul_assoc]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring

theorem tested_split (P Q : Event E) (i : ∀ n m, Q n m → P n m) :
    tested G J a b h k (avoid P Q) = tested G J a b h k P - tested G J a b h k Q := by
  rw [eq_sub_iff_add_eq,tested,tested,tested,← average_add]
  congr 1
  funext x y
  unfold pairEvent
  rw [← pairW_add _ _ _ _ _ _ _ (eventTest_bound _) (eventTest_bound _)]
  refine pairW_congr_sources _ _ _ _ _ fun n m _ _ => ?_
  by_cases hq : Q n m
  · simp [eventTest,avoid,hq,i n m hq]
  · by_cases hp : P n m <;> simp [eventTest,avoid,hq,hp]

theorem tested_mono (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y)
    (P Q : Event E) (i : ∀ n m, P n m → Q n m) :
    tested G J a b h k P ≤ tested G J a b h k Q := by
  refine average_le h k hh hk fun x y => ?_
  refine pairW_mono _ _ _ _ _ hJ hJ (eventTest_bound P) (eventTest_bound Q) ?_
  intro n m _ _
  by_cases hp : P n m
  · simp [eventTest,hp,i n m hp]
  · by_cases hq : Q n m <;> simp [eventTest,hp,hq]

theorem tested_union (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y)
    (P Q : Event E) :
    tested G J a b h k (fun n m => P n m ∨ Q n m) ≤
      tested G J a b h k P + tested G J a b h k Q := by
  rw [tested,tested,tested,← average_add]
  exact average_le h k hh hk fun x y => pairEvent_union G J a x b y hJ P Q

theorem tested_first (P : Counts E → Prop) :
    tested G J a b h k (fun n _ => P n) =
      (∑ x, h x * observe G J (pair a x) (fun n => if P n then 1 else 0)) *
        amount G J k b ∅ := by
  simp only [tested,pairEvent_first,amount,Ordered.row,remaining_empty]
  exact average_mul h k _ _

theorem tested_second (P : Counts E → Prop) :
    tested G J a b h k (fun _ m => P m) =
      amount G J h a ∅ *
      (∑ y, k y * observe G J (pair b y) (fun m => if P m then 1 else 0)) := by
  simp only [tested,pairEvent_second,amount,Ordered.row,remaining_empty]
  exact average_mul h k _ _

variable (r : V → ℕ) (d : ℕ) (C : Cut)

theorem restricted_upper (hr : Height G r) (hg : 4*C.m ≤ C.l)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y)
    {δ : ℝ} (ha : ∀ K : Set V, offCost G (eraseSites G K J) r C a ≤ δ)
    (hb : ∀ K : Set V, offCost G (eraseSites G K J) r C b ≤ δ) :
    apart G J a b h k ∅ ≤ restricted G J a b h k r d C +
      amount G J h a ∅ * amount G J k b ∅ * (2*δ) := by
  let P : Event E := fun n _ => Stray G r C a n
  let Q : Event E := fun _ m => Stray G r C b m
  rw [← tested_apart,restricted]
  refine (tested_mono G J a b h k hJ hh hk _ (fun n m =>
    avoid (Local G r d a b) (Exterior G r C) n m ∨ (P n m ∨ Q n m)) ?_).trans ?_
  · intro n m h
    by_cases he : Exterior G r C n m
    · exact Or.inr (false_positive G r C a b n m he h)
    · exact Or.inl ⟨fun p => h (p.relax fun _ hh => hh.elim),he⟩
  refine (tested_union G J a b h k hJ hh hk _ _).trans (add_le_add le_rfl ?_)
  apply (tested_union G J a b h k hJ hh hk P Q).trans
  rw [← average_amount,tested,tested,← average_add]
  refine average_le h k hh hk fun x y => ?_
  unfold P Q
  rw [pairEvent_first,pairEvent_second]
  exact (add_le_add
    (mul_le_mul_of_nonneg_right (stray_bound G J r hr C hg a x hJ ha)
      (correlation_nonneg G J _ hJ))
    (mul_le_mul_of_nonneg_left (stray_bound G J r hr C hg b y hJ hb)
      (correlation_nonneg G J _ hJ))).trans_eq (by ring)

/-- Successful exterior checks can only miss a true connection
through the detector shell, a neutral crossing, or a detour. -/
theorem restricted_lower (hr : Height G r) (ha : r a ≤ C.m) (hb : r b ≤ C.m)
    (hd : d ≤ C.R) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y)
    {δ : ℝ} (hc : ∀ x y, middleCost G r J C a x b y ≤
      correlation G J (pair a x) * correlation G J (pair b y) * δ) :
    restricted G J a b h k r d C ≤ apart G J a b h k ∅ +
      (localJ G J a b h k r d - localJ G J a b h k r C.R) +
      (amount G J h a ∅ * amount G J k b ∅ * δ +
       oneFailure G J a h r C.M C.R * amount G J k b ∅ +
       amount G J h a ∅ * oneFailure G J b k r C.M C.R) := by
  let L := Local G r d a b
  let R := Local G r C.R a b
  let P := FarApart G a b
  let Q := avoid L R
  let A := opposite (Clear G r C a b)
  let U : Event E := fun n _ => Miss G n a r C.M C.R
  let V : Event E := fun _ m => Miss G m b r C.M C.R
  have hp (n m) (h : avoid L (Exterior G r C) n m) :
      (P n m ∨ Q n m) ∨ ((A n m ∨ U n m) ∨ V n m) := by
    by_cases h₀ : Joined G (n+m) a b
    · by_cases h₁ : R n m
      · by_cases h₂ : Clear G r C a b n m
        · by_cases h₃ : Direct G r C a n
          · by_cases h₄ : Direct G r C b m
            · exact (h.2 (first_cut G r hr C a b n m ha hb h₃ h₄ h₂ h₀ h₁)).elim
            · unfold Direct at h₄
              push_neg at h₄
              obtain ⟨z,_,hz,hz',hp⟩ := h₄
              exact Or.inr (Or.inr ⟨z,hz,hz',hp⟩)
          · unfold Direct at h₃
            push_neg at h₃
            obtain ⟨z,_,hz,hz',hp⟩ := h₃
            exact Or.inr (Or.inl (Or.inr ⟨z,hz,hz',hp⟩))
        · exact Or.inr (Or.inl (Or.inl h₂))
      · exact Or.inl (Or.inr ⟨h.1,h₁⟩)
    · exact Or.inl (Or.inl h₀)
  have hu := tested_union G J a b h k hJ hh hk
  have hw : tested G J a b h k A ≤ amount G J h a ∅ * amount G J k b ∅ * δ := by
    rw [← average_amount]
    exact average_le h k hh hk fun x y =>
      (pairEvent_middle G r J C a x b y hJ).trans (hc x y)
  have hv := (tested_mono G J a b h k hJ hh hk _ _ hp).trans
    ((hu _ _).trans (add_le_add (hu P Q)
      ((hu _ V).trans (add_le_add ((hu A U).trans (add_le_add hw le_rfl)) le_rfl))))
  unfold P Q L R U V at hv
  rw [tested_apart,tested_split _ _ _ _ _ _ _ _ (local_early G r d C.R a b hd),
    tested_local,tested_local,tested_first,tested_second] at hv
  exact hv

end
end IsingCurrent.Price
