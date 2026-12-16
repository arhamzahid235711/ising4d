import Ising4D.formal.GapExpansion

/-!
# Uniform exterior test comparison at different roots

The common series does not know the starting point. Control of its
error uses the full graph for the geometric prefix, even when the
exterior graph has deletions. No division by an exterior row occurs.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent CurrentSwitch Finset Real
open scoped Classical

variable {S : Finset Site} {o : Site} {m M m' : ℕ} {β γ B C η ε ξ Z ρ : ℝ}
variable {D J L : bonds S → ℝ} {X Y : Set S} {a b : S} {h : Site → ℝ}
variable {w : AnnularSeries S o m M β γ B C}

theorem TwoEnds.outer_only (q : TwoEnds S o m M γ J L D X Y) (m' : ℕ) :
    TwoEnds S o m' M γ (fun _ => γ) L L ∅ Y := by
  exact ⟨⟨fun e => (q.arms.nonneg e).trans (q.arms.outer e),q.arms.bound_outer,
    le_rfl,le_rfl,q.arms.bound_outer,fun e he => q.no_inner e (not_lt.mpr he),
    fun _ _ => rfl,Set.empty_subset _,q.arms.outer_mask⟩,fun _ _ => rfl,q.no_inner⟩

theorem TwoEnds.inner_only (q : TwoEnds S o m M γ J L D X Y) :
    TwoEnds S o m M γ J (fun _ => γ) J X ∅ := by
  exact ⟨⟨fun e => (q.arms.nonneg e).trans (q.arms.inner e),le_rfl,q.arms.bound_inner,
    q.arms.bound_inner,le_rfl,fun _ _ => rfl,fun e he => q.no_outer e (not_le.mpr he),
    q.arms.inner_mask,Set.empty_subset _⟩,q.no_outer,fun _ _ => rfl⟩

def AnnularSeries.outerAverage (w : AnnularSeries S o m M β γ B C)
    (L : bonds S → ℝ) (Y : Set S) (h : Site → ℝ) (i : ℕ)
    (O : S → Counts (bonds S) → ℝ) : ℝ :=
  ∑ z ∈ (w.b i).sites, (w.b i).weight z *
    (G γ (z.val-o) * (1-w.α)^i *
      terminalObserve (spinGraph S) L Y z (fun y => h y.val) O)

def AnnularSeries.outerExpansion (w : AnnularSeries S o m M β γ B C)
    (L : bonds S → ℝ) (Y : Set S) (h : Site → ℝ)
    (O : S → Counts (bonds S) → ℝ) : ℝ :=
  w.α * ∑ i ∈ range w.k, w.outerAverage L Y h i O

def AnnularSeries.exteriorPrice (w : AnnularSeries S o m M β γ B C)
    (η ε ξ : ℝ) : ℝ :=
  w.expansionPrice η ε ξ + w.α * ∑ i ∈ range w.k, w.drift η ε i * (1+η)

/-- The row at a mark is dominated by the full one. -/
theorem FullProfile.mark_row (p : FullProfile w a h η ε)
    (L : bonds S → ℝ) (Y : Set S) (hL : ∀ e, 0 ≤ L e) (hL' : L ≤ fun _ => γ)
    (i : ℕ) (hi : i < w.k) (z : S) (hz : z ∈ (w.b i).sites) :
    terminalRow (spinGraph S) L Y z (fun y => h y.val) ≤ 1+η := by
  have hr := (abs_le.mp (p.mark i hi h (Or.inl rfl) z hz)).2
  apply (terminalRow_mono _ (fun _ => γ) _ ∅ _ _ _ hL hL'
    (Set.empty_subset _) (fun _ => p.nonneg _)).trans
  linarith only [hr]

theorem FullProfile.outer_average (p : FullProfile w a h η ε)
    (q : TwoEnds S o m' M γ J L D X Y)
    (O : S → Counts (bonds S) → ℝ) (hZ : 0 ≤ Z) (hb : ∀ y n, |O y n| ≤ Z)
    (i : ℕ) (hi : i < w.k) :
    |w.armAverage (fun _ => γ) L ∅ Y a h i (fun y _ l => O y l) -
      w.outerAverage L Y h i O| ≤ Z * (w.drift η ε i * (1+η)) := by
  have hL (e) := (q.arms.nonneg e).trans (q.arms.outer e)
  let P := prefixWeight (spinGraph S) (fun _ => γ) (radiusAt S o) w.b w.T w.α i
  have hP (n) : |P n| ≤ 1 := by
    have hf := prefixWeight_bounds (spinGraph S) (fun _ => γ) (radiusAt S o) w.b i
      (fun _ => w.strength) (fun j hj => w.positive j (hj.trans hi)) w.cap.le w.rate w.scaled n
    exact (abs_of_nonneg hf.1).trans_le hf.2
  let K := Z * (w.drift η ε i * (1+η))
  have hs : (∑ z ∈ (w.b i).sites, (w.b i).weight z * G γ (z.val-o)) * K = K := by
    rw [w.normalized i hi,one_mul]
  apply le_trans _ hs.le
  rw [AnnularSeries.armAverage,AnnularSeries.outerAverage,← sum_sub_distrib,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro z hz
  have hv := (terminalObserve_abs (spinGraph S) L Y z (fun y => h y.val)
    O hL (fun _ => p.nonneg _) hb).trans
      (mul_le_mul_of_nonneg_right (p.mark_row L Y hL q.arms.bound_outer i hi z hz) hZ)
  rw [splitVisit_product (spinGraph S) (fun _ => γ) ∅ a (fun y => h y.val) L Y z P O hP hb,
    show terminalWeight (fun _ : S => (1:ℝ)) ∅ a z = 1 by simp [terminalWeight],one_mul,
    ← mul_sub,← sub_mul,abs_mul,abs_of_nonneg (w.positive i hi z hz),abs_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (w.positive i hi z hz)
  have hu := p.short_geometric i hi z hz
  apply (mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)).trans_eq
  unfold K
  ring

/-- Compare a single root with the same common expansion. -/
theorem FullProfile.exterior (p : FullProfile w a h η ε)
    (u : ReducedPrice w a h L Y ξ) (q : TwoEnds S o m' M γ J L D X Y)
    (O : S → Counts (bonds S) → ℝ) (ht : ∀ y, Observes (outsideCut S o M) (O y))
    (hZ : 0 ≤ Z) (hb : ∀ y n, |O y n| ≤ Z) :
    |terminalObserve (spinGraph S) L Y a (fun y => h y.val) O -
      w.outerExpansion L Y h O| ≤ Z * w.exteriorPrice η ε ξ := by
  have hu : ReducedPrice w a h L (∅ ∪ Y) ξ := by simpa
  have he := p.expansion_error hu (q.outer_only m) (fun y _ l => O y l)
    (fun y _ l _ l' _ hl => ht y l l' hl) hZ (fun y _ => hb y)
  rw [Set.empty_union] at he
  rw [AnnularSeries.exteriorPrice,mul_add]
  apply (abs_sub_le _ _ _).trans
  refine add_le_add he ?_
  rw [AnnularSeries.expansion,AnnularSeries.outerExpansion,← mul_sub,← sum_sub_distrib,
    abs_mul,abs_of_nonneg w.rate,mul_left_comm Z]
  rw [mul_sum]
  apply mul_le_mul_of_nonneg_left _ w.rate
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i hi => p.outer_average q O hZ hb i (mem_range.mp hi))

/-- A budget for one starting point prescribed using rows and charges
only. The exterior comparison is a consequence of the budget. -/
def ExteriorBudget (w : AnnularSeries S o m M β γ B C) (L : bonds S → ℝ)
    (Y : Set S) (a : S) (h : Site → ℝ) (ρ : ℝ) : Prop :=
  ∃ η ε ξ, FullProfile w a h η ε ∧ ReducedPrice w a h L Y ξ ∧ w.exteriorPrice η ε ξ ≤ ρ

/-- Move the root with the same terminal function and outer graph.
All endpoints can be read in addition to the exterior counts. -/
theorem ExteriorBudget.move (p : ExteriorBudget w L Y a h ρ)
    {ρ' : ℝ} (p' : ExteriorBudget w L Y b h ρ') (q : TwoEnds S o m' M γ J L D X Y)
    (O : S → Counts (bonds S) → ℝ) (ht : ∀ y, Observes (outsideCut S o M) (O y))
    (hZ : 0 ≤ Z) (hb : ∀ y n, |O y n| ≤ Z) :
    |terminalObserve (spinGraph S) L Y a (fun y => h y.val) O -
      terminalObserve (spinGraph S) L Y b (fun y => h y.val) O| ≤ Z * (ρ + ρ') := by
  obtain ⟨_,_,_,ha,ua,ca⟩ := p
  obtain ⟨_,_,_,hb',ub,cb⟩ := p'
  have ea := (ha.exterior ua q O ht hZ hb).trans (mul_le_mul_of_nonneg_left ca hZ)
  have eb := (hb'.exterior ub q O ht hZ hb).trans (mul_le_mul_of_nonneg_left cb hZ)
  rw [abs_sub_comm] at eb
  rw [mul_add]
  exact (abs_sub_le _ _ _).trans (add_le_add ea eb)

end
end IsingLattice
