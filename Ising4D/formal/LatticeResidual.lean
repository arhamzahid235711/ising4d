import Ising4D.formal.BandBudget

/-!
# A residual estimate on the actual finite lattice graph

At stage i the admissible endpoints consist of the chosen terminal
and point terminals in bands i and later. Each row is still divided
by its infinite-volume denominator at the reference centre o.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent CurrentSwitch Finset Real
open scoped Classical

variable {S : Finset Site}

/-- Ordinary or tilted h, or any other h having the required budgets,
together with all deterministic mark terminals still needed. -/
def laterRules (γ : ℝ) (o : Site) (h : Site → ℝ) (b : ℕ → MarkerBand S) (k i : ℕ) :
    Set (Site → ℝ) :=
  {v | v = h ∨ ∃ j, i ≤ j ∧ j < k ∧ ∃ z ∈ (b j).sites, v = fixedWeight γ o z.val}

theorem laterRules_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (o : Site) (h : Site → ℝ)
    (b : ℕ → MarkerBand S) (k i : ℕ) (hh : ∀ y, 0 ≤ h y)
    (v : Site → ℝ) (hv : v ∈ laterRules γ o h b k i) (y : Site) : 0 ≤ v y := by
  obtain rfl | ⟨_,_,_,z,_,rfl⟩ := hv
  · exact hh _
  · exact fixedWeight_nonneg hγ o z.val y

/-- Probability routing uses w_z Gγ(z-o). The fallback h only occurs
at sites carrying zero routing probability. -/
def latticeLanding (γ : ℝ) (o : Site) (h : Site → ℝ) (b : ℕ → MarkerBand S) (k : ℕ)
    (hw : ∀ i < k, (b i).Positive)
    (hp : ∀ i < k, ∀ z ∈ (b i).sites, 0 < G γ (z.val-o))
    (hn : ∀ i < k, ∑ z ∈ (b i).sites, (b i).weight z * G γ (z.val-o) = 1) :
    LandingPlan S (Site → ℝ) b k where
  W v y := v y.val
  u z := G γ (z.val-o)
  admissible := laterRules γ o h b k
  next i z := if z ∈ (b i).sites then fixedWeight γ o z.val else h
  positive := hw
  u_nonneg i hi z hz := (hp i hi z hz).le
  normalized := hn
  nested i _ := by
    rintro v (hv | ⟨j,hi,hj,w,hw',hv⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨j,(Nat.le_succ i).trans hi,hj,w,hw',hv⟩
  landing i hi z := by
    split
    next hz => exact Or.inr ⟨i,le_rfl,hi,z,hz,rfl⟩
    · exact Or.inl rfl
  point i hi z hz y := by
    rw [if_pos hz]
    by_cases he : y = z
    · subst y
      simp [fixedWeight, mul_inv_cancel₀ (hp i hi z hz).ne']
    · have hv : y.val ≠ z.val := mt Subtype.ext he
      simp [fixedWeight,he,hv]

/-- Conditional only on finite row errors, homogeneous spin conditions
and the explicit charges and moment inputs in BandBudget. In particular
no recurrence or insertion comparison is assumed. -/
theorem lattice_residual {β γ B C T α η ε : ℝ}
    (hγ : 0 ≤ γ) (hγβ : γ ≤ β) (o : Site) (a : S) (h : Site → ℝ)
    (hh : ∀ y, 0 ≤ h y) (b : ℕ → MarkerBand S) (k : ℕ)
    (hT : 0 < T) (hα : 0 ≤ α) (hα' : α ≤ 1) (hc : α*T ≤ 1)
    (he : 0 ≤ ε) (hη : 0 ≤ η)
    (hw : ∀ i < k, (b i).Positive)
    (hp : ∀ i < k, ∀ z ∈ (b i).sites, 0 < G γ (z.val-o))
    (hn : ∀ i < k, ∑ z ∈ (b i).sites, (b i).weight z * G γ (z.val-o) = 1)
    (horder : ∀ i < k, ∀ j < i, (b j).outer ≤ (b i).inner)
    (hv : ∀ i ≤ k, ∀ v ∈ laterRules γ o h b k i,
      |terminalRow (spinGraph S) (fun _ => γ) ∅ a (fun y => v y.val) - 1| ≤ η)
    (ht : ∀ i < k, ∀ v ∈ laterRules γ o h b k (i+1), ∀ z ∈ (b i).sites,
      |terminalRow (spinGraph S) (fun _ => γ) ∅ z (fun y => v y.val) - 1| ≤ η)
    (hu : ∀ i < k, ∀ v ∈ laterRules γ o h b k (i+1),
      ∃ u : BandBudget S o a β γ B C T (fun _ => γ) ∅ (b i) v, u.charge ≤ ε) :
    (∀ i ≤ k, ∀ v ∈ laterRules γ o h b k i,
      |prefixMass (spinGraph S) (fun _ => γ) ∅ a (fun y => v y.val)
          (radiusAt S o) b T α i - (1-α)^i| ≤
        (i:ℝ)^2 * α * (ε + (η*(1+η) + η)) + η) ∧
    prefixMass (spinGraph S) (fun _ => γ) ∅ a (fun y => h y.val) (radiusAt S o) b T α k ≤
      exp (-(k:ℝ)*α) + (k:ℝ)^2 * α * (ε + (η*(1+η) + η)) + η := by
  let s := latticeLanding γ o h b k hw hp hn
  have hs (i : ℕ) (hi : i < k) (v : Site → ℝ) (hvi : v ∈ s.admissible (i+1)) :
      |prefixLoad (spinGraph S) (fun _ => γ) ∅ a (s.W v) (radiusAt S o) b T α i (fun _ _ => 1) -
        splitPrefix (spinGraph S) (fun _ => γ) a (s.W v) (radiusAt S o) b T α i| ≤ ε := by
    obtain ⟨u,hle⟩ := hu i hi v hvi
    exact (prefix_insert b i u hγ hγβ hT hα hc (fun _ => hγ) (fun _ => le_rfl)
      (fun j hj => hw j (hj.trans hi)) (horder i hi)).trans hle
  have hr := s.finite_remainder (spinGraph S) (fun _ => γ) a (radiusAt S o)
    (fun _ => hγ) hT.le hα hα' hc he hη
    (fun i _ v hvi y => laterRules_nonneg hγ o h b k i hh v hvi y.val) hv ht hs
  exact ⟨hr.1, hr.2 h (Or.inl rfl)⟩

end
end IsingLattice
