import Ising4D.formal.InnerSeries
import Ising4D.formal.AmbientLimit

/-!
# Supplying finite row estimates by ambient control

The infinite-volume inputs are the point-terminal ratios at the
starting point and the bounds already used for terminal control
at each band. A single tolerance handles all finite rows, with
the free volume chosen last.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent CurrentSwitch Finset Real Filter
open scoped Classical

/-- Point ratios at the starting point and quantitative charges on
the undiluted graph. No finite row approximation enters here. -/
structure AmbientProfile {S : Finset Site} {o : Site} {m M : ℕ} {β γ B C : ℝ}
    (w : AnnularSeries S o m M β γ B C) (a : S) (h : Site → ℝ) (η ε : ℝ) : Prop where
  nonempty : 0 < w.k
  nonneg : ∀ y, 0 ≤ h y
  row_error : 0 ≤ η
  price_nonneg : 0 ≤ ε
  point : ∀ i < w.k, ∀ z ∈ (w.b i).sites,
    |G γ (z.val-a.val) / G γ (z.val-o) - 1| ≤ η
  priced : ∀ i < w.k, ∀ v ∈ laterRules γ o h w.b w.k (i+1),
    ∃ u : BandBudget S o a β γ B C w.T (fun _ => γ) ∅ (w.b i) v,
      u.charge ≤ ε ∧ |u.f o - 1| + u.δ ≤ η

variable {S : Finset Site} {o : Site} {m M : ℕ} {β γ B C η ε κ : ℝ}
variable {w : AnnularSeries S o m M β γ B C} {a : S} {h : Site → ℝ}

theorem AmbientProfile.mark_radius (p : AmbientProfile w a h η ε)
    (i : ℕ) (hi : i < w.k) (z : S) (hz : z ∈ (w.b i).sites) :
    radiusAt S o z ≤ w.r := by
  obtain ⟨u,_⟩ := p.priced i hi h (Or.inl rfl)
  apply le_trans _ (w.cuts.ends i hi)
  have := u.geometry.upper_bound z hz
  omega

theorem AmbientProfile.root_radius (p : AmbientProfile w a h η ε) :
    radiusAt S o a ≤ w.r := by
  obtain ⟨u,_⟩ := p.priced 0 p.nonempty h (Or.inl rfl)
  exact u.geometry.root.trans (u.geometry.tested.lt.le.trans (w.cuts.ends 0 p.nonempty))

theorem AmbientProfile.rule (p : AmbientProfile w a h η ε)
    {i : ℕ} (v : Site → ℝ) (hv : v ∈ laterRules γ o h w.b w.k i) :
    v = h ∨ ∃ z, maxRadius (z-o) ≤ w.r ∧ v = fixedWeight γ o z := by
  rcases hv with he | ⟨j,_,hj,z,hz,he⟩
  · exact Or.inl he
  · exact Or.inr ⟨z.val,p.mark_radius j hj z hz,he⟩

theorem AmbientProfile.controlled_row (p : AmbientProfile w a h η ε)
    (ht : RowTolerance S γ o w.r h κ) (i : ℕ) (hi : i < w.k)
    (v : Site → ℝ) (hv : v ∈ laterRules γ o h w.b w.k (i+1))
    (x : S) (hx : radiusAt S o x ≤ (w.b i).outer) :
    |terminalRow (spinGraph S) (fun _ => γ) ∅ x (fun y => v y.val) - 1| ≤ κ + η := by
  obtain ⟨u,_,he⟩ := p.priced i hi v hv
  have ht' := ht x (hx.trans (w.cuts.ends i hi)) v (p.rule v hv) _ (u.terminal.mass x.val hx)
  apply (abs_sub_le _ _ _).trans
  refine add_le_add ht' ?_
  rw [add_comm] at he
  exact (abs_sub_le _ _ _).trans ((add_le_add_right
    (u.terminal.variation x.val hx) _).trans he)

/-- Build every required finite row estimate, including deterministic
labels in the first band, where no earlier charge is available. -/
theorem AmbientProfile.full (p : AmbientProfile w a h η ε)
    (hk : 0 ≤ κ) (ht : RowTolerance S γ o w.r h κ) :
    FullProfile w a h (κ + η) ε := by
  refine ⟨p.nonneg,add_nonneg hk p.row_error,p.price_nonneg,?_,?_,?_⟩
  · intro i _ v hv
    rcases hv with rfl | ⟨j,_,hj,z,hz,rfl⟩
    · obtain ⟨u,_⟩ := p.priced 0 p.nonempty _ (Or.inl rfl)
      exact p.controlled_row ht 0 p.nonempty _ (Or.inl rfl) a
        (u.geometry.root.trans u.geometry.tested.lt.le)
    · have hs := ht a p.root_radius _ (Or.inr ⟨z.val,p.mark_radius j hj z hz,rfl⟩) _
        (fixedWeight_row γ o z.val a.val)
      exact (abs_sub_le _ _ _).trans (add_le_add hs (p.point j hj z hz))
  · intro i hi v hv z hz
    obtain ⟨u,_⟩ := p.priced i hi v hv
    apply p.controlled_row ht i hi v hv z
    have := u.geometry.upper_bound z hz
    omega
  · intro i hi v hv
    obtain ⟨u,hu,_⟩ := p.priced i hi v hv
    exact ⟨u,hu⟩

theorem AmbientProfile.short (p : AmbientProfile w a h η ε) (i : ℕ) (hi : i < w.k) :
    ∑ z ∈ (w.b i).sites, (w.b i).weight z * G γ (z.val-a.val) ≤ 1+η := by
  have hs : (∑ z ∈ (w.b i).sites, (w.b i).weight z * G γ (z.val-o)) * (1+η) = 1+η := by
    rw [w.normalized i hi,one_mul]
  apply le_trans _ hs.le
  rw [sum_mul]
  apply sum_le_sum
  intro z hz
  have hv := (abs_le.mp (p.point i hi z hz)).2
  rw [mul_assoc,mul_comm (G γ (z.val-o))]
  apply mul_le_mul_of_nonneg_left _ (w.positive i hi z hz)
  exact (div_le_iff₀ (w.spin i hi z hz)).mp (by linarith only [hv])

theorem AmbientProfile.shortCharge (p : AmbientProfile w a h η ε) :
    w.shortCharge a ≤ w.α * (w.k * (1+η)) := by
  unfold AnnularSeries.shortCharge
  apply mul_le_mul_of_nonneg_left _ w.rate
  apply le_trans _ (show (∑ _ ∈ range w.k, (1+η)) ≤ _ by simp [mul_add])
  exact sum_le_sum fun i hi => p.short i (mem_range.mp hi)

end
end IsingLattice
