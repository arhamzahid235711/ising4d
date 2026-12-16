import Ising4D.formal.PriceExtend
import Ising4D.formal.Detnear

/-!
# Uniform quantitative local disconnection on reduced lattice graphs

The same profile bounds both exceptions in the sandwich. Only shifted
upper row bounds on the homogeneous model are required of the terminal
rules. Existing deleted labels are masked in both rows, with the full
normalisations unchanged.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent Price ConnectedHit Ordered Trail Finset
open scoped Classical

variable {θ γ A B I c K F H : ℝ} {l d s : ℕ}

theorem detourError_rate (h₁ : PathScales θ B I K l d) (h₂ : PathScales θ B I K d s)
    (hl : l ≤ d) (hd : d ≤ s)
    (S : Finset Site) (o : Site) (j : bonds S → ℝ)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ θ)
    (a b : S) (ha : radiusAt S o a ≤ l) (hb : radiusAt S o b ≤ d)
    (X Y : Set S) (h k : S → ℝ) (hh : ∀ x, 0 ≤ h x) (hk : ∀ y, 0 ≤ k y)
    (hF : ∀ z, radiusAt S o z ≤ 2*d → terminalRow (spinGraph S) j ∅ z h ≤ F)
    (hH : ∀ z, radiusAt S o z ≤ 2*s → terminalRow (spinGraph S) j ∅ z k ≤ H) :
    detourError (spinGraph S) j a b (terminalWeight h X a) (terminalWeight k Y b)
      (radiusAt S o) l d s ≤ F * H * (K * (pathProfile l d + pathProfile d s)) := by
  rw [mul_add K]
  refine detourError_le _ _ _ _ _ _ _ _ _ _ hj (terminalWeight_nonneg hh _ _)
    (terminalWeight_nonneg hk _ _) ?_ ?_ ?_ ?_
  · have he := (terminalRow_mono (spinGraph S) j j ∅ X a h hj le_rfl
      (Set.empty_subset X) hh).trans (hF a (by omega))
    simpa only [terminalRow_eq_sum,amount,row,remaining_empty] using he
  · have he := (terminalRow_mono (spinGraph S) j j ∅ Y b k hj le_rfl
      (Set.empty_subset Y) hk).trans (hH b (by omega))
    simpa only [terminalRow_eq_sum,amount,row,remaining_empty] using he
  · exact h₁.supplement hl S o j hj hub a ha X h hh hF
  · simpa only [missMass,terminalObserve_eq_sum,oneFailure] using
      h₂.one hd S o j hj hub b hb Y k hk hH

/-- All radii are integer. The protected test is local disconnection
at p ≤ l. Only the error on the other side needs scale separation. -/
theorem uniform_sandwich (h : SharpEnvelope θ A B c) (hI : 0 ≤ I)
    (hIR : InfraredMajorant θ I) :
    ∃ K : ℝ, 0 < K ∧ ∀ p l d s : ℕ, 0 < l → p ≤ l → l ≤ d → d ≤ s →
      ∀ γ : ℝ, 0 ≤ γ → γ ≤ θ → ∀ (S : Finset Site) (o : Site) (j : bonds S → ℝ),
      (∀ e, 0 ≤ j e) → (∀ e, j e ≤ γ) →
      ∀ a b : S, radiusAt S o a ≤ p → radiusAt S o b ≤ d →
      ∀ (X Y : Set S) (f g : Site → ℝ) (F H : ℝ),
      RowBound γ o d f F → RowBound γ o s g H →
      let h := terminalWeight (fun x : S => f x.val) X a
      let k := terminalWeight (fun y : S => g y.val) Y b
      let r := radiusAt S o
      let j₀ := cutRow (spinGraph S) j a b h k {z | r z ≤ l}
      localJ (spinGraph S) j a b h k r s ≤
        j₀ + F * H * (K * (pathProfile l d + pathProfile d s)) ∧
      j₀ ≤ localJ (spinGraph S) j a b h k r p := by
  obtain ⟨K,hK,hsc⟩ := uniform_pathScales h hI hIR
  refine ⟨K,hK,?_⟩
  intro p l d s hl hp hd hs γ hγ hθ S o j hj hub a b ha hb X Y f g F H hf hg
  have hh := terminalWeight_nonneg (h := fun x : S => f x.val) (fun _ => hf.1 _) X a
  have hk := terminalWeight_nonneg (h := fun y : S => g y.val) (fun _ => hg.1 _) Y b
  have he := detourError_rate (hsc l d hl hd) (hsc d s (hl.trans_le hd) hs) hd hs
    S o j hj (fun e => (hub e).trans hθ) a b (ha.trans hp) hb X Y
    (fun x => f x.val) (fun y => g y.val) (fun _ => hf.1 _) (fun _ => hg.1 _)
    (hf.finite hγ S j hj hub) (hg.finite hγ S j hj hub)
  exact ⟨(sandwich_lower (spinGraph S) j a b _ _ (radiusAt S o) l d s
      (ha.trans (hp.trans hd)) hs hj hh hk).trans (add_le_add le_rfl he),
    sandwich_upper (spinGraph S) j a b _ _ (radiusAt S o) p l ha hp hj hh hk⟩

end
end IsingLattice
