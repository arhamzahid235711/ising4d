import Ising4D.formal.Detnear
import Ising4D.formal.DetourControl

/-!
# Universal path constants in the two-cut comparison

For a common homogeneous spin ceiling, the detour cost in any two
windows is bounded uniformly up to that ceiling. The additional
geometric requirement is the explicit numerical inequality comparing
the two path profiles with the allocated error t.
-/

namespace IsingLattice.FreeEndpoint

noncomputable section

open IsingCurrent Detector Trail Finset Filter
open scoped Classical

variable {β θ A B I c K ε δ t R : ℝ} {W : Windows}

theorem cut_inner (C : Cut) : C.m < C.M :=
  C.ml.trans_le (C.lu.trans (C.uv.trans C.vM))

def pathCost (K : ℝ) (W : Windows) : ℝ :=
  K * (pathProfile W.C.M W.C.R + pathProfile W.D.M W.D.R)

theorem detour_of_profiles (hβ : 0 ≤ β) (hθ : β ≤ θ) (hs : Summable (G β))
    (h₁ : PathScales θ B I K W.C.M W.C.R)
    (h₂ : PathScales θ B I K W.D.M W.D.R)
    (ht : pathCost K W ≤ t) (x : Site) (hx : maxRadius x ≤ W.n) :
    DetourAt β t W x := by
  apply Eventually.of_forall
  rintro S a rfl
  have ha : radiusAt S 0 a ≤ W.C.M := by
    simpa only [radiusAt,sub_zero] using hx.trans (W.inner.trans (cut_inner W.C).le)
  have hb := ha.trans (W.C.MR.trans
    (W.n₂.trans (W.middle.le.trans (cut_inner W.D).le)))
  have he : spinRadius S = radiusAt S 0 := by funext v; simp [radiusAt,spinRadius]
  have hw : 0 ≤ (chi β)⁻¹ := inv_nonneg.mpr (chi_pos hβ hs).le
  have hr (z : S) :=
    chi_row_le hβ hs S (fun _ => β) (fun _ => hβ) (fun _ => le_rfl) ∅ z
  rw [he]
  apply (detour_le_misses (spinGraph S) (radiusAt S 0) (fun _ => β)
    (chi β)⁻¹ a _ _ (fun _ => hβ) hw).trans
  have h := add_le_add
    (h₁.one W.C.MR S 0 (fun _ => β) (fun _ => hβ) (fun _ => hθ) a ha ∅
      (fun _ => (chi β)⁻¹) (fun _ => hw) (fun z _ => hr z))
    (h₂.one W.D.MR S 0 (fun _ => β) (fun _ => hβ) (fun _ => hθ) a hb ∅
      (fun _ => (chi β)⁻¹) (fun _ => hw) (fun z _ => hr z))
  rw [one_mul,one_mul,← mul_add] at h
  exact h.trans ht

/-- A single constant bounds the cost on all temperatures, roots and
windows, also when either upper radius is smaller than the asymptotic
threshold. -/
theorem uniform_detour (h : SharpEnvelope θ A B c) (hI : 0 ≤ I)
    (hIR : InfraredMajorant θ I) :
    ∃ K : ℝ, 0 < K ∧ ∀ β : ℝ, 0 ≤ β → β ≤ θ → Summable (G β) →
      ∀ (W : Windows) (t : ℝ), pathCost K W ≤ t →
      ∀ x, maxRadius x ≤ W.n → DetourAt β t W x := by
  obtain ⟨K,hK,hsc⟩ := uniform_pathScales h hI hIR
  have h' (C : Cut) := hsc C.M C.R
    (lt_of_le_of_lt (Nat.zero_le _) (cut_inner C)) C.MR
  exact ⟨K,hK,fun _ hβ hθ hs W _ => detour_of_profiles hβ hθ hs (h' W.C) (h' W.D)⟩

/-- The remaining inputs to the clipped-coordinate comparison. The
quantified K is fixed by the common ceiling before β and the radii. -/
theorem uniform_cutData (h : SharpEnvelope θ A B c) (hI : 0 ≤ I)
    (hIR : InfraredMajorant θ I) :
    ∃ K : ℝ, 0 < K ∧ ∀ β : ℝ, 0 ≤ β → β ≤ θ → Summable (G β) →
      ∀ (W : Windows) (P J ε δ t R : ℝ) (i : Fin 4) (a b : Site),
      0 ≤ P → 0 ≤ J → InfraredMajorant β J → Costs β P J ε δ t W →
      pathCost K W ≤ t → ε ≤ 1 → 1 ≤ W.n →
      maxRadius a ≤ W.n → maxRadius b ≤ W.n → a i = b i →
      (∀ x, maxRadius x ≤ W.n → ProductsAt β δ W x) →
      (∀ e, l1 e = 1 → qR β e W.s ≤ (1+ε/2) * q β) →
      MarkedAt β a b (Endpoint.clipSquare i R) (ε/4) (ε^2/2) → CutData β ε i R := by
  obtain ⟨K,hK,hdet⟩ := uniform_detour h hI hIR
  refine ⟨K,hK,?_⟩
  intro β hβ hθ hs W P J ε δ t R i a b hP hJ hIR' hcost ht hε hn ha hb hab hp hq hm
  exact ⟨W,P,J,δ,t,a,b,hP,hJ,hIR',hcost,hε,hn,ha,hb,hab,hp,hdet β hβ hθ hs W t ht,hq,hm⟩

end
end IsingLattice.FreeEndpoint
