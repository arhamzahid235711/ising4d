import Ising4D.formal.TrailRate
import Ising4D.formal.CutBridge

/-!
# Removing the path hypothesis from the two-cut reduction

Each missed connection in the middle of one detector is covered by
a single-colour failure to localise a connection to its inner box.
Only scalar inequalities for the chosen windows are needed.
-/

namespace IsingLattice.FreeEndpoint

noncomputable section

open IsingCurrent Detector Trail Finset Filter
open scoped Classical

theorem detour_le_misses {E V : Type*} [Fintype E] [Fintype V] [LinearOrder V]
    (G : Bonds E V) (r : V → ℕ) (J : E → ℝ) (w : ℝ) (a : V)
    (C D : Cut) (hJ : ∀ e, 0 ≤ J e) (hw : 0 ≤ w) :
    detourMass G r J w a C D ≤
      missMass G J ∅ a (fun _ => w) r C.M C.R +
        missMass G J ∅ a (fun _ => w) r D.M D.R := by
  have direct (K : Cut) (n : Counts E) (h : ¬Miss G n a r K.M K.R) :
      Direct G r K a n := fun z _ hu hp => by_contra fun hn => h ⟨z,hu,hp,hn⟩
  simp only [missMass, terminalObserve_eq_sum, terminalWeight, Set.mem_empty_iff_false,
    or_self, if_false, detourMass, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hw
  have aux := observe_cover_count G J (pair a x) ∅ zero_lt_one
    (fun n => ¬(Direct G r C a n ∧ Direct G r D a n))
    (fun n => Miss G n a r C.M C.R) (fun n => Miss G n a r D.M D.R)
    (fun _ => ∅) hJ (fun n _ h => by
      by_cases hC : Miss G n a r C.M C.R
      · exact Or.inl hC
      by_cases hD : Miss G n a r D.M D.R
      · exact Or.inr (Or.inl hD)
      exact False.elim (h ⟨direct C n hC,direct D n hD⟩))
  simpa only [sum_empty,zero_div,add_zero,detour,oneIf] using aux

/-- A common homogeneous ceiling θ can exceed the current temperature.
The hidden radii m₁ and m₂ need only separate the localising windows. -/
def PathWindows (θ B I t : ℝ) (W : Windows) : Prop :=
  ∃ m₁ m₂ : ℕ,
    GapScale θ B I W.C.M m₁ ∧ GapScale θ B I W.D.M m₂ ∧
    CrossingReady θ B W.C.R ∧ CrossingReady θ B W.D.R ∧
    16*m₁ ≤ W.C.R ∧ 16*m₂ ≤ W.D.R ∧
    localPathRate B I W.C.M m₁ W.C.R + localPathRate B I W.D.M m₂ W.D.R ≤ t

theorem detour_at {β θ B I t : ℝ} {W : Windows} (hβ : 0 ≤ β) (hθ : β ≤ θ)
    (hs : Summable (G β)) (hw : PathWindows θ B I t W)
    (x : Site) (hx : maxRadius x ≤ W.n) : DetourAt β t W x := by
  obtain ⟨m₁,m₂,g₁,g₂,h₁,h₂,r₁,r₂,ht⟩ := hw
  apply Eventually.of_forall
  rintro S a rfl
  have ha : 8*radiusAt S 0 a ≤ W.C.R := by
    simp only [radiusAt,sub_zero]
    have he := hx.trans (W.inner.trans
      (W.C.ml.le.trans (W.C.lu.trans (W.C.uv.trans W.C.vM))))
    have hm := g₁.lt
    omega
  have he : spinRadius S = radiusAt S 0 := by funext v; simp [radiusAt,spinRadius]
  rw [he]
  apply (detour_le_misses (spinGraph S) (radiusAt S 0) (fun _ => β)
    (chi β)⁻¹ a _ _ (fun _ => hβ) (inv_nonneg.mpr (chi_pos hβ hs).le)).trans
  exact (add_le_add (detnear_chi g₁ h₁ hβ hθ hs r₁ S 0 (fun _ => β)
      (fun _ => hβ) (fun _ => le_rfl) a ha ∅)
    (detnear_chi g₂ h₂ hβ hθ hs r₂ S 0 (fun _ => β)
      (fun _ => hβ) (fun _ => le_rfl) a (ha.trans W.nested) ∅)).trans ht

theorem cutData_of_paths {β θ B I ε δ t F H R : ℝ} {W : Windows}
    (hβ : 0 ≤ β) (hθ : β ≤ θ) (hs : Summable (G β))
    (hB : 0 ≤ B) (hI : 0 ≤ I) (hIR : InfraredMajorant β I)
    (hcost : Costs β B I ε δ t W) (hp : PathWindows θ F H t W)
    (i : Fin 4) (c d : Site) (hε : ε ≤ 1) (hn : 1 ≤ W.n)
    (hc : maxRadius c ≤ W.n) (hd : maxRadius d ≤ W.n) (hcd : c i = d i)
    (hmix : ∀ x, maxRadius x ≤ W.n → ProductsAt β δ W x)
    (hprice : ∀ e, l1 e = 1 → qR β e W.s ≤ (1+ε/2) * q β)
    (hmark : MarkedAt β c d (Endpoint.clipSquare i R) (ε/4) (ε^2/2)) :
    CutData β ε i R :=
  ⟨W,B,I,δ,t,c,d,hB,hI,hIR,hcost,hε,hn,hc,hd,hcd,hmix,detour_at hβ hθ hs hp,hprice,hmark⟩

end
end IsingLattice.FreeEndpoint
