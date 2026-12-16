import Ising4D.formal.ControlledInsertion
import Ising4D.formal.TestedMarker

/-!
# Capped joint insertion between two separated tests

The raw-marker moment appears exactly once in the bound. The cut and
the two annuli have different purposes. A bypass crosses from the
local detector at l to the band at r. The tested switch spans the
inner section m and outer section M.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent CurrentSwitch Finset
open scoped Classical

variable {β γ B C F H δ : ℝ} {o : Site} {h f : Site → ℝ} {R r l m M : ℕ}

/-- Bounds for capping, missed true visits and spurious visits,
respectively. U bounds the moment of order p+1. -/
def capCharge (B C F A U T : ℝ) (p l M r : ℕ) : ℝ :=
  U / T^p + A * (hitExitFactor B C * crossingLog M / (M : ℝ)^2) * F +
    T * (F * gapError B C l r)

/-- Quantitative finite (markercap) at any integer moment order p+1.
There is no division by the total mass of the depleted current. -/
theorem TerminalControl.marker_deviation (t : TerminalControl γ o R h f H F δ)
    (g : GapScale β B C l r) (hM : CrossingReady β B M)
    (hγ : 0 ≤ γ) (hγβ : γ ≤ β) (hR : M ≤ R)
    (S : Finset Site) (D : bonds S → ℝ) (X : Set S)
    (hd : ∀ e, 0 ≤ D e) (hub : ∀ e, D e ≤ γ)
    (a : S) (ha : radiusAt S o a ≤ l) (ha' : 4 * radiusAt S o a ≤ M)
    (P : Finset S) (w : S → ℝ) (hw : ∀ z ∈ P, 0 ≤ w z)
    (hl : ∀ z ∈ P, r ≤ radiusAt S o z) (hr : ∀ z ∈ P, 4 * radiusAt S o z ≤ M)
    {A U : ℝ} (hA : ∑ z ∈ P, w z ≤ A) (T : ℝ) (hT : 0 < T) (p : ℕ)
    (hmom : markerMoment (spinGraph S) D X a (fun y => h y.val) P w (p+1) ≤ U) :
    markerDeviation (spinGraph S) D X a (fun y => h y.val) (radiusAt S o) l M P w T ≤
      capCharge B C (F+δ) A U T p l M r := by
  let E := hitExitFactor B C * crossingLog M / (M : ℝ)^2
  have he : 0 ≤ E := by
    have hw' := windowFactor_nonneg g.tail_nonneg
    have hm' := zero_le_one.trans hM.log_one
    unfold E hitExitFactor
    positivity
  have hv (e) := (hub e).trans hγβ
  have hx (z : S) (hz : z ∈ P) :
      singleHit (spinGraph S) D (exitRegion S o M) a z ≤ E := by
    have h' := exitbox_rate g.top_nonneg g.tail_nonneg g.ir_nonneg g.infrared hM
      S D hd hv o a z ha' (hr z hz)
    exact h'.1.trans h'.2
  have hrow (z : S) (hz : z ∈ P) :=
    t.finite_le hγ S D hd hub ∅ z (by have := hr z hz; omega)
  have hroot := t.finite_le hγ S D hd hub X a (by omega)
  have hF := add_nonneg (t.base_nonneg hγ) t.delta_nonneg
  apply (markerDeviation_le (spinGraph S) D X a (fun y => h y.val)
    (radiusAt S o) l M r P w T p hd (radiusAt_height S o) ha g.lt.le hl
    (fun y => t.nonneg _) hw hT he hx (g.bypass_rate S o D hd hv a) hrow).trans
  exact add_le_add (add_le_add (div_le_div_of_nonneg_right hmom (pow_pos hT _).le)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA he) hF))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hroot g.error_nonneg) hT.le)

/-- One insertion with a capped local marker and two restored arms.
For Ψ independent of the interior data this also gives a comparison
of exterior marginals. The full statement allows any bounded joint
function of both restrictions and of the realized site.

The same theorem applies with J = L = D when no arm is to be changed.
Earlier independent supplements may be fixed during this operation. -/
theorem TerminalControl.capped_band (t : TerminalControl γ o R h f H F δ)
    (g : GapScale β B C m M) (g' : GapScale β B C l r)
    (hγ : 0 ≤ γ) (hγβ : γ ≤ β) (hR : M ≤ R)
    (S : Finset Site) (J L D K : bonds S → ℝ) (X Y : Set S)
    (q : ArmGraphs S o m M J L D K X Y) (hub : ∀ e, K e ≤ γ)
    (I O : bonds S → Prop) (hi : ∀ e, I e → radiusAt S o ((spinGraph S).left e) ≤ m)
    (ho : ∀ e, O e → M < radiusAt S o ((spinGraph S).left e))
    (a : S) (ha : radiusAt S o a ≤ m) (hml : m ≤ l)
    (P : Finset S) (w : S → ℝ) (hw : ∀ z ∈ P, 0 ≤ w z)
    (hl : ∀ z ∈ P, r ≤ radiusAt S o z) (hr : ∀ z ∈ P, 4 * radiusAt S o z ≤ M)
    {A Q U : ℝ} (hA : ∑ z ∈ P, w z ≤ A)
    (hQ : ∑ z ∈ P, w z * G γ (z.val - a.val) ≤ Q)
    (T : ℝ) (hT : 0 < T) (p : ℕ)
    (hmom : markerMoment (spinGraph S) D (X ∪ Y) a (fun y => h y.val) P w (p+1) ≤ U)
    (Ψ : S → Counts (bonds S) → Counts (bonds S) → ℝ)
    (ht : ∀ y, PairObserves I O (Ψ y))
    {Z : ℝ} (hZ : 0 ≤ Z) (hb : ∀ y n k, |Ψ y n k| ≤ Z) :
    |testedMarker (spinGraph S) D (X ∪ Y) a (fun y => h y.val)
        (radiusAt S o) l M P w T (fun y n => Ψ y n n) -
      ∑ z ∈ P, w z * splitVisit (spinGraph S) J L X Y a z
        (fun y => h y.val) (fun y _ => Ψ y)| ≤
      Z * (capCharge B C (F+δ) A U T p l M r +
        4 * bandCharge B C (F+δ) (nearCharge C H M) A Q m M r) := by
  have hgap := g.gap
  have hgap' := g'.gap
  have hd (e) := ((q.inner e).trans (q.bound_inner e)).trans (hub e)
  have he := t.marker_deviation g' g.large hγ hγβ hR S D (X ∪ Y) q.nonneg hd a
    (ha.trans hml) (by omega) P w hw hl hr hA T hT p hmom
  have hcap := testedMarker_error (spinGraph S) D (X ∪ Y) a (fun y => h y.val)
    (radiusAt S o) l M P w T (fun y n => Ψ y n n) q.nonneg (fun _ => t.nonneg _) hw hT.le
    (fun y n => hb y n n)
  have hins := t.controlled_band g hγ hγβ hR S J L D K X Y q hub I O hi ho a (by omega)
    P w hw (by omega) hl hr hA hQ (fun _ => Ψ) (fun _ _ => ht) hZ (fun _ _ => hb)
  apply (abs_sub_le _ _ _).trans
  apply (add_le_add (hcap.trans (mul_le_mul_of_nonneg_left he hZ)) hins).trans_eq
  ring

end
end IsingLattice
