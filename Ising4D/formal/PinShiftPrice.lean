import Ising4D.formal.PinRemoval
import Ising4D.formal.PinTranslation

/-!
# From the centred comparison to every admissible mark

At fixed temperature and fixed poles the admissibility cutoff leaves
only finitely many possible marks. Thus a common finite-domain lower
threshold exists for all translated estimates. The relative and
absolute costs both stay in full lattice units.
-/

namespace IsingLattice.Charges
noncomputable section
open Filter Finset Real Narrow PalmEstimate IsingCurrent Price Ordered
open scoped Classical Topology

variable {β ξ E L : ℝ} {R N p d r l : ℕ} {c y : Site}

def CentredDeficit (β ξ E L : ℝ) (R N p d r l : ℕ) : Prop :=
  ∀ᶠ S : Finset Site in atTop, ∀ z a b : S, z.val = 0 →
    eligible β ξ R N a.val → eligible β ξ R N b.val → p ≤ maxRadius (a.val-b.val) →
    integral (pinVisit β z a) (fun P => pinLocal β z b d r P - pinGlobal β z b P) ≤
      L * dualTail β a.val b.val l + E

theorem CentredDeficit.transfer (h : CentredDeficit β ξ E L R N p d r l)
    (hβ : 0 ≤ β) (hs : Summable (G β)) (hL : 0 ≤ L)
    (hp : p ≤ maxRadius (c-y)) :
    PinRemainderAt β ξ E (4*L) c y R N d r l := by
  have he := (eventually_all_finset (box (maxRadius c + N))).mpr fun v _ =>
    (shiftCluster_tendsto (-v)).eventually h
  intro u hu
  filter_upwards [he] with S hS a b ha hb z hz
  subst c
  subst y
  let i := (spinShiftInclusion S (-z.val)).vertices
  have hv := hS z.val hz.in_box (i z) (i a) (i b) (add_neg_cancel _)
    hz.1 hz.2 (by
      change p ≤ maxRadius (a.val + -z.val - (b.val + -z.val))
      rwa [add_sub_add_right_eq_sub])
  have hw : poleWeight β (i a).val (i b).val (i z).val = poleWeight β a.val b.val z.val := by
    change G β (z.val + -z.val - (a.val + -z.val)) *
      G β (z.val + -z.val - (b.val + -z.val)) = _
    rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
    rfl
  have hn := pole_nonneg hβ a.val b.val z.val
  rw [← pinDeficit_shift hβ z a b d r (-z.val)]
  change pinDeficit β (i z) (i a) (i b) d r ≤ _
  rw [pinDeficit,hw]
  refine (mul_le_mul_of_nonneg_left hv hn).trans ?_
  have hq := mul_le_mul_of_nonneg_left (dualTail_charge hβ hs a.val b.val z.val l) hL
  change poleWeight β a.val b.val z.val *
      (L * dualTail β (a.val-z.val) (b.val-z.val) l + E) ≤ _
  linarith only [hq,mul_nonneg hu.le hn]

end
end IsingLattice.Charges
