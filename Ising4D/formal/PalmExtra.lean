import Ising4D.formal.PalmMiss

/-!
# False outer detections are neutral crossings

The chosen crossing path is in the uncoloured sum. Keeping its
endpoints while extracting the middle segment guarantees that the
whole local component is disjoint from *both* source components.
There is no change of measure by conditioning on a depleted domain.
-/

namespace IsingLattice.Cylinder

open IsingCurrent CurrentSwitch Finset Filter
open scoped Classical Topology
noncomputable section

variable {β δ : ℝ} {l N : ℕ} {D S : Finset Site}

open IsingCurrent.Detector
variable {θ B I : ℝ} {m M : ℕ} {R : Finset Site}

theorem extra_annulus_count {E V : Type*} [Fintype V]
    (G : Bonds E V) (d : V → ℕ) (hd : Height G d) (hg : 32*m ≤ M)
    (a x y : V) (n k : Counts E) (q z : V)
    (hq : d q ≤ m) (hz : M ≤ d z) (hp : Joined G (n+k) q z)
    (ha : ¬ Joined G (n+k) a z) :
    1 ≤ neutralCount G (belt G d m M)
      (MeetsBoth (heightLevel d (2*m)) (heightLevel d (M/2))) a x a y n k := by
  obtain ⟨v,hv,pv⟩ := hit_upper G d hd (n+k) _ q z (M/2) (by omega) (by omega) hp
  obtain ⟨u,hu,pu⟩ := hit_lower G d hd (n+k) _ v q (2*m) (by omega) (by omega) pv.symm
  let J := belt G d m M
  let Q := MeetsBoth (heightLevel d (2*m)) (heightLevel d (M/2))
  let T := localCluster G (n+k) J u
  have hs : Q T := by
    refine ⟨⟨u,by simp [heightLevel,hu],Joins.refl _ _ _ _⟩,
      ⟨v,by simp [heightLevel,hv],pu.symm.relax ?_⟩⟩
    intro e he
    unfold J belt below above at he
    unfold above below
    omega
  have hj : Joined G (n+k) u z :=
    ((pu.symm.relax (fun _ h => h.elim)).trans (pv.symm.relax (fun _ h => h.elim))).trans hp
  have hoff (b : V) (w : Counts E) (hw : w ≤ n+k) : OffSource G a b T w := by
    refine Or.inr ?_
    rintro ⟨p,hp',hjoin⟩
    have hu' : Joined G (n+k) p u := (Joins.symm hp').relax fun _ h => h.elim
    exact ha (((hjoin.mono hw).trans hu').trans hj)
  have hn (P : Set V) (_ : P ∈ univ) :
      0 ≤ if Q P then neutralIndicator G J a x a y P n k else 0 := by
    unfold neutralIndicator onTotal
    split_ifs <;> simp
  apply le_trans _ (single_le_sum hn (mem_univ T))
  have ht : LocalComponent G J (n+k) T := ⟨u,rfl⟩
  simp [hs,neutralIndicator,hoff x n le_self_add,hoff y k le_add_self,onTotal,ht]

theorem padded_extra_le (g : GapScale θ B I m M) (hβ : 0 ≤ β) (ht : β ≤ θ)
    (hS : R ⊆ S) (hC : box m ⊆ S) (hr : ∀ z ∈ R, M ≤ maxRadius z)
    (a x y : S) (ha : a.val = 0) :
    (padded β (pair 0 x.val) (pair 0 y.val) S).real (globalExtra (box m) R) ≤
    correlation (spinGraph S) (fun _ => β) (pair a x) *
      correlation (spinGraph S) (fun _ => β) (pair a y) * gapError B I m M := by
  rw [← ha,padded_event_spin hβ]
  apply le_trans _ (neutral_rate g.top_nonneg g.tail_nonneg g.ir_nonneg g.infrared
    m M g.small g.large g.gap S (fun _ => β) (fun _ => β)
    (fun _ => hβ) (fun _ => ht) (fun _ => hβ) (fun _ => ht) (fun _ _ => rfl) a x a y)
  refine pairW_mono _ _ _ _ _ (fun _ => hβ) (fun _ => hβ)
    (eventTest_bound _) (neutralCount_bound _ _ _ _ _ _ _) fun n k _ _ => ?_
  unfold eventTest
  split
  · rename_i h
    obtain ⟨q,z,hq,hz,hp,hb⟩ := globalExtra_padded hS hC a ha n k h
    exact extra_annulus_count _ _ (spinRadius_height S) g.gap a x y n k q z hq (hr z.val hz) hp hb
  · exact neutralCount_nonneg _ _ _ _ _ _ _ _ _

theorem finiteExtra_le (g : GapScale θ B I m M) (hβ : 0 ≤ β) (hs : Summable (G β))
    (ht : β ≤ θ) (hS : R ⊆ S) (hC : box m ⊆ S) (hr : ∀ z ∈ R, M ≤ maxRadius z)
    (a : S) (ha : a.val = 0) :
    finitePairEvent β S (globalExtra (box m) R) ≤ gapError B I m M := by
  let t := terminalRow (spinGraph S) (fun _ => β) ∅ a (fun _ => (chi β)⁻¹)
  have hp := inv_nonneg.mpr (chi_pos hβ hs).le
  have hn : 0 ≤ t := terminalRow_nonneg _ _ _ _ _ (fun _ => hβ) (fun _ => hp)
  have ht' : t ≤ 1 := terminal_full_le hβ hs S a
  have hm : t * t ≤ 1 := (mul_le_mul ht' ht' hn zero_le_one).trans_eq (one_mul _)
  apply le_trans _ ((mul_le_mul_of_nonneg_right hm g.error_nonneg).trans_eq (one_mul _))
  unfold t finitePairEvent
  rw [terminalRow_eq_sum,sum_mul,sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun y _ => ?_
  apply le_trans (mul_le_mul_of_nonneg_left
    (padded_extra_le g hβ ht hS hC hr a x y ha) (mul_self_nonneg _))
  simp [terminalWeight]
  exact le_of_eq (by ring)

theorem GapScale_extra (g : GapScale θ B I m M) (hβ : 0 ≤ β) (hs : Summable (G β))
    (ht : β ≤ θ) (hr : ∀ z ∈ R, M ≤ maxRadius z) :
    (starCurrent β 0).prod (starCurrent β 0) (globalExtra (box m) R) ≤
      ENNReal.ofReal (gapError B I m M) := by
  refine pairEvent_le hβ hs (reads_globalExtra _ _) (globalExtra_measurable _ _) ?_
  filter_upwards [eventually_site 0,eventually_ge_atTop R,eventually_ge_atTop (box m)]
    with S h₀ hS hC
  exact finiteExtra_le g hβ hs ht hS hC hr ⟨0,h₀⟩ rfl


end
end IsingLattice.Cylinder
