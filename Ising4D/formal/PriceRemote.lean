import Ising4D.formal.PriceExchange
import Ising4D.formal.PartitionGap
import Ising4D.formal.HitExitRate

/-!
# Failure cost of the vacuum exchange with a distant source

A crossing can be paid for by a single hit or a neutral component.
In the second colour the two anchor labels coincide, so the estimate
does not require the crossing to avoid a designated vacuum component.
-/

namespace IsingLattice

noncomputable section

open Finset IsingCurrent CurrentSwitch Detector Price Ordered ConnectedHit
open scoped Classical

variable {E V : Type*} [Fintype V]

theorem source_annulus_count (G : Bonds E V) (d : V → ℕ) (m M : ℕ)
    (hd : Height G d) (hm : 1 ≤ m) (hg : 32*m ≤ M)
    (a x : V) (n k : Counts E)
    (hc : ¬Separated G (n+k) (fun z => d z ≤ m) (fun w => M ≤ d w))
    (ha : ¬ Touch G n (fun z => d z ≤ M) a) :
    1 ≤ neutralCount G (belt G d m M)
      (MeetsBoth (heightLevel d (2*m)) (heightLevel d (M/2))) a x a a n k := by
  obtain ⟨z,w,hz,hw,hp⟩ := annulus_segment G d m M hd hm hg (n+k) hc
  let I := belt G d m M
  let Q := MeetsBoth (heightLevel d (2*m)) (heightLevel d (M/2))
  let S := localCluster G (n+k) I z
  have hs : Q S := by
    refine ⟨⟨z, by simp [heightLevel,hz], Joins.refl _ _ _ _⟩,
      ⟨w, by simp [heightLevel,hw], hp.relax ?_⟩⟩
    intro e he
    unfold I belt below above at *
    omega
  have hn (T : Set V) (_ : T ∈ univ) :
      0 ≤ if Q T then neutralIndicator G I a x a a T n k else 0 := by
    unfold neutralIndicator onTotal
    split_ifs <;> simp
  have hclosed : ClosedFor G (n+k) I (fun u => d u ≤ M) := by
    intro e _ he
    unfold I belt above at he
    dsimp
    omega
  have hax : OffSource G a x S n := by
    refine Or.inr ?_
    rintro ⟨u,hu,hj⟩
    exact ha ⟨u,(hu _ hclosed).mp (show d z ≤ M by omega),hj⟩
  have haa : OffSource G a a S k := Or.inl rfl
  apply le_trans _ (single_le_sum hn (mem_univ S))
  have ht : LocalComponent G I (n+k) S := ⟨z,rfl⟩
  simp [hs,neutralIndicator,hax,haa,onTotal,ht]

variable {β B C : ℝ} {m M : ℕ}

/-- One terminal, with its unnormalised source factor. -/
theorem GapScale.source_crossing (g : GapScale β B C m M)
    (S : Finset Site) (j k : bonds S → ℝ)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β)
    (hk : ∀ e, 0 ≤ k e) (hvk : ∀ e, k e ≤ β)
    (hjk : ∀ e, ¬ belt (spinGraph S) (spinRadius S) m M e → j e = k e)
    (v x : S) :
    pairW (spinGraph S) j k (pair v x) 0 (onTotal (fun N =>
      ¬Separated (spinGraph S) N (fun y => spinRadius S y ≤ m) (fun z => M ≤ spinRadius S z))
      (fun _ _ => 1)) ≤
      correlation (spinGraph S) j (pair v x) * gapError B C m M +
        singleHit (spinGraph S) j {z | spinRadius S z ≤ M} v x := by
  let G := spinGraph S
  let r := spinRadius S
  let f := fun n => if Touch G n (fun z => r z ≤ M) v then (1 : ℝ) else 0
  let Q := MeetsBoth (heightLevel r (2*m)) (heightLevel r (M/2))
  let Z := neutralCount G (belt G r m M) Q v x v v
  have hb := neutralCount_bound G (belt G r m M) Q v x v v
  have hf (n) : |f n| ≤ 1 := by unfold f; split <;> simp
  have hn := neutral_rate g.top_nonneg g.tail_nonneg g.ir_nonneg g.infrared
    m M g.small g.large g.gap S j k hj hub hk hvk hjk v x v v
  rw [pair_self,correlation_zero _ _ hk,mul_one] at hn
  have he := pairW_first_test G j k (pair v x) 0 f hf
  rw [correlation_zero _ _ hk,mul_one] at he
  apply le_trans _ (add_le_add hn he.le)
  rw [← pairW_add _ _ _ _ _ _ _ hb (fun n _ => hf n)]
  refine pairW_mono _ _ _ _ _ hj hk (onTotal_one_bound _)
    (fun n k => (abs_add_le _ _).trans (add_le_add (hb n k) (hf n))) ?_
  intro n k _ _
  have h0 : 0 ≤ Z n k := neutralCount_nonneg _ _ _ _ _ _ _ _ _
  have hf0 : 0 ≤ f n := by unfold f; split <;> simp
  unfold onTotal
  split
  next h =>
    by_cases ht : Touch G n (fun z => r z ≤ M) v
    · exact le_add_of_nonneg_of_le h0 (by rw [show f n = 1 by simp [f,ht]])
    · exact le_add_of_le_of_nonneg
        (source_annulus_count G r m M (spinRadius_height S) g.small.pos g.gap v x n k h ht) hf0
  · exact add_nonneg h0 hf0

/-- Weighted terminals near the displaced root. The continuation cap F
is local to the window used to detect a hit, so labels may be retained
with their original full-lattice denominator. -/
theorem GapScale.source_weighted (g : GapScale β B C m M)
    (S : Finset Site) (j k : bonds S → ℝ)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ β)
    (hk : ∀ e, 0 ≤ k e) (hvk : ∀ e, k e ≤ β)
    (hjk : ∀ e, ¬ belt (spinGraph S) (spinRadius S) m M e → j e = k e)
    (v : S) (hv : 4*M ≤ spinRadius S v)
    (h : S → ℝ) (hh : ∀ x, 0 ≤ h x) {F : ℝ} (hF : 0 ≤ F)
    (hrow : ∀ z, spinRadius S z ≤ 2*M → terminalRow (spinGraph S) j ∅ z h ≤ F) :
    remotePrice (spinGraph S) j k v h
      (fun y => spinRadius S y ≤ m) (fun z => M ≤ spinRadius S z) ≤
      amount (spinGraph S) j h v ∅ * gapError B C m M +
        windowFactor B * (144*C*F) * ((M:ℝ)^2 * crossingLog M) /
          (1 + (spinRadius S v : ℝ))^2 := by
  have he : radiusAt S 0 = spinRadius S := by funext z; simp [radiusAt,spinRadius]
  have hb := hitbox_row g.top_nonneg g.tail_nonneg g.ir_nonneg g.infrared g.large S j j hj
    le_rfl hub 0 v (by rw [he]; exact hv) ∅ h hh hF (by rw [he]; exact hrow)
  simp only [hitRegion,he,terminalWeight,Set.mem_empty_iff_false,or_self,if_false] at hb
  apply le_trans _ (add_le_add le_rfl hb)
  simp only [amount,row,remaining_empty,sum_mul,← sum_add_distrib,remotePrice]
  refine sum_le_sum fun x _ => ?_
  have h' := (g.source_crossing S j k hj hub hk hvk hjk v x).trans
    (add_le_add le_rfl (singleHit_le_supplemented _ _ _ _ _ hj))
  rw [mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left h' (hh x)

end
end IsingLattice
