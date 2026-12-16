import Ising4D.formal.FoldRaw
import Ising4D.formal.FoldPaths

/-!
# Tested switching at a reflected plane

Fix a hit point in the folded total. Toggle along a path to that
point in the common part of the two count spaces. Reindexing the
second source string removes the hit point from the change in the
original source string, because the mirror fixes the point.
-/

namespace IsingCurrent.Folding

open CurrentSwitch Finset
open scoped Classical
noncomputable section

variable {E V : Type*} {G : Bonds E V} {R : Mirror V} (D : Folding G R)

def pointEvent (P : Counts E → Prop) (x z : V) (N : Counts E) : Prop :=
  D.clear N ∧ P (D.doubled N) ∧ D.hitPoint N x = z ∧ R.height z = 0

def pointTest (P : Counts E → Prop) (x z : V) : Counts E → Counts E → ℝ :=
  onTotal (D.pointEvent P x z) (fun _ _ => 1)

def Requires (P : Counts E → Prop) (x : V) : Prop :=
  ∀ n, P (D.doubled n) → D.touch n x

variable [Fintype E] [DecidableEq V] [Fintype V]

theorem raw_by_point (J : E → ℝ) (A B : Bits V) (P : Counts E → Prop)
    (x : V) (hx : 0 ≤ R.height x) (hp : D.Requires P x) :
    pairRaw G (D.first J) (D.second J) A B (D.test P) =
      ∑ z, pairRaw G (D.first J) (D.second J) A B (D.pointTest P x z) := by
  have hs (z : V) (_ : z ∈ univ) := summable_pairTerm G (D.first J) A (D.second J) B
    (D.pointTest P x z) (onTotal_one_bound _)
  unfold pairRaw
  rw [← Summable.tsum_finsetSum hs]
  refine tsum_congr fun ⟨n,m⟩ => ?_
  let z := D.hitPoint (n+m) x
  rw [sum_eq_single_of_mem z (mem_univ _) (fun u _ h => by
    simp [pairTerm,pointTest,onTotal,pointEvent,show D.hitPoint (n+m) x ≠ u from Ne.symm h])]
  by_cases hc : D.clear (n+m)
  · by_cases h : P (D.doubled (n+m))
    · have hz := (D.hitPoint_spec (n+m) x hc hx (hp _ h)).1
      simp [pairTerm,pointTest,test,onTotal,pointEvent,h,hc,z,hz]
    · simp [pairTerm,pointTest,test,onTotal,pointEvent,h]
  · simp [pairTerm,pointTest,test,onTotal,pointEvent,hc]

omit [Fintype V] in
theorem point_switch (J : E → ℝ) (A B : Bits V) (P : Counts E → Prop)
    (x z : V) (hx : 0 ≤ R.height x) (hp : D.Requires P x) :
    pairRaw G (D.first J) (D.second J) A B (D.pointTest P x z) =
      pairRaw G (D.first J) (D.second J) (A + pair x z) (B + pair x z)
        (D.pointTest P x z) := by
  have h := weighted_switch G (D.first J) (D.second J) (fun e => ¬D.front e)
    (fun _ => False) A B (pair x z) (D.pointEvent P x z) (fun _ _ _ => 1)
    (fun e he _ => D.same_front J e (not_not.mp he))
    (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ => le_of_eq abs_one)
    (fun N hn => movable_of_joins G N _ x z (by
      rw [← hn.2.2.1]
      exact (D.hitPoint_spec N x hn.1 hx (hp N hn.2.1)).2))
  rw [replace_none,replace_none] at h
  exact h

omit [Fintype E] [Fintype V] in
theorem source_change (A B : Bits V) (x z : V) (hz : R.height z = 0) :
    A + pair x (R.reflect x) + D.flipMask (B + pair x z) =
      A + D.flipMask B + pair x z := by
  rw [flipMask_add,flipMask_pair,R.plane z hz,← add_assoc,add_right_comm A,
    add_assoc (A + D.flipMask B),pair_chain]

theorem point_masks (J : E → ℝ) (A : Bits V) (P : Counts E → Prop)
    (x z : V) (hx : 0 ≤ R.height x) (hp : D.Requires P x) :
    (∑ B : Bits V, pairRaw G (D.first J) (D.second J) (A + D.flipMask B) B
      (D.pointTest P x z)) =
    ∑ B : Bits V, pairRaw G (D.first J) (D.second J)
      (A + pair x (R.reflect x) + D.flipMask B) B (D.pointTest P x z) := by
  by_cases hz : R.height z = 0
  · let e := Function.Involutive.toPerm (fun B : Bits V => B + pair x z)
      (fun B => CurrentSwitch.add_cancel B _)
    refine Fintype.sum_equiv e _ _ fun B => ?_
    change _ = pairRaw _ _ _ (_ + D.flipMask (B + pair x z)) (B + pair x z) _
    rw [source_change D A B x z hz]
    exact D.point_switch J _ B P x z hx hp
  · simp [pairRaw,pairTerm,pointTest,pointEvent,onTotal,hz]

theorem raw_switch (J : E → ℝ) (hb : D.balanced J) (A : Bits V) (P : Counts E → Prop)
    (x : V) (hx : 0 ≤ R.height x) (hp : D.Requires P x) :
    (∑' n, mass G J A n * (if P (D.doubled n) then (1:ℝ) else 0)) =
    ∑' n, mass G J (A + pair x (R.reflect x)) n *
      (if P (D.doubled n) then (1:ℝ) else 0) := by
  rw [D.raw J hb,D.raw J hb]
  have he (C B : Bits V) := D.raw_by_point J C B P x hx hp
  simp_rw [he]
  rw [sum_comm,sum_comm (s := (univ : Finset (Bits V)))]
  exact sum_congr rfl fun z _ => D.point_masks J A P x z hx hp

/-- Current mass divided by the sourceless partition function. -/
def massOn (G : Bonds E V) (J : E → ℝ) (A : Bits V) (P : Counts E → Prop) : ℝ :=
  ∑' n, W G J A n * (if P n then 1 else 0)

/-- The reflected switching equality with an arbitrary test of the
folded total, including the event selecting the plane hit. -/
theorem tested_switch (J : E → ℝ) (hb : D.balanced J) (A : Bits V) (P : Counts E → Prop)
    (x : V) (hx : 0 ≤ R.height x) (hp : D.Requires P x) :
    massOn G J A (fun n => P (D.doubled n)) =
      massOn G J (A + pair x (R.reflect x)) (fun n => P (D.doubled n)) := by
  simp only [massOn,W,div_mul_eq_mul_div,tsum_div_const]
  rw [D.raw_switch J hb A P x hx hp]

end
end IsingCurrent.Folding
