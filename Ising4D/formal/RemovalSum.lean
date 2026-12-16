import Ising4D.formal.RemovalFrame
import Ising4D.formal.Removal
import Ising4D.formal.LeadingScore

/-!
# Summing the cost of omitted holes without rescaling a small price

The retained region for the leading test depends on the pin supplying
the holes. It does not depend on the charged incident bond, its
orientation or the current component. Exceptional sites enter a
separate positive sum over all possible roots and both orientations.
-/

namespace IsingLattice.Charges.Removal

noncomputable section
open Finset Narrow PalmEstimate Thermal Thermal.Physical Shifted
open IsingCurrent Price HitSquare ConnectedHit Ordered
open scoped Classical

variable {S : Finset Site} {t s u K : ℝ} {z y a b v : S} {x : Site}

def retained (S : Finset Site) (t s : ℝ) (x : Site) :=
  univ.filter fun v : S => radius 385 t < maxRadius v.val ∧
    eligible (betaC-s) (1/T t^80) (radius 405 t) (farRadius s^2) v.val ∧
    v.val-x ∉ box (radius 405 t)

def source (t s : ℝ) (x y : Site) (P : Set S) :=
  leading (betaC-s) y (shortRadius 20 t) (retained S t s x) P

def volume (s : ℝ) (y : Site) (P : Set S) :=
  HitSquare.score (fun v : S => pinKernel (betaC-s) y v.val) P

theorem volume_nonneg (hγ : 0 ≤ betaC-s) (y : Site) (P : Set S) : 0 ≤ volume s y P :=
  sum_nonneg fun _ _ => mul_nonneg (pinKernel_nonneg hγ _ _) (seen_nonneg _ _)

def residue (t s : ℝ) (x y : Site) (P : Set S) :=
  rootCost (betaC/2) * firstError t * volume s y P + 2 * raw t s x y P

theorem Frame.residue_nonneg (h : Frame t s K z y) (x : Site) (P : Set S) :
    0 ≤ residue t s x y.val P :=
  add_nonneg (mul_nonneg (mul_nonneg h.root.pos.le h.error)
    (volume_nonneg h.site.scale.lower _ _))
    (mul_nonneg zero_le_two (raw_nonneg h.site.scale.lower t _ _ _))

theorem kept_mem {y a : Site} {pinned : Bool} (h : universalKeep t s x y a pinned v.val) :
    v ∈ retained S t s x :=
  mem_filter.mpr ⟨mem_univ _,(Nat.le_add_right _ _).trans_lt h.1,h.2.1,h.2.2.2.1⟩

theorem local_subset {r m N : ℕ} (P : Set S) (hv : r+N < maxRadius v.val) (hm : m ≤ N) :
    P ∩ hitRegion S v.val m ⊆ exterior r P := by
  intro w hw
  refine ⟨hw.1,?_⟩
  have h := maxRadius_triangle 0 w.val v.val
  rw [sub_zero,sub_zero,maxRadius_symm v.val w.val] at h
  have hw' : maxRadius (w.val-v.val) ≤ m := hw.2
  change r < maxRadius w.val
  omega

def localFee (γ : ℝ) (y : Site) (m : ℕ) (P : Set S) (v : S) : ℝ :=
  pinKernel γ y v.val *
    if v ∈ P then singleInverse (markRef S γ v m) (P ∩ hitRegion S v.val m) else 0

theorem fee_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (hs : Summable (G γ))
    (y : Site) (m : ℕ) (P : Set S) (v : S) : 0 ≤ localFee γ y m P v := by
  have hw := weight_nonneg_palm (S:=S) hγ hs
  refine mul_nonneg (pinKernel_nonneg hγ _ _) ?_
  split
  · exact singleInverse_nonneg (Price.remote_nonneg _ _ _ _ _ _ (fun _ => hγ) hw hw) _
  exact le_rfl

theorem Frame.sum (h : Frame t s K z y) (ha : l1 a.val ≤ 1) (hb : l1 b.val ≤ 1)
    (hu : u ∈ Set.Icc 0 (betaC-s)) (x : Site) (pinned : Bool) (P : Set S) :
    let γ := betaC-s
    let F := beforeMark S z (radius 385 t) P
    sideLoss (spinGraph S) (incidentStrength γ u z F) a b
      (terminalWeight (terminal γ z y pinned) F a)
      (terminalWeight (terminal γ z y (!pinned)) F b) (exterior (radius 385 t) P) ≤
    rootCost (betaC/2) * source t s x y.val P *
      earlyPinPrice γ u z a b F (radius 425 t) (radius 430 t) + residue t s x y.val P := by
  intro γ F
  let J := rootCost (betaC/2)
  let U := (exterior (radius 385 t) P).toFinset
  let V := retained S t s x
  let L := earlyPinPrice γ u z a b F (radius 425 t) (radius 430 t)
  let W (v : S) := if universalKeep t s x y.val a.val pinned v.val then 0
    else endLeg γ pinned y.val a.val v.val
  let f := localFee γ y.val (shortRadius 20 t) P
  let k (v : S) := pinKernel γ y.val v.val * seen P v
  have hγ := h.site.scale.lower
  have hs := h.scale.cut.subcritical.2.2
  have hJ : 0 ≤ J := h.root.pos.le
  have hL : 0 ≤ L := (nearby_bounds hγ hs hu z _ a b _).1
  have hk (v : S) : 0 ≤ k v := mul_nonneg (pinKernel_nonneg hγ _ _) (seen_nonneg _ _)
  have hF : F ⊆ hitRegion S z.val (radius 385 t) := fun _ hm => hm.2
  obtain ⟨H,η,hη,hy⟩ := h.rows
  have h₁ : (∑ v ∈ U, if v ∈ V then f v else 0) ≤ source t s x y.val P := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun v hv => (mem_filter.mp hv).2)
      (fun v _ _ => fee_nonneg hγ hs _ _ _ v)
  have h₂ : (∑ v ∈ U, k v) ≤ volume s y.val P :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => hk v
  have h₃ : (∑ v ∈ U, W v) ≤ raw t s x y.val P := raw_ge hγ x y.val a ha pinned P
  rw [sideLoss_eq_sum]
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hJ) hL)
    (add_le_add (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hJ h.error))
      (mul_le_mul_of_nonneg_left h₃ zero_le_two)))
  rw [mul_sum,sum_mul,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun v hv => ?_
  have hm := Set.mem_toFinset.mp hv
  have hvP : v ∈ P := hm.1
  by_cases hv' : universalKeep t s x y.val a.val pinned v.val
  · have hV : v ∈ V := kept_mem hv'
    have ha' := h.forward a v ha hv'.2.2.1
    have hy' (hb' : pinned = true) := h.reverse v
      (mem_sdiff.mp hv'.2.1.1).1 (hv'.2.2.2.2 hb')
    have hp : 0 ≤ pinGap t := (Real.exp_pos _).le
    have hQ : v ∈ P ∩ hitRegion S v.val (shortRadius 20 t) :=
      ⟨hvP,by simp [hitRegion,radiusAt]⟩
    have ht := charge_keep h.site h.root hs hu h.centre ha hb hp hη hy h.start h.cover hF
      pinned hv'.1 ha' hy' _ _ hQ (local_subset P hv'.1 h.site.scale.displaced.lt.le)
    refine ht.trans_eq ?_
    simp only [if_pos hV,W,if_pos hv',f,localFee,if_pos hvP,k,seen,L,J,firstError,γ]
    ring
  · have hb' := (maxRadius_le_l1 b.val).trans (hb.trans h.large)
    refine (charge_raw hγ hs hu h.centre hb' hη hy a v pinned F _).trans ?_
    have hf : 0 ≤ if v ∈ V then f v else 0 := by
      split
      · exact fee_nonneg hγ hs _ _ _ _
      exact le_rfl
    have h₄ := mul_nonneg (mul_nonneg hJ hf) hL
    have h₅ := mul_nonneg (mul_nonneg hJ h.error) (hk v)
    rw [show W v = endLeg γ pinned y.val a.val v.val from if_neg hv']
    exact (le_add_of_nonneg_left h₅).trans (le_add_of_nonneg_left h₄)

end
end IsingLattice.Charges.Removal
