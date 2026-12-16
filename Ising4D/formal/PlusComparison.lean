import Ising4D.formal.PlusGraph

/-!
# Comparing two plus volumes

Pin every vertex of T outside S to the ghost. On this constraint all
added bonds with neither endpoint in S contribute the same energy β.
This factor cancels from the conditional average. The spin correlation
with the ghost can only increase under this pinning.
-/

namespace IsingLattice
noncomputable section
open IsingCurrent CurrentSwitch Finset
open scoped Classical

variable {S T : Finset Site}

def outerPins (S T : Finset Site) : Finset (Option T) :=
  univ.filter (fun v => match v with
    | none => False
    | some x => x.val ∉ S)

def pinExtend (S T : Finset Site) (σ : Bits (Option S)) : Bits (Option T)
  | none => σ none
  | some x => σ (clip S x.val)

theorem pinExtend_clip (h : S ⊆ T) (σ : Bits (Option S)) (x : Site) :
    pinExtend S T σ (clip T x) = σ (clip S x) := by
  by_cases hx : x ∈ T
  · rw [clip_in hx]
    rfl
  · rw [clip_out hx, clip_out (show x ∉ S from fun hs => hx (h hs))]
    rfl

theorem pinExtend_pinned (S T : Finset Site) (σ : Bits (Option S)) :
    pinned none (outerPins S T) (pinExtend S T σ) := by
  rintro (_|v) hv
  · rfl
  · have h : v.val ∉ S := (mem_filter.mp hv).2
    simp [pinExtend,clip_out h]

theorem pinExtend_injective (h : S ⊆ T) : Function.Injective (pinExtend S T) := by
  intro σ τ he
  funext v
  cases v with
  | none => exact congrFun he none
  | some x =>
    have ht := congrFun he (clip T x.val)
    rw [pinExtend_clip h, pinExtend_clip h, clip_in x.property] at ht
    exact ht

theorem pinExtend_surj (h : S ⊆ T) (τ : Bits (Option T)) (hp : pinned none (outerPins S T) τ) :
    ∃ σ, pinExtend S T σ = τ := by
  let σ : Bits (Option S) := fun v => match v with
    | none => τ none
    | some x => τ (clip T x.val)
  refine ⟨σ, ?_⟩
  funext v
  cases v with
  | none => rfl
  | some x =>
    by_cases hx : x.val ∈ S
    · change σ (clip S x.val) = τ (some x)
      rw [clip_in hx]
      change τ (clip T x.val) = _
      rw [clip_in (h hx)]
    · have hm : some x ∈ outerPins S T := mem_filter.mpr ⟨mem_univ _,hx⟩
      change σ (clip S x.val) = _
      rw [clip_out hx]
      exact (hp _ hm).symm

def shiftedEnergy (S : Finset Site) (β : ℝ) (σ : Bits (Option S)) (e : Site × Site) : ℝ :=
  β * (sign (σ (clip S e.1)) * sign (σ (clip S e.2))) - β

theorem shiftedEnergy_sum (S : Finset Site) (β : ℝ) (σ : Bits (Option S)) :
    ∑ e ∈ plusBonds S, shiftedEnergy S β σ e =
      energy (wired S) (fun _ => β) σ - (plusBonds S).card * β := by
  simp only [shiftedEnergy, sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [← sum_coe_sort (plusBonds S)]
  rfl

theorem shiftedEnergy_pin (h : S ⊆ T) (β : ℝ) (σ : Bits (Option S)) :
    ∑ e ∈ plusBonds T, shiftedEnergy T β (pinExtend S T σ) e =
      ∑ e ∈ plusBonds S, shiftedEnergy S β σ e := by
  simp only [shiftedEnergy, pinExtend_clip h]
  symm
  apply sum_subset (plusBonds_mono h)
  intro e he hn
  have hm : ¬(e.1 ∈ S ∨ e.2 ∈ S) := fun he' =>
    hn (mem_plusBonds.mpr ⟨(mem_plusBonds.mp he).1,he'⟩)
  rw [clip_out (not_or.mp hm).1, clip_out (not_or.mp hm).2]
  rcases sign_cases (σ none) with hz|hz <;> rw [hz] <;> ring

def pinFactor (S T : Finset Site) (β : ℝ) : ℝ :=
  Real.exp ((plusBonds T).card * β - (plusBonds S).card * β)

theorem spinWeight_pin (h : S ⊆ T) (β : ℝ) (σ : Bits (Option S)) :
    spinWeight (wired T) (fun _ => β) (pinExtend S T σ) =
      pinFactor S T β * spinWeight (wired S) (fun _ => β) σ := by
  have he := shiftedEnergy_pin h β σ
  rw [shiftedEnergy_sum, shiftedEnergy_sum] at he
  rw [spinWeight, pinFactor, spinWeight, ← Real.exp_add]
  congr 1
  linarith only [he]

theorem pinnedSum_transfer (h : S ⊆ T) (β : ℝ) (A : Bits (Option T)) (B : Bits (Option S))
    (hc : ∀ σ, character A (pinExtend S T σ) = character B σ) :
    pinnedSum (wired T) (fun _ => β) none (outerPins S T) A =
      pinFactor S T β * spinSum (wired S) (fun _ => β) B := by
  unfold pinnedSum spinSum
  rw [← sum_filter, Finset.mul_sum]
  symm
  refine sum_bij (fun σ _ => pinExtend S T σ)
    (fun σ _ => mem_filter.mpr ⟨mem_univ _,pinExtend_pinned S T σ⟩)
    (fun _ _ _ _ he => pinExtend_injective h he) ?_ ?_
  · intro τ hτ
    obtain ⟨σ,he⟩ := pinExtend_surj h τ (mem_filter.mp hτ).2
    exact ⟨σ,mem_univ _,he⟩
  · intro σ _
    rw [spinWeight_pin h, hc, mul_assoc]

theorem plusMag_antitone {β : ℝ} (hβ : 0 ≤ β) : Antitone (fun S => plusMag S β) := by
  intro S T h
  have hst : S ⊆ T := h
  let A := pair (clip T 0) none
  let B := pair (clip S 0) none
  have h0 := pinnedSum_transfer hst β 0 0 (by simp)
  have h1 := pinnedSum_transfer hst β A B (by
    intro σ
    rw [show A = _ from rfl, show B = _ from rfl, character_pair, character_pair,
        pinExtend_clip hst]
    rfl)
  have hpin := pinned_comparison (wired T) (fun _ => β) none A (fun _ => hβ) (outerPins S T)
  rw [h0,h1, spinSum_zero, spinSum_eq_correlation] at hpin
  have hp := mul_pos (show 0 < pinFactor S T β from Real.exp_pos _)
    (spinPartition_pos (wired S) (fun _ => β))
  change plusMag T β ≤ plusMag S β
  rw [plusMag_eq, plusMag_eq]
  change correlation (wired T) (fun _ => β) A ≤ correlation (wired S) (fun _ => β) B
  apply le_of_mul_le_mul_right _ hp
  exact hpin.trans_eq (by ring)

theorem plusMag_nonneg (S : Finset Site) {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ plusMag S β := by
  rw [plusMag_eq]
  exact correlation_nonneg _ _ _ (fun _ => hβ)

theorem plusMag_le_one (S : Finset Site) (β : ℝ) : plusMag S β ≤ 1 := by
  rw [plusMag_eq]
  exact (le_abs_self _).trans (abs_correlation_le_one _ _ _)

theorem plusMag_mono (S : Finset Site) {β γ : ℝ} (hβ : 0 ≤ β) (hbg : β ≤ γ) :
    plusMag S β ≤ plusMag S γ := by
  rw [plusMag_eq, plusMag_eq]
  exact correlation_mono _ _ _ _ (fun _ => hβ) (fun _ => hbg)

end
end IsingLattice
