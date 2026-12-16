import Ising4D.formal.CJNSwitch
import Ising4D.formal.CJNSubset
import Ising4D.formal.CJNKeep
import Ising4D.formal.Spin
import Mathlib.Data.List.FinRange

/-!
# Real-field coefficients for the spin measure

The normalized zero-field spin derivative in a word is exactly the
correlation of its parity mask. Global spin reversal eliminates odd
words. These facts also hold if labels or marked sites coincide.
-/

namespace IsingCurrent.CJN
noncomputable section
open CurrentSwitch Finset Jet
open scoped Classical
variable {V E L : Type*} [DecidableEq V]

def wordMask (w : List V) : Bits V := (w.map site).sum

@[simp] theorem wordMask_nil : wordMask ([] : List V) = 0 := rfl

@[simp] theorem wordMask_cons (x : V) (w : List V) :
    wordMask (x::w) = site x + wordMask w := rfl

theorem wordMask_map [DecidableEq L] (l : L → V) (w : List L) (h : w.Nodup) :
    wordMask (w.map l) = mask l w.toFinset := by
  induction w with
  | nil => simp [mask]
  | cons x w ih =>
    obtain ⟨hx,hw⟩ := List.nodup_cons.mp h
    rw [List.map_cons,wordMask_cons,ih hw,List.toFinset_cons,mask,mask,
      sum_insert (by simpa)]

theorem wordMask_pick [DecidableEq L] (l : L → V) (w : List L) (h : w.Nodup)
    (A : Finset L) (ha : A ⊆ w.toFinset) :
    wordMask ((pick w A).map l) = mask l A := by
  rw [wordMask_map l (pick w A) (h.filter _),pick_set ha]

variable (G : Bonds E V) [Fintype E] (J : E → ℝ)

def realJet : Jet V := ⟨fun w => correlation G J (wordMask w)⟩

theorem realJet_val (w : List V) : realJet G J w = correlation G J (wordMask w) := rfl

theorem realJet_nil (hJ : ∀ e, 0 ≤ J e) : realJet G J [] = 1 :=
  correlation_zero G J hJ

theorem realJet_sym : Sym (realJet G J) := by
  intro u v h
  exact congrArg (correlation G J) (h.map site).sum_eq

theorem realJet_pair (x y : V) (w : List V) :
    realJet G J (x::y::w) = correlation G J (pair x y + wordMask w) := by
  rw [realJet_val,wordMask_cons,wordMask_cons,pair,add_assoc]

variable [Fintype V]

theorem wordMask_flip (w : List V) :
    character (wordMask w) 1 = (-1 : ℝ)^w.length := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [wordMask_cons,character_add,character_site,ih,List.length_cons,pow_succ]
    simp only [Pi.one_apply,sign_one,mul_comm]

omit [DecidableEq V] [Fintype V] in
theorem weight_flip (σ : Bits V) : spinWeight G J (σ+1) = spinWeight G J σ := by
  simp only [spinWeight, energy,Pi.add_apply,Pi.one_apply,sign_add,sign_one,
    mul_neg_one,neg_mul_neg]

theorem realJet_parity : Parity 0 (realJet G J) := by
  intro w hw
  let f := fun σ : Bits V => spinWeight G J σ * character (wordMask w) σ
  have hs : (-1 : ℝ)^w.length = -1 := by
    have h : Odd w.length := ⟨w.length/2,by omega⟩
    exact h.neg_one_pow
  have hn (σ : Bits V) : f (σ+1) = -f σ := by
    simp [f,weight_flip,character_add_spin,wordMask_flip,hs]
  have he : ∑ σ, f (σ+1) = ∑ σ, f σ := Equiv.sum_comp (Equiv.addRight 1) f
  simp only [hn,sum_neg_distrib] at he
  have hz : spinSum G J (wordMask w) = 0 := show ∑ σ, f σ = 0 by linarith
  rw [realJet_val,correlation_eq_spinSum,hz,zero_div]

end
end IsingCurrent.CJN
