import Ising4D.formal.Inclusion

/-!
# Restricting a current to a finite set of labelled edges

Keep an arbitrary collection i of the bonds. Summing off this collection
leaves the exact exterior source partition function at the original source
plus the boundary of the kept counts. Both the kept and the omitted counts
are unbounded. The reindexing below uses absolute convergence.
-/

namespace IsingCurrent.Restriction

noncomputable section

open CurrentSwitch Finset
open scoped Classical

variable {E F V : Type*}

/-- Counts on the complement, extended by zero over the observed bonds. -/
def outside (i : E ↪ F) (N : Counts F) : Counts F :=
  replaceOn (· ∈ Set.range i) N 0

def split (i : E ↪ F) (N : Counts F) : Counts E × Counts F := (N ∘ i, outside i N)

theorem combine (i : E ↪ F) (N : Counts F) : pad i (N ∘ i) + outside i N = N := by
  funext f
  by_cases h : f ∈ Set.range i
  · obtain ⟨e,rfl⟩ := h
    simp [outside,replaceOn]
  · simp only [Pi.add_apply,outside,replaceOn,if_neg h,pad_out i (N ∘ i) f h,zero_add]

theorem split_injective (i : E ↪ F) : Function.Injective (split i) := by
  intro N M h
  have h' := congrArg (fun p => pad i p.1 + p.2) h
  simpa only [split, combine] using h'

theorem in_range (i : E ↪ F) (q : Counts E) (n : Counts F) (hn : ∀ e, n (i e) = 0) :
    (q,n) ∈ Set.range (split i) := by
  refine ⟨pad i q + n, Prod.ext ?_ ?_⟩
  · funext e
    change (pad i q + n) (i e) = q e
    simp [hn]
  · funext f
    change outside i (pad i q + n) f = n f
    by_cases h : f ∈ Set.range i
    · obtain ⟨e,rfl⟩ := h
      simp [hn,outside,replaceOn]
    · simp [outside,replaceOn,h,pad_out i q f h]

variable [Fintype E] [Fintype F]

theorem weight_split (J : F → ℝ) (i : E ↪ F) (N : Counts F) :
    weight J N =
      weight (J ∘ i) (N ∘ i) * weight (eraseBonds (· ∈ Set.range i) J) (outside i N) := by
  rw [← weight_pad i (J ∘ i) (N ∘ i)]
  unfold weight
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun f _ => ?_
  by_cases h : f ∈ Set.range i
  · obtain ⟨e,rfl⟩ := h
    simp [outside,replaceOn]
  · simp [outside,replaceOn,eraseBonds,h,pad_out i (N ∘ i) f h]

variable [DecidableEq V]

theorem mass_split (G : Bonds F V) (J : F → ℝ) (A : Bits V) (i : E ↪ F) (N : Counts F) :
    mass G J A N = weight (J ∘ i) (N ∘ i) *
      mass G (eraseBonds (· ∈ Set.range i) J)
        (A + G.boundary (pad i (N ∘ i))) (outside i N) := by
  have h : G.boundary N = A ↔
      G.boundary (outside i N) = A + G.boundary (pad i (N ∘ i)) := by
    have hb : G.boundary (outside i N) + G.boundary (pad i (N ∘ i)) = G.boundary N := by
      rw [← Bonds.boundary_add,add_comm,combine]
    constructor
    · intro ha
      rw [← ha, ← hb, CurrentSwitch.add_cancel]
    · intro ha
      rw [← hb, ha, CurrentSwitch.add_cancel]
  by_cases ha : G.boundary N = A
  · simp only [mass, if_pos ha, if_pos (h.mp ha)]
    exact weight_split J i N
  · simp only [mass, if_neg ha, if_neg (mt h.mpr ha), mul_zero]

/-- Exact projected sum. No assumption on the source support and no
positivity of either source partition function are needed. -/
theorem observedRaw_restrict (G : Bonds F V) (J : F → ℝ) (A : Bits V) (i : E ↪ F)
    (f : Counts E → ℝ) {M : ℝ} (hf : ∀ q, |f q| ≤ M) :
    HasSum (fun q => weight (J ∘ i) q *
        Z G (eraseBonds (· ∈ Set.range i) J) (A + G.boundary (pad i q)) * f q)
      (observedRaw G J A (fun n => f (n ∘ i))) := by
  let L := eraseBonds (· ∈ Set.range i) J
  let T := fun p : Counts E × Counts F =>
    weight (J ∘ i) p.1 * mass G L (A + G.boundary (pad i p.1)) p.2 * f p.1
  have hs : Summable T := by
    have hb := summable_mul_of_summable_norm
      (summable_real_norm (hasSum_weight (J ∘ i)).summable)
      (summable_real_norm (hasSum_weight L).summable)
    refine Summable.of_norm_bounded _ ((summable_real_norm hb).mul_right M) ?_
    intro p
    by_cases h : G.boundary p.2 = A + G.boundary (pad i p.1)
    · simp only [T,mass,if_pos h,norm_mul _ (f p.1),Real.norm_eq_abs (f p.1)]
      exact mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)
    · simp only [T,mass,if_neg h,mul_zero,zero_mul,norm_zero]
      exact mul_nonneg (norm_nonneg _) ((abs_nonneg _).trans (hf p.1))
  have ht : HasSum T (observedRaw G J A (fun n => f (n ∘ i))) := by
    rw [hs.hasSum_iff, observedRaw, ← (split_injective i).tsum_eq]
    · refine tsum_congr fun n => ?_
      exact congrArg (· * f (n ∘ i)) (mass_split G J A i n).symm
    · rintro ⟨q,n⟩ hn
      have hw : weight L n ≠ 0 := by
        intro h
        apply hn
        simp [T,mass,h]
      apply in_range
      intro e
      exact weight_supported L n hw (i e) (by simp [L,eraseBonds,replaceOn])
  refine ht.prod_fiberwise fun q => ?_
  exact (((summable_mass G L (A + G.boundary (pad i q))).hasSum.mul_left
    (weight (J ∘ i) q)).mul_right (f q))

/-- The sum of all projected weights is the original partition function. -/
theorem Z_restrict (G : Bonds F V) (J : F → ℝ) (A : Bits V) (i : E ↪ F) :
    HasSum (fun q => weight (J ∘ i) q *
        Z G (eraseBonds (· ∈ Set.range i) J) (A + G.boundary (pad i q)))
      (Z G J A) := by
  simpa only [observedRaw_one,mul_one] using
    observedRaw_restrict G J A i (fun _ => 1) (fun _ => le_of_eq abs_one)

end
end IsingCurrent.Restriction
