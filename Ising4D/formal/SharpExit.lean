import Ising4D.formal.InfraredSum
import Ising4D.formal.ExitCriterion
import Ising4D.formal.LatticeAG

/-!
# Sharp-length witnesses and the quantitative exterior bound

We use exactly the strict finite-set test with the factor β. Each
Simon–Lieb step uses the smaller factor tanh β. There is no need to
assume the existence of a limiting correlation length or isotropy.
-/

namespace IsingLattice
noncomputable section
open Finset Real IsingCurrent Simon
open scoped Classical

/-- A witness at radius k in the definition of the sharp length.
The exit total sums the free correlation inside S over oriented exits. -/
def SharpSet (β : ℝ) (k : ℕ) (S : Finset Site) : Prop :=
  1 ≤ k ∧ (0 : Site) ∈ S ∧
  (∀ u ∈ S, ∀ v ∈ S, maxRadius (v-u) ≤ 2*k) ∧ β * exitTotal S β < 1/2

def AtSharpScale (β : ℝ) (k : ℕ) : Prop := ∃ S, SharpSet β k S

variable {S : Finset Site} {β A : ℝ} {k : ℕ}

theorem SharpSet.contained (h : SharpSet β k S) : S ⊆ box (2*k) := by
  intro v hv
  exact maxRadius_le.mp (by simpa only [sub_zero] using h.2.2.1 0 h.2.1 v hv)

theorem SharpSet.neighbours (h : SharpSet β k S) {e : Site × Site}
    (he : e ∈ plusBonds S) : maxRadius e.1 ≤ 2*k+1 ∧ maxRadius e.2 ≤ 2*k+1 := by
  obtain ⟨hf,hu|hv⟩ := mem_plusBonds.mp he
  · exact ⟨maxRadius_le.mpr (box_mono (by omega) (h.contained hu)),
      maxRadius_le.mpr (neighbour_mem (h.contained hu) ((nearest _ _).mpr (Or.inl hf)))⟩
  · exact ⟨maxRadius_le.mpr (neighbour_mem (h.contained hv) ((nearest _ _).mpr (Or.inr hf))),
      maxRadius_le.mpr (box_mono (by omega) (h.contained hv))⟩

theorem SharpSet.contract (h : SharpSet β k S) (hβ : 0 ≤ β) :
    tanh β * exitTotal S β ≤ 1 / 2 :=
  (mul_le_mul_of_nonneg_right (AG.tanh_le hβ) (exitTotal_nonneg hβ S)).trans h.2.2.2.le

theorem SharpSet.decrease (h : SharpSet β k S) (hβ : 0 ≤ β) (z : Site)
    (hz : 2*k+1 ≤ maxRadius z) (hA : 0 ≤ A)
    (ht : ∀ v : Site, maxRadius v ≤ 2*k+1 → G β (z-v) ≤ A) : G β z ≤ (1/2) * A := by
  have hn : z ∉ S := fun h' => by
    have := maxRadius_le.mpr (h.contained h')
    omega
  have h₀ := cut_simon_lieb hβ S h.2.1 z
  rw [if_neg hn, zero_add] at h₀
  have hc : cutKernel S β z ≤ exitTotal S β * A := by
    rw [cutKernel,exitTotal,sum_mul]
    apply sum_le_sum
    intro e he
    obtain ⟨h₁,h₂⟩ := h.neighbours he
    rw [cutTerm,add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ht _ h₂) (exitWeight_nonneg hβ _ _ _))
      (mul_le_mul_of_nonneg_left (ht _ h₁) (exitWeight_nonneg hβ _ _ _))
  exact h₀.trans ((mul_le_mul_of_nonneg_left hc (bond_tanh_nonneg β hβ)).trans
     (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (h.contract hβ) hA))

theorem SharpSet.iterate (h : SharpSet β k S) (hβ : 0 ≤ β)
    {r : ℕ} (hA : 0 ≤ A) (hb : ∀ z : Site, r ≤ maxRadius z → G β z ≤ A)
    (n : ℕ) (z : Site) (hz : n*(2*k+1)+r ≤ maxRadius z) :
    G β z ≤ (1/2 : ℝ)^n * A := by
  induction n generalizing z with
  | zero => simpa using hb z (by simpa using hz)
  | succ n ih =>
    rw [Nat.succ_mul] at hz
    rw [pow_succ',mul_assoc]
    apply h.decrease hβ z (by omega) (by positivity)
    intro v hv
    apply ih
    have hh := maxRadius_add_le v (z-v)
    rw [add_sub_cancel] at hh
    omega

theorem SharpSet.exponential (h : SharpSet β k S) (hβ : 0 ≤ β) (z : Site) :
    G β z ≤ 2 * exp (-(log 2 * (maxRadius z : ℝ) / (2*k+1))) := by
  let n := maxRadius z / (2*k+1)
  have hh := h.iterate hβ (r := 0) (by norm_num : (0:ℝ) ≤ 1)
    (fun u _ => G_le_one hβ u) n z (Nat.div_mul_le_self _ _)
  rw [mul_one] at hh
  have hs : (maxRadius z : ℝ) / (2*k+1) ≤ (n : ℝ) + 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h₁ : maxRadius z ≤ (n+1)*(2*k+1) := by
      rw [Nat.add_mul,one_mul]
      exact (Nat.lt_div_mul_add (by omega : 0 < 2*k+1)).le
    exact_mod_cast h₁
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  have he : (1/2 : ℝ)^n = exp ((n : ℝ) * (-log 2)) := by
    rw [exp_nat_mul,exp_neg,exp_log (by norm_num : (0:ℝ)<2),one_div]
  apply hh.trans
  rw [he]
  have hd := mul_le_mul_of_nonneg_left hs h₂.le
  rw [← mul_div_assoc] at hd
  calc
    _ ≤ exp (log 2 + -(log 2 * (maxRadius z : ℝ) / (2*k+1))) := by
      rw [exp_le_exp]
      linarith only [hd]
    _ = _ := by rw [exp_add,exp_log (by norm_num : (0:ℝ)<2)]

end
end IsingLattice
