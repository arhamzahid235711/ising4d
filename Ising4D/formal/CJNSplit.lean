import Ising4D.formal.CJNPrimitive

/-!
# Lower bound by a marked cluster and the finite splitting inputs

Every pair z,z of derivative occurrences at a site of the revealed
cluster supplies a factor two. In the first derivative of R² the
outer term vanishes. In the second, retain just the term putting
the second occurrence on the single-site derivative of L. Its
constant coefficient is one. No distinctness is imposed on the
list of marks or the two original legs.
-/

namespace IsingCurrent.CJN
noncomputable section
open CurrentSwitch Finset Jet
open scoped Classical
variable {V E : Type*} (G : Bonds E V) [Fintype E] [DecidableEq V] [Fintype V]
    (J : E → ℝ)

theorem pair_lower (K : Set V) (hJ : ∀ e, 0 ≤ J e) {z : V} (hz : z ∈ K) (w : List V) :
    2 * (R G J K ^ 2 : Jet V) w ≤ (R G J K ^ 2 : Jet V) (z::z::w) := by
  have hr := ((positive G (w.length+1) J hJ).2 K).sq
  have hl := (positive G (w.length+1) J hJ).1 z
  have hp := ((hr.restrict w.length.le_succ).mul_lower (hl.deriv z) w le_rfl)
  rw [D_val,L_single G J z z hJ,pair_self,correlation_zero G J hJ,mul_one] at hp
  have ha : (R G J K ^ 2 : Jet V) w ≤ (R G J K ^ 2 * L G J z : Jet V) (z::w) := by
    rw [mul_cons]
    exact hp.trans (le_add_of_nonneg_left (((hr.deriv z).mul
      (hl.restrict w.length.le_succ)) w le_rfl))
  rw [← D_val z _ (z::w),D_R_sq G J K z hJ,Loff_in G J K hz,sub_zero,
    two_mul,two_mul,add_mul,val_add]
  exact add_le_add ha ha

theorem pairs_lower (K : Set V) (hJ : ∀ e, 0 ≤ J e) (zs : List V)
    (hm : ∀ z ∈ zs, z ∈ K) :
    (2 : ℝ)^zs.length ≤ (R G J K ^ 2 : Jet V) (zs.flatMap (fun z => [z,z])) := by
  induction zs with
  | nil => simp [pow_two,R_nil G J K hJ]
  | cons z zs ih =>
    rw [List.length_cons,pow_succ',List.flatMap_cons]
    exact (mul_le_mul_of_nonneg_left (ih (fun v hv => hm v (List.mem_cons_of_mem _ hv)))
      zero_le_two).trans (pair_lower G J K hJ (hm z List.mem_cons_self) _)

theorem marked_lower (hJ : ∀ e, 0 ≤ J e) (a y : V) (zs : List V) :
    2^zs.length * (∑ K : Set V, clusterMass G J a y K *
      (if ∀ z ∈ zs, z ∈ K then (1:ℝ) else 0)) ≤
    phi G J (a :: y :: zs.flatMap (fun z => [z,z])) := by
  rw [phi_cons,← D_val,cjn_ratio G J a y hJ,val_sum,mul_sum]
  refine sum_le_sum fun K _ => ?_
  rw [C_mul,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (clusterMass_nonneg G J a y K hJ)
  split
  · rename_i hm
    rw [mul_one]
    exact pairs_lower G J K hJ zs hm
  · rw [mul_zero]
    exact ((positive G _ J hJ).2 K).sq _ le_rfl

theorem coefficients (hJ : ∀ e, 0 ≤ J e) :
    ∃ Φ : Jet V, Links.Inputs Φ (fun x y => correlation G J (pair x y)) ∧
      ∀ (a y : V) (zs : List V), (∑ K : Set V, clusterMass G J a y K *
        (if ∀ z ∈ zs, z ∈ K then (1:ℝ) else 0)) ≤
          Φ (a :: y :: zs.flatMap (fun z => [z,z])) := by
  refine ⟨phi G J, inputs G J hJ, fun a y zs => ?_⟩
  refine le_trans ?_ (marked_lower G J hJ a y zs)
  apply le_mul_of_one_le_left
  · refine sum_nonneg fun K _ => mul_nonneg (clusterMass_nonneg G J a y K hJ) ?_
    split <;> simp
  · exact one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

end
end IsingCurrent.CJN
