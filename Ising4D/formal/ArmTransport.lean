import Ising4D.formal.OrdinaryResponse
import Ising4D.formal.PalmTransport

/-!
# Translation of a mark on a supplemented arm

A site chosen in a sum over an ordinary arm becomes the root of
the two-arm law. The total factor is the infinite susceptibility.
-/

namespace IsingLattice

open Finset Filter
open scoped Classical Topology
noncomputable section

variable {β : ℝ}

theorem finiteArm_shift (S K : Finset Site) (β : ℝ) (a z : Site) :
    finiteArm (shiftCluster z S) β (a+z) (shiftCluster z K) = finiteArm S β a K := by
  change finiteArm _ _ (shift z a) _ = _
  simp only [shiftCluster_apply,finiteArm,Finset.mem_map',map_subset_map,sum_map,volume_cluster_shift]

theorem ordinaryLaw_shift (hβ : 0 ≤ β) (a z : Site) (P : Finset Site) :
    ordinaryLaw β (a+z) (shiftCluster z P) = ordinaryLaw β a P := by
  have ht := (finiteArm_tendsto hβ (a+z) (shiftCluster z P)).comp (shiftCluster_tendsto z)
  simp only [Function.comp_def,finiteArm_shift] at ht
  exact tendsto_nhds_unique ht (finiteArm_tendsto hβ a P)

theorem finitePalm_eq_arm (S P : Finset Site) (β : ℝ) (o : Site) (ho : o ∈ P) :
    finitePalm S β o P = (1 / chi β) * ∑ a ∈ P, finiteArm S β a P := by
  rw [finitePalm,mul_sum]
  by_cases hp : P ⊆ S
  · rw [if_pos ⟨ho,hp⟩]
    refine sum_congr rfl fun a ha => ?_
    rw [finiteArm,if_pos ⟨ha,hp⟩,mul_sum]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  · simp [hp,finiteArm]

theorem palmLaw_eq_ordinary (hβ : 0 ≤ β) (o : Site) (P : Finset Site) :
    palmLaw β o P = if o ∈ P then (1 / chi β) * ∑ a ∈ P, ordinaryLaw β a P else 0 := by
  by_cases ho : o ∈ P
  · rw [if_pos ho]
    have h := (tendsto_finset_sum (f := fun a S => finiteArm S β a P) P
      (fun a _ => finiteArm_tendsto hβ a P)).const_mul (1 / chi β)
    apply tendsto_nhds_unique (finitePalm_tendsto hβ o P)
    exact h.congr fun S => (finitePalm_eq_arm S P β o ho).symm
  · rw [if_neg ho]
    exact Classical.byContradiction fun h => ho (palmLaw_root hβ o P h)

theorem shiftCluster_cancel (v : Site) (P : Finset Site) :
    shiftCluster (-v) (shiftCluster v P) = P := by
  have h : (shift v).trans (shift (-v)) = Function.Embedding.refl Site := by
    ext x
    simp [shift_apply]
  rw [shiftCluster_apply,shiftCluster_apply,Finset.map_map,h,Finset.map_refl]

/-- Swap the root and the visited site, subtracting the latter from
all coordinates. -/
def armSwap : (Finset Site × Site) ≃ (Finset Site × Site) :=
  Function.Involutive.toPerm (fun p => (shiftCluster (-p.2) p.1,-p.2)) (by
    rintro ⟨P,z⟩
    exact Prod.ext (shiftCluster_cancel (-z) P) (neg_neg z))

theorem ordinary_transport_summable (hβ : 0 ≤ β) (hs : Summable (G β))
    {f : Finset Site → Site → ℝ} (hf : ∀ P z, z ∈ P → 0 ≤ f P z ∧ f P z ≤ 1) :
    Summable (fun t : Finset Site × Site =>
      if t.2 ∈ t.1 then ordinaryLaw β 0 t.1 * f t.1 t.2 else 0) := by
  have hn (t : Finset Site × Site) :
      0 ≤ if t.2 ∈ t.1 then ordinaryLaw β 0 t.1 * f t.1 t.2 else 0 := by
    split
    · exact mul_nonneg (ordinaryLaw_nonneg hβ hs _ _) (hf _ _ ‹_›).1
    · exact le_rfl
  refine (summable_prod_of_nonneg hn).mpr ⟨?_,?_⟩
  · intro P
    exact summable_of_ne_finset_zero (s := P) fun z hz => if_neg hz
  · refine Summable.of_nonneg_of_le (fun P => tsum_nonneg fun z => hn (P,z)) ?_
      (Depleted.size_summable hβ hs 0)
    intro P
    rw [tsum_eq_sum (s := P) (fun z hz => if_neg hz),mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun z hz => ?_
    rw [if_pos hz]
    exact mul_le_of_le_one_right (ordinaryLaw_nonneg hβ hs _ _) (hf _ _ hz).2

private theorem ordinary_swap_row (hβ : 0 ≤ β) (hs : Summable (G β))
    {f : Finset Site → Site → ℝ} (ht : ∀ P z, f (shiftCluster z P) z = f P 0)
    (P : Finset Site) :
    (∑' z, if (armSwap (P,z)).2 ∈ (armSwap (P,z)).1 then
      ordinaryLaw β 0 (armSwap (P,z)).1 * f (armSwap (P,z)).1 (armSwap (P,z)).2 else 0) =
      chi β * (palmLaw β 0 P * f P 0) := by
  let term := fun t : Finset Site × Site =>
    if t.2 ∈ t.1 then ordinaryLaw β 0 t.1 * f t.1 t.2 else 0
  have he (P : Finset Site) (z : Site) :
      term (armSwap (P,z)) = if 0 ∈ P then ordinaryLaw β z P * f P 0 else 0 := by
    have hm : -z ∈ shiftCluster (-z) P ↔ 0 ∈ P := by
      have he : 0 + (-z) ∈ shiftCluster (-z) P ↔ 0 ∈ P := Finset.mem_map' (shift (-z))
      simpa only [zero_add] using he
    have ho := ordinaryLaw_shift hβ z (-z) P
    rw [add_neg_cancel] at ho
    change (if -z ∈ shiftCluster (-z) P then
      ordinaryLaw β 0 (shiftCluster (-z) P) * f (shiftCluster (-z) P) (-z) else 0) = _
    simp only [hm,ho,ht]
  change (∑' z, term (armSwap (P,z))) = _
  simp only [he,palmLaw_eq_ordinary hβ]
  by_cases ho : 0 ∈ P
  · have hz (z) (h : z ∉ P) : ordinaryLaw β z P = 0 :=
      Classical.byContradiction fun hn => h (ordinaryLaw_root hβ hs z P hn)
    simp only [ho,if_true,tsum_mul_right,tsum_eq_sum hz,← mul_assoc]
    rw [mul_one_div_cancel (chi_pos hβ hs).ne',one_mul]
  · simp [ho]

private theorem permute_sum {X Y : Type*} {t : X × Y → ℝ} (e : (X × Y) ≃ (X × Y))
    (hs : Summable t) {f g : X → ℝ}
    (hr : ∀ x, ∑' y, t (x,y) = f x) (hq : ∀ x, ∑' y, t (e (x,y)) = g x) :
    (∑' x, f x) = ∑' x, g x := by
  have hn : Summable (fun p => t (e p)) := e.summable_iff.mpr hs
  exact (tsum_congr hr).symm.trans (hs.tsum_prod.symm.trans
    ((e.tsum_eq t).symm.trans (hn.tsum_prod.trans (tsum_congr hq))))

theorem ordinary_transport (hβ : 0 ≤ β) (hs : Summable (G β))
    {f : Finset Site → Site → ℝ} (hf : ∀ P z, z ∈ P → 0 ≤ f P z ∧ f P z ≤ 1)
    (ht : ∀ P z, f (shiftCluster z P) z = f P 0) :
    (∑' P, ordinaryLaw β 0 P * ∑ z ∈ P, f P z) =
      chi β * ∑' P, palmLaw β 0 P * f P 0 := by
  let term := fun t : Finset Site × Site =>
    if t.2 ∈ t.1 then ordinaryLaw β 0 t.1 * f t.1 t.2 else 0
  have hsum : Summable term := ordinary_transport_summable hβ hs hf
  have hr (P : Finset Site) :
      ∑' z, term (P,z) = ordinaryLaw β 0 P * ∑ z ∈ P, f P z := by
    rw [tsum_eq_sum (s := P) (fun z hz => if_neg hz),mul_sum]
    exact sum_congr rfl fun z hz => if_pos hz
  have hq (P) : ∑' z, term (armSwap (P,z)) = chi β * (palmLaw β 0 P * f P 0) :=
    ordinary_swap_row hβ hs ht P
  exact (permute_sum armSwap hsum hr hq).trans tsum_mul_left

end
end IsingLattice
