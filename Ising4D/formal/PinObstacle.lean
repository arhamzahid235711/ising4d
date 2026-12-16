import Ising4D.formal.PinExtension

/-!
# Geometry of the displaced comparison

The old and the shorter hole sets agree on every edge tested at the
origin. The old graph is free near the displaced mark only on the
complement of an explicit obstruction in P. No probability has yet
been assigned to that obstruction.
-/

namespace IsingLattice.Charges
noncomputable section
open Finset IsingCurrent CurrentSwitch Price Detector ConnectedHit Narrow
open scoped Classical

variable {S : Finset Site} {γ u ε : ℝ} {r r' R s m M N l p A : ℕ}
  {a b z v : S} {F P : Set S}

theorem beforeMark_subset (z : S) (r : ℕ) (P : Set S) : beforeMark S z r P ⊆ P := by
  intro x hx
  exact Set.mem_toFinset.mp (mem_filter.mp hx.1).1

theorem beforeMark_cut (z : S) (P : Set S) (h : r' ≤ r) :
    cutHoles z (beforeMark S z r P) r' = beforeMark S z r' P := by
  ext x
  exact ⟨fun hx => ⟨hx.1.1,hx.2⟩,fun hx => ⟨⟨hx.1,le_trans hx.2 h⟩,hx.2⟩⟩

theorem rootMask_cut (hγ : 0 ≤ γ) (hu : u ∈ Set.Icc 0 γ) (hz : z.val = 0)
    (ha : l1 a.val ≤ 1) (hf : a ∉ F) (hr : r'+2 ≤ p) :
    RootMask S γ a (incidentStrength γ u z (cutHoles z F r')) (cutHoles z F r') p := by
  have hx : spinRadius S a ≤ 1 := (maxRadius_le_l1 _).trans ha
  have hm (x : S) (hx' : radiusAt S z.val x ≤ r'+1) : radiusAt S a.val x ≤ p := by
    rw [hz,radiusAt,sub_zero] at hx'
    exact (near_center hx x).trans (by unfold spinRadius; omega)
  refine ⟨hx,incidentStrength_nonneg hγ hu.1 z _,incidentStrength_le hγ hu.2 z _,?_,?_,
    fun h => hf h.1⟩
  · exact fun e he => incidentStrength_free γ u z F (le_refl (r'+1)) e (fun h => he (hm _ h))
  · exact fun x h => hm x ((show radiusAt S z.val x ≤ r' from h.2).trans (Nat.le_succ _))

theorem markSite_cut (hγ : 0 ≤ γ) (hu : u ∈ Set.Icc 0 γ) (hz : z.val = 0)
    (hF : F ⊆ P) (hr : M < r') (hv : N < spinRadius S v) (hR : R ≤ spinRadius S v)
    (hok : ¬pinObstacle P v.val N) :
    MarkSite S γ M N R (incidentStrength γ u z F)
      (incidentStrength γ u z (cutHoles z F r')) v := by
  refine ⟨incidentStrength_nonneg hγ hu.1 z _,
    incidentStrength_mono hγ hu.1 z (Set.inter_subset_left),
    incidentStrength_le hγ hu.2 z _,?_,?_,hR⟩
  · intro e he
    apply incidentStrength_agree
    rw [hz,radiusAt,sub_zero]
    exact lt_of_le_of_lt he hr
  · intro e he
    have h₀ : N < radiusAt S v.val z := by
      rw [radiusAt,hz,zero_sub,maxRadius_neg]
      exact hv
    have hl := he.le
    have hh := (radiusAt_height S v.val e).2.trans (Nat.succ_le_of_lt he)
    have hx : ¬incident (spinGraph S) F e := by
      rintro (h|h)
      · exact hok ⟨_,hF h,hl⟩
      · exact hok ⟨_,hF h,hh⟩
    have hz' : ¬incident (spinGraph S) {z} e := by
      simp only [incident,Set.mem_singleton_iff]
      rintro (h|h)
      · rw [h] at hl
        exact not_le_of_gt h₀ hl
      · rw [h] at hh
        exact not_le_of_gt h₀ hh
    simp [incidentStrength,eraseSites,eraseBonds,replaceOn,hx,incidentPath,hz']

theorem cut_inputs (hγ : 0 ≤ γ) (hu : u ∈ Set.Icc 0 γ) (hz : z.val = 0)
    (ha : l1 a.val ≤ 1) (hb : l1 b.val ≤ 1)
    (hF : F ⊆ P) (ha' : a ∉ F) (hb' : b ∉ F) (hr : M < r') (hv : l+N < spinRadius S v)
    (hR : R ≤ l) (hm : m ≤ N) (hd : s+2 ≤ p) (hp : r'+2 ≤ p) (hp' : p ≤ A)
    (hok : ¬pinObstacle P v.val N)
    (qa : LegAt S γ a v p A m ε) (qb : LegAt S γ b v p A m ε) :
    PairInputs S γ s M m N R (incidentStrength γ u z F)
      (incidentStrength γ u z (cutHoles z F r')) a b v
      (terminalWeight (palmWeight S γ) (cutHoles z F r') a)
      (terminalWeight (palmWeight S γ) (cutHoles z F r') b)
      {x | spinRadius S x ≤ l} {x | l < spinRadius S x} ε :=
  ⟨markSite_cut hγ hu hz hF hr (by omega) (by omega) hok,
    qa.forward.earlier (rootMask_cut hγ hu hz ha ha' hp) hd hp' qa.far,
    qb.forward.later (rootMask_cut hγ hu hz hb hb' hp) hd hp' qb.far,
    qa.reverse,qb.reverse,far_in_mark S v hv,far_mark_reads S v hv hm⟩

end
end IsingLattice.Charges
