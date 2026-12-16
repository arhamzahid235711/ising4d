import Ising4D.formal.PriceAt

/-!
# Absolute discarded spin mass

Each radial boundary costs a constant times N/r. The first-coordinate
slab is charged to the same order, even for the outer unbounded region.
Weak legs and distant positions are estimated without conditioning.
-/

namespace IsingLattice.Narrow
noncomputable section

open Charges Finset
open scoped Classical

variable {γ I q : ℝ} {S : Finset Site} {D N r R A i : ℕ}

def stripBudget (I : ℝ) (N r : ℕ) := 3000 * I^2 * (1+(N:ℝ)) / r

def discardBudget (γ I q : ℝ) (N r A i : ℕ) :=
  stripBudget I N r + (I/(A:ℝ)^2 * chi γ + q/2*(81+625*(i:ℝ)+infiniteBubble γ))

theorem boundary_strip (hγ : 0 ≤ γ) (hIR : InfraredMajorant γ I)
    (hr : 0 < r) (hd : r ≤ D) (hn : N ≤ r) :
    Discard γ 0 (fun v => v ∈ radialBand D (D+N)) (1000*I^2*(N:ℝ)/r) := by
  have ht := discard_strip (a:=0) (W:=D) hγ hIR (hr.trans_le hd) (hn.trans hd)
    (by simp)
  intro K hk
  have hh : 0 < (D:ℝ) := Nat.cast_pos.mpr (hr.trans_le hd)
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  calc
    _ ≤ _ := ht K hk
    _ = 1000*I^2*(N:ℝ)/D := by field_simp; ring
    _ ≤ _ := by gcongr

theorem plane_strip (hγ : 0 ≤ γ) (hIR : InfraredMajorant γ I) (hr : 0 < r) (N : ℕ) :
    Discard γ 0 (fun v => v ∉ box r ∧ (v 0).natAbs ≤ N) (250*I^2*(2*(N:ℝ)+1)/r) := by
  intro K hk
  simpa only [poles,sub_zero,sq] using strip_tail hγ hIR hr K hk

theorem spinSum_map (S : Finset Site) (γ : ℝ) (V : Set S) :
    spinSum S γ V = poles γ 0 (V.toFinset.map (embedSites S)) := by
  simp only [spinSum,poles,sum_map,sub_zero,sq]
  rfl

theorem band_outside (hγ : 0 ≤ γ) (hs : Summable (G γ)) (S : Finset Site)
    (r R : ℕ) : spinSum S γ (band S r R) ≤ infiniteBubble γ - bubble (G γ) r := by
  rw [spinSum_map]
  set K := (band S r R).toFinset.map (embedSites S)
  have hK : ∀ v ∈ K, v ∉ box r := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
    have h : x ∈ band S r R := Set.mem_toFinset.mp hx
    exact fun h' => not_le_of_gt h.1 (maxRadius_le.mpr h')
  simpa only [poles,sub_zero,sq] using squared_outside hγ hs K hK

theorem band_inside (S : Finset Site) (γ : ℝ) (hr : r ≤ R) :
    spinSum S γ (band S r R) ≤ bubble (G γ) R - bubble (G γ) r := by
  rw [spinSum_map]
  set K := (band S r R).toFinset.map (embedSites S)
  have hK : ∀ v ∈ K, v ∉ box r ∧ v ∈ box R := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
    have h : x ∈ band S r R := Set.mem_toFinset.mp hx
    exact ⟨fun h' => not_le_of_gt h.1 (maxRadius_le.mpr h'),maxRadius_le.mp h.2⟩
  simpa only [poles,sub_zero,sq] using squared_band K hK hr γ

theorem band_discard (hγ : 0 ≤ γ) (hs : Summable (G γ)) (hIR : InfraredMajorant γ I)
    (hq : 0 ≤ q) (hr : 0 < r) (hn : N ≤ r) (hu : r+N ≤ R)
    (ha : 0 < A) (hi : A ≤ 2^i) (S : Finset Site) :
    spinSum S γ (band S r R \ good S γ q N A r R) ≤ discardBudget γ I q N r A i := by
  have h₁ := boundary_strip hγ hIR hr le_rfl hn
  have h₂ := boundary_strip hγ hIR hr (show r ≤ R-N by omega) hn
  have h₃ := plane_strip hγ hIR hr N
  have h₄ := discard_far hγ hs hIR 0 ha
  have h₅ := discard_weak hγ hs hq 0 hi
  have h := ((h₁.join h₂).join h₃).join (h₄.join h₅)
  rw [spinSum_map]
  apply le_trans (h _ ?_)
  · unfold discardBudget stripBudget
    apply add_le_add _ le_rfl
    have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
    field_simp
    apply div_le_div_of_nonneg_right _ hp.le
    linarith only [sq_nonneg I,mul_nonneg (sq_nonneg I) (Nat.cast_nonneg (α:=ℝ) N)]
  intro y hy
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
  have hh (U : Set S) (x : S) (h : x ∈ U.toFinset) : x ∈ U := Set.mem_toFinset.mp h
  have hx := hh _ _ hv
  change (_ ∨ _) ∨ _
  simp only [radialBand,mem_sdiff,← maxRadius_le,sub_zero]
  change ((maxRadius v.val ≤ r + N ∧ ¬maxRadius v.val ≤ r ∨
      maxRadius v.val ≤ R-N+N ∧ ¬maxRadius v.val ≤ R-N) ∨
      ¬maxRadius v.val ≤ r ∧ (v.val 0).natAbs ≤ N) ∨
      ¬maxRadius v.val ≤ A ∨ maxRadius v.val ≤ A ∧
        G γ v.val * (1+(maxRadius v.val:ℝ))^2 < q
  have h₀ : r < maxRadius v.val := hx.1.1
  have hR : maxRadius v.val ≤ R := hx.1.2
  by_cases h₁' : maxRadius v.val ≤ r+N
  · exact Or.inl (Or.inl (Or.inl ⟨h₁',by omega⟩))
  by_cases h₂' : maxRadius v.val + N ≤ R
  swap
  · exact Or.inl (Or.inl (Or.inr ⟨by omega,by omega⟩))
  by_cases h₃' : (v.val 0).natAbs ≤ N
  · exact Or.inl (Or.inr ⟨by omega,h₃'⟩)
  right
  by_cases hz : maxRadius v.val ≤ A
  · exact Or.inr ⟨hz,lt_of_not_ge fun hehe => hx.2 ⟨lt_of_not_ge h₁',h₂',lt_of_not_ge h₃',hz,hehe⟩⟩
  exact Or.inl hz

end
end IsingLattice.Narrow
