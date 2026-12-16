import Ising4D.formal.PriceUniform
import Ising4D.formal.FullAt
import Ising4D.formal.GestEdge

/-!
# From the band estimates to a terminal narrow step

The outer radius can be chosen after fixing the finite volume. For the
neighbouring roots the two orders of deletion are estimated separately.
Only the retained earlier price is symmetric in the roots.
-/

namespace IsingLattice.Narrow
noncomputable section

open IsingCurrent Price Gest Depleted Finset
open scoped Classical

variable {S : Finset Site} {β γ B I J θ η H u : ℝ}
  {a b p : S} {d r D R N l k L : ℕ}

theorem full_price_point (hγ : 0 ≤ γ) (hs : Summable (G γ)) (hub : γ ≤ β)
    (hl : 1 ≤ l) (hk : l ≤ k) (hd : k ≤ d)
    (h₁ : PathScales β B I J l k) (h₂ : PathScales β B I J k d)
    (hL : ∀ v : S, spinRadius S v ≤ L) (p : S)
    (ha : l1 a.val ≤ 1) (hb : l1 b.val ≤ 1) (hu : u ∈ Set.Icc (0:ℝ) γ)
    (r : ℕ) (P : Finset Site) :
    Gest.early γ p u a b d r P ≤
      oldTerm γ p (pullback S (Gest.inner r P)) (pullback S (far r P)) u a b +
      (Gest.joint γ p u a b r L P + Gest.joint γ p u b a r L P) +
      Gest.cross γ p u a b l L r L P + routeError J l k d := by
  have hx : pullback S (Gest.kept r L P) = pullback S (Gest.inner r P) := by
    ext x
    have h : x.val ∈ box L := maxRadius_le.mp (hL x)
    simp [pullback,Gest.kept,far,Charges.retain,h]
  have hz : pullback S (middle r L P) = pullback S (far r P) := by
    ext x
    have h : x.val ∈ box L := maxRadius_le.mp (hL x)
    simp [pullback,middle,far,Charges.retain,radialBand,h]
  have ht : {x : S | l < spinRadius S x ∧ spinRadius S x ≤ L} =
      {x | l < spinRadius S x} := by ext x; simp [hL x]
  let j := strength γ p u (Gest.inner r P)
  let h := mask γ a (Gest.inner r P)
  let w := mask γ b (Gest.inner r P)
  have hj := strength_nonneg hγ hu.1 p (Gest.inner r P)
  have hh := mask_rule hγ hs a (Gest.inner r P)
  have hw := mask_rule hγ hs b (Gest.inner r P)
  have ha' : spinRadius S a ≤ l := (maxRadius_le_l1 _).trans (ha.trans hl)
  have hb' : spinRadius S b ≤ k := (maxRadius_le_l1 _).trans (hb.trans (hl.trans hk))
  have he := route_error_palm h₁ h₂ hγ hs hub hj (strength_le hγ hu.2 p _)
    hk hd ha' hb' hh hw
  have hu' := extend_full (spinGraph S) j a b h w (spinRadius S) l k d
    (ha'.trans hk) hd hj hh.nonneg hw.nonneg
  have hv := addcost (spinGraph S) j a b h w (pullback S (far r P)) hj hh.nonneg hw.nonneg
  simp only [Gest.joint,Gest.cross,strength,mask,hx,hz,ht]
  change Price.localJ (spinGraph S) j a b h w _ _ ≤ apart (spinGraph S) j a b h w _ +
    (sideLoss (spinGraph S) j a b h w _ + sideLoss (spinGraph S) j b a w h _) +
    Price.between (spinGraph S) j a b h w _ _ + _
  change detourError (spinGraph S) j a b h w _ _ _ _ ≤ _ at he
  linarith only [he,hu',hv]

theorem BandControl.full {hγ : 0 ≤ γ} {hs : Summable (G γ)}
    (g : BandControl S γ H θ η hγ hs D R N l r) (hub : γ ≤ β)
    (hl : 1 ≤ l) (hk : l ≤ k) (hd : k ≤ d)
    (h₁ : PathScales β B I J l k) (h₂ : PathScales β B I J k d)
    (hl' : infiniteBubble γ - bubble (G γ) l ≤ H)
    (hr' : infiniteBubble γ - bubble (G γ) r ≤ H) :
    FullAt γ (3*θ) (3*η + routeError J l k d) hγ hs d r D R S := by
  intro p hp a b ha hb u hu W
  let L := S.sup maxRadius + r+l+N
  have hL (v : S) : spinRadius S v ≤ L := by
    have h : maxRadius v.val ≤ S.sup maxRadius := le_sup v.property
    unfold L spinRadius
    omega
  have hc := g L L (by unfold L; omega) (by unfold L; omega)
    ((band_outside hγ hs S _ _).trans hr') ((band_outside hγ hs S _ _).trans hl') p hp
  have h := hc a b ha hb u hu
  have h' := (hc b a hb ha u hu).1
  rw [early_flip γ p u b a] at h'
  let f := fun P => oldTerm γ p (pullback S (Gest.inner r P)) (pullback S (far r P)) u a b
  have he : project W S f = W.avg f := by
    refine project_eq _ _ fun P => ?_
    have hf : pullback S (far r (S ∩ P)) = pullback S (far r P) := by
      ext x
      simp [pullback,far,Charges.retain,Charges.mem_earlier,x.property]
    simp only [f,hf,inner_project]
  have hv := project_mono W S (full_price_point hγ hs hub hl hk hd h₁ h₂ hL p ha hb hu r)
  rw [project_add,project_add,project_add,project_add,project_const,
    early_project,he,joint_project,joint_project,cross_project] at hv
  dsimp only [f,W] at hv
  dsimp only [W] at *
  linarith only [hv,h.1,h.2,h']

end
end IsingLattice.Narrow
