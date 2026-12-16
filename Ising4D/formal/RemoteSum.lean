import Ising4D.formal.RemoteLimit
import Ising4D.formal.ChargeMix

/-!
# Earlier price times an exterior inverse multiplicity

The local inverse depends on the actual Palm holes.  A cap is used
only for the mixing theorem.  The cost of removing it uses a second
moment under the original, unrestricted Palm law.
-/

namespace IsingLattice.Narrow

noncomputable section

open IsingCurrent Price Ordered Detector HitSquare ConnectedHit Charges
open Depleted Finset Filter
open scoped Classical Topology

variable {S : Finset Site} {γ Z M C δ : ℝ} {m l r : ℕ}

def sideScore (S : Finset Site) (γ : ℝ) (m : ℕ) (V : Set S) (P : Finset Site) : ℝ :=
  ∑ v ∈ V.toFinset, G γ v.val * score S γ v m P

def negMark (S : Finset Site) : S ↪ Site :=
  ⟨fun v => -v.val, fun _ _ h => Subtype.ext (neg_injective h)⟩

theorem side_dom (hγ : 0 ≤ γ) (hs : Summable (G γ))
    (m : ℕ) (V : Set S) (P : Finset Site) :
    0 ≤ sideScore S γ m V P ∧
    sideScore S γ m V P ≤ visits γ 0 (V.toFinset.map (negMark S)) P := by
  refine ⟨sum_nonneg fun v _ => mul_nonneg (G_nonneg hγ _) (score_bounds hγ hs _ _ _).1,?_⟩
  rw [visits,sum_map]
  refine sum_le_sum fun v _ => ?_
  simp only [negMark,Function.Embedding.coeFn_mk,sub_zero,neg_neg,G_neg hγ]
  exact mul_le_mul_of_nonneg_left (score_bounds hγ hs _ _ _).2 (G_nonneg hγ _)

theorem side_unit (hγ : 0 ≤ γ) (hs : Summable (G γ))
    (m : ℕ) (V : Set S) (P : Finset Site) :
    |sideScore S γ m V P| ≤ chi γ := by
  obtain ⟨hn,hu⟩ := side_dom hγ hs m V P
  exact (abs_of_nonneg hn).trans_le (hu.trans (visits_bounds hγ hs _ _ _).2)

theorem side_second (hγ : 0 ≤ γ) (hs : Summable (G γ)) (m : ℕ) (V : Set S) :
    (Cylinder.palmWeights hγ hs 0).avg (fun P => sideScore S γ m V P ^ 2) ≤
      6 * infiniteBubble γ ^ 2 := by
  let W := Cylinder.palmWeights hγ hs 0
  let K := V.toFinset.map (negMark S)
  change W.avg _ ≤ _
  have hb {f : Finset Site → ℝ} (hf : ∀ P, |f P| ≤ chi γ) (P) : |f P ^ 2| ≤ chi γ ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf P) 2
  have h₂ : W.avg (fun P => visits γ 0 K P ^ 2) ≤ 6*infiniteBubble γ ^ 2 :=
    visits_second hγ hs _ _
  apply le_trans _ h₂
  exact W.avg_le (hb (side_unit hγ hs m V)) (hb (visits_abs hγ hs 0 K)) fun P =>
    pow_le_pow_left₀ (side_dom hγ hs m V P).1 (side_dom hγ hs m V P).2 2

def spinSum (S : Finset Site) (γ : ℝ) (V : Set S) : ℝ := ∑ v ∈ V.toFinset, G γ v.val ^ 2

theorem side_score_avg (hγ : 0 ≤ γ) (hs : Summable (G γ)) (V : Set S)
    (hh : ∀ v ∈ V, (Cylinder.palmWeights hγ hs 0).avg (score S γ v m) ≤ G γ v.val * Z) :
    (Cylinder.palmWeights hγ hs 0).avg (sideScore S γ m V) ≤ spinSum S γ V * Z := by
  have hb (v : S) (P) : |G γ v.val * score S γ v m P| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (G_nonneg hγ _)]
    exact (mul_le_of_le_one_right (G_nonneg hγ _) (score_unit hγ hs _ _ _)).trans (G_le_one hγ _)
  unfold sideScore spinSum
  rw [sum_avg _ _ _ hb,sum_mul]
  refine sum_le_sum fun v hv => ?_
  rw [PalmWeights.avg_mul,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hh v (Set.mem_toFinset.mp hv)) (G_nonneg hγ _)

theorem score_exterior (v : S) (hd : l+m < maxRadius v.val) (P : Finset Site) :
    score S γ v m (P \ box l) = score S γ v m P := by
  have hu (x : S) (hx : x ∈ hitRegion S v.val m) : x.val ∉ box l := by
    intro h
    have h₁ := maxRadius_le.mpr h
    have h₂ : maxRadius (x.val-v.val) ≤ m := hx
    have h₃ := maxRadius_add_le (v.val-x.val) x.val
    rw [sub_add_cancel,maxRadius_symm] at h₃
    omega
  have he : localHoles S v m (P \ box l) = localHoles S v m P := by
    ext x
    change (x.val ∈ P \ box l ∧ x ∈ hitRegion S v.val m) ↔
      (x.val ∈ P ∧ x ∈ hitRegion S v.val m)
    rw [mem_sdiff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hu x h.2⟩,h.2⟩⟩
  simp [score,he,hu v (by simp [hitRegion,radiusAt])]

theorem side_exterior {V : Set S} (hd : ∀ v ∈ V, l+m < maxRadius v.val) (P : Finset Site) :
    sideScore S γ m V (P \ box l) = sideScore S γ m V P :=
  sum_congr rfl fun v hv => congrArg (_ * ·) (score_exterior v (hd v (Set.mem_toFinset.mp hv)) P)

theorem side_mixed (hγ : 0 ≤ γ) (hs : Summable (G γ)) {V : Set S}
    (hd : ∀ v ∈ V, l+m < maxRadius v.val)
    (hm : (Cylinder.palmWeights hγ hs 0).Split (fun P => box r ∩ P) (fun P => P \ box l) δ)
    {f : Finset Site → ℝ} (hM : 0 < M) (hC : 0 < C)
    (hf : ∀ P, 0 ≤ f P ∧ f P ≤ M) (hi : ∀ P, f (box r ∩ P) = f P)
    (hh : ∀ v ∈ V, (Cylinder.palmWeights hγ hs 0).avg (score S γ v m) ≤ G γ v.val * Z) :
    let W := Cylinder.palmWeights hγ hs 0
    W.avg (fun P => sideScore S γ m V P * f P) ≤
      W.avg f * (spinSum S γ V * Z) + M*C*δ + M/C*(6*infiniteBubble γ^2) := by
  let W := Cylinder.palmWeights hγ hs 0
  let Y := sideScore S γ m V
  have hY (P) : 0 ≤ Y P := (side_dom hγ hs _ _ _).1
  have hcap (P) : |min (Y P) C| ≤ C :=
    (abs_of_nonneg (le_min (hY P) hC.le)).trans_le (min_le_right _ _)
  have hb (P) := (abs_of_nonneg (hf P).1).trans_le (hf P).2
  have hn : 0 ≤ W.avg f := tsum_nonneg fun P => mul_nonneg (W.nonneg P) (hf P).1
  have h := split_product W hm hM hC hb hcap
  simp only [hi,Y,side_exterior hd] at h
  have hu := uncap W hC hn hY (side_unit hγ hs _ _) hb hM.le (side_second hγ hs _ _) h
  exact hu.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (side_score_avg hγ hs V hh) hn) le_rfl) le_rfl)

end
end IsingLattice.Narrow
