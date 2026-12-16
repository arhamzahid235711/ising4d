import Ising4D.formal.PriceNoise

/-!
# Finite losses in a deterministic band

The earlier factor f is still the unnormalised local two-source mass.
The side estimate uses the actual set of holes. The intersection
estimate discards a random set only in the additive error.
-/

namespace IsingLattice.Narrow
noncomputable section

open IsingCurrent Price Charges Ordered ConnectedHit Finset
open scoped Classical

variable {S : Finset Site} {β γ B I K Z ε : ℝ} {s M m N R d : ℕ}
  {a b : S} {j k : bonds S → ℝ} {h h₀ w w₀ : S → ℝ}
  {T V U L : Set S} {P : Finset Site}

theorem sumOutside (A : Set S) (F : S → ℝ) (U V : Set S) (ha : A = U \ V) :
    (∑ x ∈ A.toFinset, F x) = ∑ x ∈ U.toFinset, if x ∈ V then 0 else F x := by
  have he : A.toFinset = {v ∈ U.toFinset | v ∉ V} := by ext; simp [ha]
  rw [he,sum_filter]
  simp only [ite_not]

def sideEnvelope (S : Finset Site) (γ K E f : ℝ) (m : ℕ) (T V : Set S) (P : Finset Site) : ℝ :=
  K * (sideScore S γ m V P * f + E * visitScore S γ T P + visitScore S γ (T \ V) P)

def crossEnvelope (S : Finset Site) (γ K Z E f : ℝ) (N : ℕ) (T V : Set S) (P : Finset Site) : ℝ :=
  K^2 * (spinSum S γ T * (f * Z + E) + spinSum S γ (T \ V) + holeScore S γ N T P)

theorem side_envelope (g : MarkScale β γ B I s M m N R) (hK : RootBound γ K)
    (hs : Summable (G γ)) (hε : 0 ≤ ε)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ γ) (hk : ∀ e, 0 ≤ k e)
    (hh : PalmRule S γ h) (hw : PalmRule S γ w) (hh₀ : PalmRule S γ h₀) (hw₀ : PalmRule S γ w₀)
    (ha : l1 a.val ≤ 1) (ha' : spinRadius S a ≤ s) (hd : d ≤ s)
    (hU : U ⊆ T) (hp : ∀ v ∈ U, v.val ∈ P)
    (ht : ∀ v ∈ U, v ∈ V → MarkSite S γ M N R j k v ∧ ReverseAt S γ a v m ε ∧
      EarlierProduct S γ s m k a v h₀ ε ∧ localHoles S v m P ⊆ U)
    (he : ∀ A : Set S, A ⊆ {x | spinRadius S x ≤ s} →
      amount (spinGraph S) j w b A ≤ amount (spinGraph S) k w₀ b A) :
    sideLoss (spinGraph S) j a b h w U ≤
      sideEnvelope S γ K (firstBound B I ε s M m N R)
        (Price.localJ (spinGraph S) k a b h₀ w₀ (spinRadius S) d) m T V P := by
  have hJ := Price.localJ_nonneg (spinGraph S) k a b h₀ w₀ (spinRadius S) d hk hh₀.nonneg hw₀.nonneg
  have hv (v : S) : 0 ≤ G γ v.val * member v.val P :=
    mul_nonneg (G_nonneg g.lower _) (member_bounds _ _).1
  have h' := g.ordered (δ:=0) hs hε le_rfl hj hub hh hw hh₀ hw₀ ha' hd U V
    (fun v => localHoles S v m P) (fun v hu hz => by
      obtain ⟨q,z,p,hQ⟩ := ht v hu hz
      exact ⟨q,z,p,⟨hp _ hu,by simp [hitRegion,radiusAt]⟩,hQ⟩)
    (fun A hA => by rw [add_zero]; exact he A hA)
  rw [add_zero] at h'
  have h₁ : remoteRow S γ a m U V (fun v => localHoles S v m P) ≤ K * sideScore S γ m V P := by
    unfold remoteRow sideScore
    rw [← sum_filter,mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (s:={v ∈ U.toFinset | v ∈ V})
      (t:=V.toFinset) (fun _ h => Set.mem_toFinset.mpr (mem_filter.mp h).2)
      (fun _ _ _ => mul_nonneg hK.pos.le (mul_nonneg (G_nonneg g.lower _)
        (score_bounds g.lower hs _ _ _).1)))
    refine sum_le_sum fun v hv' => ?_
    have hm := hp v (Set.mem_toFinset.mp (mem_filter.mp hv').1)
    rw [← mul_assoc]
    have hr := mul_le_mul_of_nonneg_right (hK.upper ha v.val) (score_bounds g.lower hs v m P).1
    simpa only [score,if_pos hm] using hr
  have h₂ (A : Set S) (ha' : A ⊆ U) (B' : Set S) (hb : A ⊆ B') :
      ∑ v ∈ A.toFinset, G γ (v.val-a.val) ≤ K * visitScore S γ B' P := by
    unfold visitScore
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (s:=A.toFinset) (t:=B'.toFinset)
      (fun _ h => Set.mem_toFinset.mpr (hb (Set.mem_toFinset.mp h))) (fun v _ _ =>
      mul_nonneg hK.pos.le (hv v)))
    refine sum_le_sum fun v h => ?_
    simpa only [member,if_pos (hp v (ha' (Set.mem_toFinset.mp h))),mul_one] using hK.upper ha v.val
  have h₃ : (∑ v ∈ U.toFinset, if v ∈ V then 0 else G γ (v.val-a.val)) ≤
      K * visitScore S γ (T \ V) P := by
    have hh' := h₂ (U \ V) Set.diff_subset (T \ V) (Set.diff_subset_diff_left hU)
    rw [sumOutside _ _ U V rfl] at hh'
    exact hh'
  apply h'.trans
  apply le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ hJ)
    (mul_le_mul_of_nonneg_right (h₂ U Set.Subset.rfl T hU) (g.first_nonneg hε))) h₃)
  unfold sideEnvelope
  exact le_of_eq (by ring)

theorem cross_envelope (g : MarkScale β γ B I s M m N R) (hK : RootBound γ K)
    (hs : Summable (G γ)) (hε : 0 ≤ ε) (hZ : 0 ≤ Z)
    (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ γ) (hk : ∀ e, 0 ≤ k e)
    (hh : PalmRule S γ h) (hw : PalmRule S γ w) (hh₀ : PalmRule S γ h₀) (hw₀ : PalmRule S γ w₀)
    (ha : l1 a.val ≤ 1) (hb : l1 b.val ≤ 1) (ha' : spinRadius S a ≤ s) (hd : d ≤ s)
    (hL : {x | spinRadius S x ≤ s} ⊆ L)
    (ht : ∀ v ∈ T, v ∈ V → ¬nearHole S v N P →
        PairInputs S γ s M m N R j k a b v h₀ w₀ L T ε)
    (hi : ∀ v ∈ V, pairInverse (markRef S γ v m) ≤ Z) :
    Price.between (spinGraph S) j a b h w L T ≤
      crossEnvelope S γ K Z (priceError B I ε s M m N R)
        (Price.localJ (spinGraph S) k a b h₀ w₀ (spinRadius S) d) N T V P := by
  let U := V ∩ {v | ¬nearHole S v N P}
  have hJ := Price.localJ_nonneg (spinGraph S) k a b h₀ w₀ (spinRadius S) d hk hh₀.nonneg hw₀.nonneg
  have h' := g.between hs hε hZ hj hub hk hh hw hh₀ hw₀ ha' hd hL U
    (fun v hv hu => ht v hv hu.1 hu.2) (fun v _ hu => hi v hu.1)
  have h₁ : (∑ v ∈ T.toFinset, pairLeg γ a.val b.val v.val) ≤ K^2 * spinSum S γ T := by
    rw [spinSum,mul_sum]
    exact sum_le_sum fun v _ => hK.pair ha hb v.val
  have h₂ : (∑ v ∈ T.toFinset, @ite ℝ (v ∈ U) (Classical.propDecidable _) 0 (pairLeg γ a.val b.val v.val)) ≤
      K^2 * (spinSum S γ (T \ V) + holeScore S γ N T P) := by
    rw [spinSum,sumOutside _ _ T V rfl,holeScore,← sum_add_distrib,mul_sum]
    refine sum_le_sum fun v _ => ?_
    have ht' := hK.pair ha hb v.val
    by_cases hv : v ∈ V <;> by_cases hn : nearHole S v N P <;>
      simp [U,hv,hn,holeTest] <;> linarith only [ht',pairLeg_nonneg g.lower a.val b.val v.val]
  apply h'.trans
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_right h₁
    (add_nonneg (mul_nonneg hJ hZ) (g.price_nonneg hε))) h₂)
  unfold crossEnvelope
  exact le_of_eq (by ring)

end
end IsingLattice.Narrow
