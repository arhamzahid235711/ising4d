import Ising4D.formal.PriceTail
import Ising4D.formal.EarlyLimit

/-!
# The disconnection step on the free lattice

The full-graph case of the relative price has no hole-set average.
Take the volume limit at a fixed temperature with a fixed finite set
of retained marks. The cost of the complement stays visible. No power
law for susceptibility or lower bound on q enters this step.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent Price Detector ConnectedHit Finset Filter FreeEndpoint
open scoped Classical Topology

variable {S : Finset Site} {β γ B C ε K δ : ℝ} {s M m N R d l D W n : ℕ}

theorem localQ_price (γ : ℝ) (S : Finset Site) (d : ℕ) (a b : S) (ha : a.val = 0) :
    finiteLocalQ γ b.val (box d) S =
      Price.localJ (spinGraph S) (fun _ => γ) a b (palmWeight S γ) (palmWeight S γ) (spinRadius S) d := by
  rw [finiteLocalQ_in γ S d a b ha]
  simp only [massAt,Price.localJ,average,palmWeight,one_div,pow_two]
  rfl

theorem apart_price (hγ : 0 ≤ γ) (S : Finset Site) (a b : S) :
    finiteApart γ S a.val b.val (fun _ => 1) =
      apart (spinGraph S) (fun _ => γ) a b (palmWeight S γ) (palmWeight S γ) ∅ := by
  rw [finiteApart_in hγ S a b,apart,Triple.after_empty]
  simp only [IsingCurrent.Endpoint.apart,Ordered.pairSum,palmWeight,one_div,pow_two,mul_one]

/-- For each retained v these four comparisons may be obtained from
spin_product. Terminal units remain centred on the original root of
each pin, including when this is the nearest neighbour of zero. -/
def QProductsAt (γ : ℝ) (e : Site) (s m l : ℕ) (V : Finset Site) (ε : ℝ) : Prop :=
  ∀ᶠ S : Finset Site in atTop, ∀ a b : S, a.val = 0 → b.val = e →
    ∀ v : S, l < spinRadius S v → v.val ∈ V →
      EarlierProduct S γ s m (fun _ => γ) a v (palmWeight S γ) ε ∧
      LaterProduct S γ s m (fun _ => γ) b v (palmWeight S γ) ε ∧
      ReverseAt S γ a v m ε ∧ ReverseAt S γ b v m ε

theorem far_in_mark (S : Finset Site) (v : S) (hv : l+N < spinRadius S v)
    (x : S) (hx : spinRadius S x ≤ l) : N < radiusAt S v.val x := by
  have h := maxRadius_triangle 0 x.val v.val
  rw [sub_zero,sub_zero,maxRadius_symm v.val x.val] at h
  unfold radiusAt
  unfold spinRadius at *
  omega

theorem far_mark_reads (S : Finset Site) (v : S) (hv : l+N < spinRadius S v)
    (hm : m ≤ N) : ReadsMark S v m {x | l < spinRadius S x} :=
  fun x hx => lt_of_not_ge fun he => not_le_of_gt (far_in_mark S v hv x he) (hx.trans hm)

/-- The volume cutoff is taken last in all the single-current inputs. -/
theorem MarkScale.q_with_slack (g : MarkScale β γ B C s M m N R)
    (g₀ : PathScales β B C K n m) (g₁ : PathScales β B C K l D)
    (g₂ : PathScales β B C K D W) (hK : 0 ≤ K)
    (hs : Summable (G γ)) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (e : Site) (he : l1 e = 1) (hn : n ≤ m) (hd : d ≤ s) (hL : s ≤ l)
    (hl : l ≤ D) (hD : D ≤ W) (hR : R ≤ l)
    (V : Finset Site) (hV : ∀ v ∈ V, l < maxRadius v → l+N < maxRadius v)
    (hq : QProductsAt γ e s m l V ε) :
    qR γ e W - q γ ≤ pairTail γ 0 e l *
      (qR γ e d * (meanReciprocal γ n + 2*(K*pathProfile n m) + δ) +
        priceError B C ε s M m N R) + pairReject γ 0 e l V + routeError K l D W := by
  have hγ := g.lower
  let Z := meanReciprocal γ n + 2*(K*pathProfile n m) + δ
  have hZ : 0 ≤ Z := add_nonneg (add_nonneg (meanReciprocal_nonneg hγ _)
    (by unfold pathProfile; positivity)) hδ.le
  have ht := finiteApart_tendsto hγ 0 e _ (Endpoint.majorant_one (G_nonneg hγ) hs _)
  rw [sub_zero,limitApart_one hγ hs e he] at ht
  have hleft := (finiteLocalQ_tendsto hγ hs e (box W)).sub ht
  have hright := (((((finiteLocalQ_tendsto hγ hs e (box d)).mul_const Z).add_const
    (priceError B C ε s M m N R)).const_mul (pairTail γ 0 e l)).add_const
      (pairReject γ 0 e l V)).add_const (routeError K l D W)
  apply le_of_tendsto_of_tendsto hleft hright
  have hi := mark_inverse_eventually g₀ hK hn hγ hs g.upper V hδ
  filter_upwards [hq,hi,eventually_site 0,eventually_site e] with S hS hI h0 he'
  let a : S := ⟨0,h0⟩
  let b : S := ⟨e,he'⟩
  let u := palmWeight S γ
  have hu := PalmRule.full S hγ hs
  have ha : spinRadius S a ≤ s := by simp [spinRadius,a]
  have hb : spinRadius S b ≤ D :=
    (maxRadius_le_l1 e).trans (he.le.trans ((g.origin.small.pos.trans_le hL).trans_le hl))
  have hp (v : S) (hv : l < spinRadius S v) (hvv : v.val ∈ (V : Set Site)) :
      PairInputs S γ s M m N R (fun _ => γ) (fun _ => γ) a b v u u
        {z | spinRadius S z ≤ l} {z | l < spinRadius S z} ε := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hS a b rfl rfl v hv hvv
    have hfar : l+N < spinRadius S v := hV v.val hvv hv
    exact ⟨⟨fun _ => hγ,le_rfl,fun _ => le_rfl,fun _ _ => rfl,fun _ _ => rfl,
      hR.trans hv.le⟩,h₁,h₂,h₃,h₄,far_in_mark S v hfar,far_mark_reads S v hfar g.displaced.lt.le⟩
  have hbound := g.extend g₁ g₂ hs hε hZ (fun _ => hγ) (fun _ => le_rfl)
    (fun _ => hγ) hu hu hu hu ha hb hd hL hl hD (V : Set Site) hp (fun v _ hv => hI v hv)
  rw [← localQ_price γ S W a b rfl,← apart_price hγ,← localQ_price γ S d a b rfl] at hbound
  exact hbound


theorem qR_ge (hγ : 0 ≤ γ) (hs : Summable (G γ)) (e : Site) (he : l1 e = 1) (W : ℕ) :
    q γ ≤ qR γ e W := by
  rw [← qInfinity_eq hγ hs e he,qInfinity]
  exact ciInf_le (show BddBelow (Set.range (qR γ e)) by
    refine ⟨0,?_⟩
    rintro _ ⟨r,rfl⟩
    exact localQ_nonneg hγ e _) W

/-- Equation (qroughstep) with the earlier scale d, the target scale W
and the additive errors still explicit. The finite-volume slack is gone. -/
theorem MarkScale.qroughstep (g : MarkScale β γ B C s M m N R)
    (g₀ : PathScales β B C K n m) (g₁ : PathScales β B C K l D)
    (g₂ : PathScales β B C K D W) (hK : 0 ≤ K)
    (hs : Summable (G γ)) (hε : 0 ≤ ε)
    (e : Site) (he : l1 e = 1) (hn : n ≤ m) (hd : d ≤ s) (hL : s ≤ l)
    (hl : l ≤ D) (hD : D ≤ W) (hR : R ≤ l)
    (V : Finset Site) (hV : ∀ v ∈ V, l < maxRadius v → l+N < maxRadius v)
    (hq : QProductsAt γ e s m l V ε) :
    0 ≤ qR γ e W - q γ ∧
    qR γ e W - q γ ≤ pairTail γ 0 e l *
      (qR γ e d * (meanReciprocal γ n + 2*(K*pathProfile n m)) +
        priceError B C ε s M m N R) + pairReject γ 0 e l V + routeError K l D W := by
  refine ⟨sub_nonneg.mpr (qR_ge g.lower hs e he W),?_⟩
  have hδ : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := (((((hδ.const_add (meanReciprocal γ n + 2*(K*pathProfile n m))).const_mul
    (qR γ e d)).add_const (priceError B C ε s M m N R)).const_mul
    (pairTail γ 0 e l)).add_const (pairReject γ 0 e l V)).add_const (routeError K l D W)
  rw [add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with δ hδ'
  exact g.q_with_slack g₀ g₁ g₂ hK hs hε hδ' e he hn hd hL hl hD hR V hV hq

end
end IsingLattice
