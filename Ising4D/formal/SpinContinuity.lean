import Ising4D.formal.BondCovariance
import Ising4D.formal.Response
import Ising4D.formal.EdgeSum
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform continuity of finite-volume spin products below a summable point

A bound for one spin product, independent of the surrounding volume, suffices
for passing to four-spin expressions when temperature and volume both vary.
-/

namespace IsingLattice
noncomputable section
open IsingCurrent CurrentSwitch Finset Filter
open scoped Topology

def restrictSource (S : Finset Site) (A : Bits Site) : Bits S := fun x => A x.val

def Supported (A : Bits Site) (P : Finset Site) : Prop := ∀ x ∉ P, A x = 0

theorem pad_restrict {S P : Finset Site} {A : Bits Site} (hA : Supported A P) (hp : P ⊆ S) :
    pad (embedSites S) (restrictSource S A) = A := by
  apply pad_eq _ _ _ (fun _ => rfl)
  exact fun v hv => hA v fun h => hv ⟨⟨v,hp h⟩,rfl⟩

theorem finiteCorr_restrict {S P : Finset Site} {A : Bits Site} (hA : Supported A P)
    (hp : P ⊆ S) (β : ℝ) :
    finiteCorr S β A = correlation (spinGraph S) (fun _ => β) (restrictSource S A) := by
  have h := finiteCorr_embed S β (restrictSource S A)
  rwa [pad_restrict hA hp] at h

def finiteSlope (S : Finset Site) (A : Bits Site) (t : ℝ) : ℝ :=
  let H := spinGraph S
  let a := restrictSource S A
  let R := correlation H (fun _ => t)
  ∑ e, (R (a + pair (H.left e) (H.right e)) - R a * R (pair (H.left e) (H.right e)))

theorem finiteCorr_hasDerivAt {S P : Finset Site} {A : Bits Site} (hA : Supported A P)
    (hp : P ⊆ S) (t : ℝ) :
    HasDerivAt (fun b => finiteCorr S b A) (finiteSlope S A t) t := by
  simp_rw [finiteCorr_restrict hA hp]
  have h := correlation_hasDerivAt (spinGraph S) (fun b _ => b) (fun _ => 1) t
    (fun _ => hasDerivAt_id' t) (restrictSource S A)
  simpa only [one_mul, finiteSlope] using h

theorem finiteSlope_nonneg (S : Finset Site) (A : Bits Site) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ finiteSlope S A t :=
  sum_nonneg fun _ _ => sub_nonneg.mpr (griffiths _ _ _ _ (fun _ => ht))

theorem finiteSlope_le (S : Finset Site) {P : Finset Site} {A : Bits Site}
    (hA : Supported A P) {t γ : ℝ} (ht : 0 ≤ t) (htg : t ≤ γ) (hs : Summable (G γ)) :
    finiteSlope S A t ≤ P.card * (4 * chi γ) := by
  let U := (univ : Finset S).filter fun x => x.val ∈ P
  have hU : ∀ x ∉ U, restrictSource S A x = 0 := by
    intro x hx
    exact hA _ fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hu : U.map (embedSites S) ⊆ P := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp hy).2
  have hg := ht.trans htg
  calc
    _ ≤ ∑ e : bonds S, ∑ x ∈ P, G γ (x - e.val.1) := by
      apply sum_le_sum
      intro e _
      apply (bond_covariance_le _ _ _ _ _ U (fun _ => ht) hU).trans
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => G_nonneg hg _))
      rw [sum_map]
      apply sum_le_sum
      intro x _
      rw [← finiteCorr_embed_pair]
      exact finiteCorr_pair_le S ht htg _ _
    _ ≤ _ := by
      rw [sum_comm]
      apply (sum_le_sum (s := P) fun x _ => bond_G_sum_le S hg hs x).trans
      simp

theorem finiteCorr_lipschitz {S P : Finset Site} {A : Bits Site} (hA : Supported A P)
    (hp : P ⊆ S) {γ : ℝ} (hs : Summable (G γ)) {x y : ℝ}
    (hx : x ∈ Set.Icc 0 γ) (hy : y ∈ Set.Icc 0 γ) :
    ‖finiteCorr S y A - finiteCorr S x A‖ ≤ P.card * (4 * chi γ) * ‖y-x‖ := by
  apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => finiteCorr S t A) (f' := finiteSlope S A)
    (fun t _ => (finiteCorr_hasDerivAt hA hp t).hasDerivWithinAt) _ (convex_Icc 0 γ) hx hy
  intro t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (finiteSlope_nonneg S A ht.1)]
  exact finiteSlope_le S hA ht.1 ht.2 hs

theorem finiteCorr_joint {β γ : ℝ} (hβ : 0 < β) (hbg : β < γ)
    (hs : Summable (G γ)) {P : Finset Site} {A : Bits Site} (hA : Supported A P) :
    Tendsto (fun p : Finset Site × ℝ => finiteCorr p.1 p.2 A)
      (atTop ×ˢ 𝓝 β) (𝓝 (freeCorr β A)) := by
  have ht : Tendsto (fun p : Finset Site × ℝ => finiteCorr p.1 β A)
      (atTop ×ˢ 𝓝 β) (𝓝 (freeCorr β A)) := (finiteCorr_tendsto hβ.le A).comp tendsto_fst
  have hd : Tendsto (fun p : Finset Site × ℝ => finiteCorr p.1 p.2 A - finiteCorr p.1 β A)
      (atTop ×ˢ 𝓝 β) (𝓝 0) := by
    have hb : Tendsto (fun p : Finset Site × ℝ => (P.card : ℝ) * (4 * chi γ) * ‖p.2-β‖)
        (atTop ×ˢ 𝓝 β) (𝓝 0) := by
      have h : Tendsto (@Prod.snd (Finset Site) ℝ) (atTop ×ˢ 𝓝 β) (𝓝 β) := tendsto_snd
      simpa using ((h.sub_const β).norm.const_mul ((P.card:ℝ) * (4 * chi γ)))
    apply squeeze_zero_norm' _ hb
    filter_upwards [(tendsto_fst.eventually (eventually_ge_atTop P)),
      tendsto_snd.eventually (Icc_mem_nhds hβ hbg)] with p hp hy
    exact finiteCorr_lipschitz hA hp hs ⟨hβ.le,hbg.le⟩ hy
  simpa only [sub_add_cancel, zero_add] using hd.add ht

theorem supported_pair (x y : Site) : Supported (pair x y) {x,y} := by
  intro v hv
  simp only [mem_insert, mem_singleton, not_or] at hv
  simp [pair, site, hv.1, hv.2]

theorem supported_add {A B : Bits Site} {P Q : Finset Site}
    (ha : Supported A P) (hb : Supported B Q) : Supported (A + B) (P ∪ Q) := by
  intro v hv
  simp only [mem_union, not_or] at hv
  simp [ha v hv.1, hb v hv.2]

theorem finiteJ_joint {β γ : ℝ} (hβ : 0 < β) (hbg : β < γ)
    (hs : Summable (G γ)) (a x b y : Site) :
    Tendsto (fun p : Finset Site × ℝ => finiteJ p.1 p.2 a x b y)
      (atTop ×ˢ 𝓝 β) (𝓝 (J β a x b y)) := by
  have h (v w : Site) := finiteCorr_joint hβ hbg hs (supported_pair v w)
  have h4 := finiteCorr_joint hβ hbg hs (supported_add (supported_pair a x) (supported_pair b y))
  exact ((((h a x).mul (h b y)).sub ((h a y).mul (h b x))).add
    (h4.sub ((h a b).mul (h x y)))).div_const 2

end
end IsingLattice
