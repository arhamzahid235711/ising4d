import Ising4D.formal.CutRates

/-!
# Three comparisons of single-current counts

The observation intervals are (n,N₁), (C.R,N₂) and (D.R,N₃).
Products of bounded functions of the two spatial restrictions of a
single current suffice, each with the same exterior reference root.
This module specialises the resulting joint comparisons to actual
free finite volumes and records each error multiplier.
-/

namespace IsingLattice.FreeEndpoint

noncomputable section

open IsingCurrent Detector Finset Filter IsingLattice.Endpoint
open scoped Topology

/-- s is the early disconnection radius. The first comparison can
read the larger box of radius n, containing all four roots. -/
structure Windows where
  C : Cut
  D : Cut
  s : ℕ
  n : ℕ
  N₁ : ℕ
  N₂ : ℕ
  N₃ : ℕ
  sn : s ≤ n
  n₁ : n ≤ N₁
  first : N₁ < C.m
  n₂ : C.R ≤ N₂
  middle : N₂ < D.m
  n₃ : D.R ≤ N₃

theorem Windows.inner (W : Windows) : W.n ≤ W.C.m := W.n₁.trans W.first.le

theorem through_cut (C : Cut) : C.l ≤ C.R :=
  C.lu.trans (C.uv.trans (C.vM.trans C.MR))

theorem Windows.early (W : Windows) : W.n ≤ W.C.R :=
  W.inner.trans (W.C.ml.le.trans (through_cut W.C))

theorem Windows.separated (W : Windows) : W.C.l ≤ W.D.m :=
  (through_cut W.C).trans (W.n₂.trans W.middle.le)

theorem Windows.nested (W : Windows) : W.C.R ≤ W.D.R :=
  W.n₂.trans (W.middle.le.trans (W.D.ml.le.trans (through_cut W.D)))

theorem Windows.late (W : Windows) : W.n ≤ W.N₃ :=
  W.early.trans (W.nested.trans W.n₃)

theorem Windows.first_late (W : Windows) : W.N₁ < W.D.m :=
  (W.first.trans W.C.ml).trans_le W.separated

/-- Three numerical comparisons, all before any conditioning. -/
structure Products (β δ : ℝ) (W : Windows) (S : Finset Site) (a z : S) : Prop where
  first : OneProduct (spinGraph S) (spinRadius S) (fun _ => β) (chi β)⁻¹ a z W.n W.N₁ δ
  middle : OneProduct (spinGraph S) (spinRadius S) (fun _ => β) (chi β)⁻¹ a z W.C.R W.N₂ δ
  last : OneProduct (spinGraph S) (spinRadius S) (fun _ => β) (chi β)⁻¹ a z W.D.R W.N₃ δ

/-- The reference law is rooted at the origin. -/
def ProductsAt (β δ : ℝ) (W : Windows) (x : Site) : Prop :=
  ∀ᶠ S : Finset Site in atTop, ∀ a z : S, a.val = x → z.val = 0 → Products β δ W S a z

def DetourAt (β t : ℝ) (W : Windows) (x : Site) : Prop :=
  ∀ᶠ S : Finset Site in atTop, ∀ a : S, a.val = x →
    detourMass (spinGraph S) (spinRadius S) (fun _ => β) (chi β)⁻¹ a W.C W.D ≤ t

structure Single (β δ t : ℝ) (W : Windows) (S : Finset Site) (a z : S) : Prop
    extends Products β δ W S a z where
  inner : spinRadius S a ≤ W.n
  missing : 1 - row (spinGraph S) (fun _ => β) (chi β)⁻¹ a ≤ δ
  path : detourMass (spinGraph S) (spinRadius S) (fun _ => β) (chi β)⁻¹ a W.C W.D ≤ t

/-- A list of scalar inequalities needed to absorb exceptional masses.
B is the coefficient in the softened spin estimate. I is the infrared
constant. Neither is a bubble observable. -/
structure Costs (β B I ε δ t : ℝ) (W : Windows) : Prop where
  earlier : Ready β B W.C
  later : Ready β B W.D
  pos : 0 < ε
  mix : 0 < δ
  compare : 64*δ ≤ (q β/2)*ε^2
  near : nearCost β I W.N₁ ≤ δ
  far : nearCost β I W.N₃ ≤ δ
  late : 2*crossRate B I W.D.m W.D.l + 8*δ ≤ ε/2
  bad : defectRate B I W.C W.D + 2*t ≤ (q β/2)*ε^2

variable {β B I ε δ t : ℝ} {W : Windows} {S : Finset Site} {a b c d z : S}

theorem row_eventually (hβ : 0 ≤ β) (hs : Summable (G β)) (hδ : 0 < δ) (x : Site) :
    ∀ᶠ S : Finset Site in atTop, ∀ a : S, a.val = x →
      1 - row (spinGraph S) (fun _ => β) (chi β)⁻¹ a ≤ δ := by
  have hm := finiteTotal_tendsto hβ x x _ (majorant_one (G_nonneg hβ) hs _)
  rw [limitTotal_one hβ hs] at hm
  filter_upwards [hm.eventually (lt_mem_nhds (show 1-δ < 1 by linarith))] with S hS
  rintro a rfl
  rw [finiteTotal_in S a a,total_rows] at hS
  have hn : 0 ≤ row (spinGraph S) (fun _ => β) (chi β)⁻¹ a :=
    sum_nonneg fun _ _ => mul_nonneg (inv_nonneg.mpr (chi_pos hβ hs).le)
      (correlation_nonneg _ _ _ fun _ => hβ)
  linarith only [hS,mul_le_of_le_one_right hn (row_bound hβ hs S a)]

theorem single_eventually (hβ : 0 ≤ β) (hs : Summable (G β)) (hδ : 0 < δ)
    (x : Site) (hx : maxRadius x ≤ W.n) (hp : ProductsAt β δ W x) (hd : DetourAt β t W x) :
    ∀ᶠ S : Finset Site in atTop, ∀ a z : S, a.val = x → z.val = 0 → Single β δ t W S a z := by
  filter_upwards [hp,hd,row_eventually hβ hs hδ x] with S hp' hd' hr
  intro a z ha hz
  exact ⟨hp' _ _ ha hz,by rwa [spinRadius,ha],hr _ ha,hd' _ ha⟩

theorem mix_cost (hβ : 0 ≤ β) (hs : Summable (G β))
    (ha : Single β δ t W S a z) (hb : Single β δ t W S b z)
    {u v : ℕ}
    (ha' : OneProduct (spinGraph S) (spinRadius S) (fun _ => β) (chi β)⁻¹ a z u v δ)
    (hb' : OneProduct (spinGraph S) (spinRadius S) (fun _ => β) (chi β)⁻¹ b z u v δ) :
    PairMix (spinGraph S) (spinRadius S) (fun _ => β) (chi β)⁻¹ a b u v (6*δ) := by
  have hw := inv_nonneg.mpr (chi_pos hβ hs).le
  have hr := row_bound hβ hs S
  have hp := pair_mix _ _ _ _ a b (fun _ => hβ) hw (hr a) (hr b)
    (OneProduct.toMix _ _ _ _ (fun _ => hβ) hw (hr a) (hr z) ha')
    (OneProduct.toMix _ _ _ _ (fun _ => hβ) hw (hr b) (hr z) hb')
  intro U F hu hf bu bf
  exact (hp U F hu hf bu bf).trans (by linarith only [ha.missing,hb.missing])

theorem move_cost (hβ : 0 ≤ β) (hs : Summable (G β))
    (ha : Single β δ t W S a z) (hb : Single β δ t W S b z)
    (hc : Single β δ t W S c z) (hd : Single β δ t W S d z) :
    PairMove (spinGraph S) (spinRadius S) (fun _ => β) (chi β)⁻¹ a b c d W.N₁ (8*δ) := by
  have hw := inv_nonneg.mpr (chi_pos hβ hs).le
  have hr := row_bound hβ hs S
  have one (x : S) (h : Single β δ t W S x z) :=
    OneProduct.toMove _ _ _ _ (fun _ => hβ) hw (hr x) (hr z) h.first
  have hp := pair_move _ _ _ _ a b c d (fun _ => hβ) hw (hr a) (hr b) (hr d)
    (OneMove.via _ _ _ _ (one a ha) (one c hc))
    (OneMove.via _ _ _ _ (one b hb) (one d hd))
  intro F hf bf
  exact (hp F hf bf).trans (by linarith only [ha.missing,hb.missing,hc.missing,hd.missing])

theorem first_unread (hβ : 0 ≤ β) (hs : Summable (G β)) (hIR : InfraredMajorant β I)
    (H : Costs β B I ε δ t W) (ha : Single β δ t W S a z) (hb : Single β δ t W S b z) :
    unread (spinGraph S) (spinRadius S) (fun _ => β) (chi β)⁻¹ a b W.N₁ ≤ 2*δ :=
  (unread_cost hβ hs hIR S a b W.N₁ (ha.inner.trans W.n₁) (hb.inner.trans W.n₁)).trans
    (mul_le_mul_of_nonneg_left H.near (by norm_num))

theorem last_unread (hβ : 0 ≤ β) (hs : Summable (G β)) (hIR : InfraredMajorant β I)
    (H : Costs β B I ε δ t W) (ha : Single β δ t W S a z) (hb : Single β δ t W S b z) :
    unread (spinGraph S) (spinRadius S) (fun _ => β) (chi β)⁻¹ a b W.N₃ ≤ 2*δ :=
  (unread_cost hβ hs hIR S a b W.N₃ (ha.inner.trans W.late) (hb.inner.trans W.late)).trans
    (mul_le_mul_of_nonneg_left H.far (by norm_num))
/-- All terms in the centred exterior covariance are moved, including
the unrestricted test and normalisation. -/
theorem moved_error (hβ : 0 ≤ β) (hs : Summable (G β)) (hIR : InfraredMajorant β I)
    (H : Costs β B I ε δ t W) (ha : Single β δ t W S a z) (hb : Single β δ t W S b z)
    (hc : Single β δ t W S c z) (hd : Single β δ t W S d z)
    (f : Site → ℝ) (hf : ∀ v, |f v| ≤ 1) :
    let O := Exterior (spinGraph S) (spinRadius S) W.C
    |cov (spinGraph S) (fun _ => β) (embedSites S) (chi β)⁻¹ a b O f -
      cov (spinGraph S) (fun _ => β) (embedSites S) (chi β)⁻¹ c d O f| ≤ ε^2 := by
  have hm := exterior_cov_move _ _ _ (embedSites S) _ (spinRadius_height S) W.C W.first
    (ha.inner.trans W.n₁) (hb.inner.trans W.n₁) (hc.inner.trans W.n₁) (hd.inner.trans W.n₁)
    (fun _ => hβ) (full_mass_bound hβ hs S a b) (full_mass_bound hβ hs S c d)
    (move_cost hβ hs ha hb hc hd) f hf
  apply hm.trans
  have hq : q β/2 ≤ 1 := by linarith only [q_le_one hβ hs]
  linarith only [H.mix,H.compare,mul_le_of_le_one_left (sq_nonneg ε) hq,
    first_unread hβ hs hIR H ha hb,first_unread hβ hs hIR H hc hd]

/-- This later-event estimate is shared by both laws. The only required
connection mass is at the separated pair c,d. -/
theorem moved_later (hβ : 0 ≤ β) (hs : Summable (G β)) (hB : 0 ≤ B) (hI : 0 ≤ I)
    (hIR : InfraredMajorant β I) (H : Costs β B I ε δ t W)
    (ha : Single β δ t W S a z) (hb : Single β δ t W S b z)
    (hc : Single β δ t W S c z) (hd : Single β δ t W S d z)
    (hfar : 1 - finiteApart β S c d (fun _ => 1) ≤ ε/2) :
    massAt (spinGraph S) (fun _ => β) (chi β)⁻¹ a b
      (Exterior (spinGraph S) (spinRadius S) W.D) ≤ ε := by
  have hu := later_rate hβ hs hB hI hIR W.D H.later S c d
  have hm := PairMove.masses _ _ _ _ (move_cost hβ hs ha hb hc hd) _
    (uses_exterior _ _ W.D W.N₁ W.first_late)
  linarith only [H.late,hfar,hu,(le_abs_self _).trans hm]

/-- One bound covers the near law with the early disconnection event
and the far law with the sure event. The floor q/2 is used before any
division by the survival. -/
theorem cut_cost (hβ : 0 ≤ β) (hs : Summable (G β)) (hB : 0 ≤ B) (hI : 0 ≤ I)
    (hIR : InfraredMajorant β I) (H : Costs β B I ε δ t W)
    (ha : Single β δ t W S a z) (hb : Single β δ t W S b z)
    (hc : Single β δ t W S c z) (hd : Single β δ t W S d z)
    (hfar : 1 - finiteApart β S c d (fun _ => 1) ≤ ε/2)
    (L : Event (bonds S)) {p : ℝ} (hp : q β/2 ≤ p)
    (hl : Uses (inside (spinGraph S) (spinRadius S) W.n) L)
    (hP : ∀ n m, Local (spinGraph S) (spinRadius S) W.C.R a b n m → L n m)
    (he : (L = sure ∧ p = 1) ∨ p = massAt (spinGraph S) (fun _ => β) (chi β)⁻¹ a b L)
    (hloss : massAt (spinGraph S) (fun _ => β) (chi β)⁻¹ a b L -
      finiteApart β S a b (fun _ => 1) ≤ p*ε)
    (f : Site → ℝ) (hf : ∀ v, |f v| ≤ 1) :
    cutError (spinGraph S) (spinRadius S) (fun _ => β) (embedSites S) (chi β)⁻¹ a b
      W.C W.D L p f ≤ 8*p*ε^2 := by
  have hp' := mul_le_mul_of_nonneg_right hp (sq_nonneg ε)
  have hq := q_pos hβ hs
  refine cutError_of_mix _ _ _ (embedSites S) _ (spinRadius_height S) W.C W.D W.nested
    W.N₁ W.N₂ W.N₃ W.first W.middle (ha.inner.trans W.n₁) (hb.inner.trans W.n₁)
    (ha.inner.trans W.late) (hb.inner.trans W.late) (fun _ => hβ)
    (full_mass_bound hβ hs S a b) L W.early hl (δ₁ := 6*δ)
    (le_trans (by positivity) hp) H.pos.le ?_ ?_ (moved_later hβ hs hB hI hIR H ha hb hc hd hfar)
    ?_ (mix_cost hβ hs ha hb ha.middle hb.middle) ?_ (mix_cost hβ hs ha hb ha.last hb.last) ?_ f hf
  · apply (bad_rate hβ hs hB hI hIR W.C W.D H.earlier H.later S a b).trans
    linarith only [ha.path,hb.path,H.bad,hp']
  · rw [finiteApart_in hβ S a b] at hloss
    exact (local_loss _ _ _ (embedSites S) _ a b (fun _ => hβ) L W.C.R hP).trans hloss
  · exact he.imp_right fun h => ⟨h,mix_cost hβ hs ha hb ha.first hb.first,by
      linarith only [H.mix,H.compare,hp',first_unread hβ hs hIR H ha hb]⟩
  · linarith only [H.mix,H.compare,hp']
  · linarith only [H.mix,H.compare,hp',last_unread hβ hs hIR H ha hb]
/-- The finite two-cut estimate keeps the early mass as the multiplier
of every separated-root error. Only the first local loss and the two
separated-root estimates remain to be supplied at these finite volumes. -/
theorem two_cut_volume (hβ : 0 ≤ β) (hs : Summable (G β)) (hB : 0 ≤ B) (hI : 0 ≤ I)
    (hIR : InfraredMajorant β I) (H : Costs β B I ε δ t W)
    (ha : Single β δ t W S a z) (hb : Single β δ t W S b z)
    (hc : Single β δ t W S c z) (hd : Single β δ t W S d z)
    (ha₀ : a.val = 0) (hp : q β/2 ≤ finiteLocalQ β b (box W.s) S)
    (hloss : finiteLocalQ β b (box W.s) S - finiteApart β S a b (fun _ => 1) ≤
      finiteLocalQ β b (box W.s) S * ε)
    (hfar : 1 - finiteApart β S c d (fun _ => 1) ≤ ε/2)
    (f : Site → ℝ) (hf : ∀ v, |f v| ≤ 1) (hv : |finiteCov β S c d f| ≤ ε^2) :
    |finiteCov β S a b f| ≤ 18 * finiteLocalQ β b (box W.s) S * ε^2 := by
  rw [finiteLocalQ_in β S W.s a b ha₀] at hp hloss ⊢
  rw [finiteCov_in hβ S c d] at hv
  rw [finiteCov_in hβ S a b]
  have hs' := W.sn.trans W.early
  have h₁ := cut_cost hβ hs hB hI hIR H ha hb hc hd hfar _ hp
    (uses_local _ _ W.s W.n a b W.sn) (local_early _ _ W.s W.C.R a b hs')
    (Or.inr rfl) hloss f hf
  have hq : q β/2 ≤ 1 := by linarith only [q_le_one hβ hs]
  have h₂ := cut_cost hβ hs hB hI hIR H hc hd hc hd hfar sure hq
    (uses_sure _) (fun _ _ _ => trivial) (Or.inl ⟨rfl,rfl⟩)
    (by
      rw [mass_sure _ _ (embedSites S)]
      linarith only [H.pos,hfar,full_mass_bound hβ hs S c d]) f hf
  have hm := moved_error hβ hs hIR H ha hb hc hd f hf
  have ht := two_cut _ _ _ (embedSites S) _ a b (spinRadius_height S) W.C W.D
    W.separated W.s hs' c d (ha.inner.trans W.inner) (hb.inner.trans W.inner)
    (hc.inner.trans W.inner) (hd.inner.trans W.inner) (fun _ => hβ) f hf hv
  have hn := (div_nonneg (q_pos hβ hs).le (by norm_num : (0:ℝ) ≤ 2)).trans hp
  exact (ht.trans (add_le_add h₁
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hm h₂) le_rfl) hn))).trans_eq (by ring)

end
end IsingLattice.FreeEndpoint
