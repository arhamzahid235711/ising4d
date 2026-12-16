import Ising4D.formal.PriceWhole
import Ising4D.formal.Detnear

/-!
# A quantitative local inverse at all retained marks

The box of interest and temperature are fixed before the free volume
is taken large. The transferred bound is uniform over a prescribed
finite set of marks. A lower tail of exponent strictly larger than
one is the substantive hypothesis for the mean reciprocal.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent Price PalmEstimate Ordered Finset Filter Trail
open scoped Classical Topology

variable {β γ A B I K c a σ C δ : ℝ} {n m : ℕ}

theorem mark_inverse_finite (hp : PathScales β B I K n m) (hK : 0 ≤ K)
    (hn : n ≤ m) (hγ : 0 ≤ γ) (hs : Summable (G γ)) (hub : γ ≤ β)
    (S : Finset Site) (v : S) (hv : (box n).map (shift v.val) ⊆ S) :
    pairInverse (markRef S γ v m) ≤
      volumeReciprocal S γ v.val n + 2 * (K * pathProfile n m) := by
  have hh := weight_nonneg_palm (S := S) hγ hs
  have ha : radiusAt S v.val v ≤ n := by simp [radiusAt]
  have hrow (z : S) (_ : radiusAt S v.val z ≤ 2*m) :=
    terminal_cap_palm hγ hs (fun _ => γ) (fun _ => hγ) (fun _ => le_rfl)
      z (palmWeight S γ) le_rfl
  have hl := hp.two hn S v.val (fun _ => γ) (fun _ => hγ) (fun _ => hub)
    v ha ∅ ∅ (palmWeight S γ) (palmWeight S γ) hh hh hrow hrow
  rw [one_mul,one_mul] at hl
  rw [volumeReciprocal_in S hγ v n hv]
  exact pair_cut (spinGraph S) _ v _ _ n m ha (fun _ => hγ) hh (palm_row_le S hγ hs v)
    (by unfold pathProfile; positivity) hl

def meanReciprocal (γ : ℝ) (n : ℕ) : ℝ :=
  mean γ (fun P => (commonCount (box n) P)⁻¹)

theorem meanReciprocal_nonneg (hγ : 0 ≤ γ) (n : ℕ) : 0 ≤ meanReciprocal γ n :=
  tsum_nonneg fun P => mul_nonneg (commonLaw_nonneg hγ _ P)
    (inv_nonneg.mpr (commonCount_nonneg _ _))

theorem meanReciprocal_le (hγ : 0 ≤ γ) (hs : Summable (G γ))
    (ha : 0 < a) (hC : 0 ≤ C) (hσ : 1 < σ)
    (hT : ∀ x : ℝ, 0 < x → small γ (box n) x ≤ C*(x/a)^σ) :
    meanReciprocal γ n ≤ momentBudget C 1 σ / a := by
  have hh := common_inverse hγ hs n ha hC zero_le_one hσ hT
  apply (le_div_iff₀ ha).mpr
  unfold meanReciprocal mean
  rw [← tsum_mul_right]
  apply le_trans _ hh
  apply le_of_eq
  refine tsum_congr fun P => ?_
  dsimp only
  rw [Real.rpow_one,div_eq_mul_inv]
  ring

theorem mark_inverse_eventually (hp : PathScales β B I K n m) (hK : 0 ≤ K)
    (hn : n ≤ m) (hγ : 0 ≤ γ) (hs : Summable (G γ)) (hub : γ ≤ β)
    (V : Finset Site) (hδ : 0 < δ) :
    ∀ᶠ S : Finset Site in atTop, ∀ v : S, v.val ∈ V →
      pairInverse (markRef S γ v m) ≤ meanReciprocal γ n + 2*(K*pathProfile n m) + δ := by
  have he : ∀ᶠ S : Finset Site in atTop, ∀ v ∈ V,
      (box n).map (shift v) ⊆ S ∧ volumeReciprocal S γ v n ≤ meanReciprocal γ n + δ := by
    refine (eventually_all_finset V).mpr fun v _ => ?_
    refine (eventually_ge_atTop ((box n).map (shift v))).and ?_
    exact ((volumeReciprocal_tendsto hγ hs v n).eventually
      (gt_mem_nhds (lt_add_of_pos_right (meanReciprocal γ n) hδ))).mono fun _ h => h.le
  filter_upwards [he] with S h v hv
  obtain ⟨hi,hv'⟩ := h v.val hv
  apply (mark_inverse_finite hp hK hn hγ hs hub S v hi).trans
  linarith only [hv']

/-- Uniform in the temperature and the two radii. The volume threshold
may depend on all the displayed fixed quantities, including V. -/
theorem local_inverse_from_tail (h : SharpEnvelope β A B c)
    (hI : 0 ≤ I) (hIR : InfraredMajorant β I) :
    ∃ K : ℝ, 0 < K ∧ ∀ n m : ℕ, 0 < n → n ≤ m →
      ∀ γ : ℝ, 0 ≤ γ → γ ≤ β → Summable (G γ) →
      ∀ a σ C : ℝ, 0 < a → 1 < σ → 0 ≤ C →
      (∀ x : ℝ, 0 < x → small γ (box n) x ≤ C*(x/a)^σ) →
      ∀ (V : Finset Site) (δ : ℝ), 0 < δ →
      ∀ᶠ S : Finset Site in atTop, ∀ v : S, v.val ∈ V →
        pairInverse (markRef S γ v m) ≤ momentBudget C 1 σ / a +
          2*(K*pathProfile n m) + δ := by
  obtain ⟨K,hK,hp⟩ := uniform_pathScales h hI hIR
  refine ⟨K,hK,?_⟩
  intro n m hn hnm γ hγ hub hs a σ C ha hσ hC hT V δ hδ
  filter_upwards [mark_inverse_eventually (hp n m hn hnm) hK.le hnm hγ hs hub V hδ] with S hh v hv
  exact (hh v hv).trans (add_le_add (add_le_add
    (meanReciprocal_le hγ hs ha hC hσ hT) le_rfl) le_rfl)

end
end IsingLattice
