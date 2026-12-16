import Ising4D.formal.ChargeTemp
import Ising4D.formal.PalmMiss

/-!
# Temperature transfer for the actual marked-cluster price

First restrict the marked component to a larger detector. Its law
is a bounded test of two weighted current observations. Change the
temperature of those observations only after this localization. The
law with the new temperature is localized with its own miss bound.
-/

namespace IsingLattice.Charges
noncomputable section

open Finset Filter IsingCurrent CurrentSwitch Cylinder
open scoped Classical Topology

variable {β β' θ B I K δ ε : ℝ} {r l : ℕ} {D A H : Finset Site}

theorem inner_project (h : H ⊆ D) (A : Finset Site) (p : Arms D) :
    innerSet D A (innerData D H p.1,innerData D H p.2) =
      innerSet H A (project (window_mono h) p.1.2,project (window_mono h) p.2.2) := by
  ext z
  simp only [innerSet,mem_filter,innerData,visible_add,visible_join]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro hj U hu
    exact hj U fun e he hi => hu ⟨e.val,not_not.mp hi⟩ he (by simp)
  · intro hj U hu
    exact hj U fun e he _ => hu ⟨e.val,window_mono h e.property⟩ he (not_not.mpr e.property)

theorem inner_average (hβ : 0 ≤ β) (hs : Summable (G β)) (h : H ⊆ D) (A : Finset Site)
    (f : Finset Site → ℝ) (hf : ∀ P, |f P| ≤ 1) :
    (armsWeights hβ hs 0 D).avg
      (fun p => f (innerSet D A (innerData D H p.1,innerData D H p.2))) =
    (armsWeights hβ hs 0 H).avg (fun p => f (innerSet H A (p.1.2,p.2.2))) := by
  let F := fun n m : ObservedCounts H => f (innerSet H A (n,m))
  have hb (n m) : |F n m| ≤ 1 := hf _
  let g := fun n m : ObservedCounts D => F (project (window_mono h) n) (project (window_mono h) m)
  simp_rw [inner_project h]
  rw [arms_test hβ hs 0 D g (fun _ _ => hf _),arms_test hβ hs 0 H F hb]
  exact tsum_congr fun x => congrArg ((1 / chi β) * (1 / chi β) * ·)
    (pairTest_project hβ (window_mono h) _ _ F hb)

theorem localize_price (hβ : 0 ≤ β) (hs : Summable (G β))
    (A H : Finset Site) (f : Finset Site → ℝ) (hf : ∀ P, |f P| ≤ 1)
    (he : ∀ᶠ D : Finset Site in atTop, (armsWeights hβ hs 0 D).failure (innerMiss D A H) ≤ δ) :
    |(palmWeights hβ hs 0).avg (fun P => f (A ∩ P)) -
      (armsWeights hβ hs 0 H).avg (fun p => f (innerSet H A (p.1.2,p.2.2)))| ≤ 2*δ := by
  let y := (armsWeights hβ hs 0 H).avg (fun p => f (innerSet H A (p.1.2,p.2.2)))
  refine le_of_tendsto ((armComponent_limit hβ hs 0 (fun P => f (A ∩ P))
    (fun _ => hf _)).sub_const y).abs ?_
  filter_upwards [he,eventually_ge_atTop H] with D hD hh
  unfold y
  rw [← inner_average hβ hs hh A f hf]
  refine ((armsWeights hβ hs 0 D).avg_replace (fun _ => hf _) (fun _ => hf _)
    (E := innerMiss D A H) ?_).trans (mul_le_mul_of_nonneg_left hD (by norm_num))
  exact fun p hp => congrArg f (inner_correct D A H p hp)

theorem palm_temp (hβ : 0 ≤ β) (hs : Summable (G β)) (hβ' : 0 ≤ β')
    (hs' : Summable (G β')) (hp : PathScales θ B I K r l) (hr : r ≤ l)
    (hK : 0 ≤ K) (ht : β ≤ θ) (ht' : β' ≤ θ)
    (htv : ∀ f : ObservedCounts (box l) → ObservedCounts (box l) → ℝ,
      (∀ n m, |f n m| ≤ 1) →
      |(armsWeights hβ hs 0 (box l)).avg (fun p => f p.1.2 p.2.2) -
       (armsWeights hβ' hs' 0 (box l)).avg (fun p => f p.1.2 p.2.2)| ≤ ε)
    (f : Finset Site → ℝ) (hf : ∀ P, |f P| ≤ 1) :
    |(palmWeights hβ hs 0).avg (fun P => f (box r ∩ P)) -
      (palmWeights hβ' hs' 0).avg (fun P => f (box r ∩ P))| ≤
      ε + 4*(K*pathProfile r l) := by
  have hk : 0 ≤ K * pathProfile r l := by unfold pathProfile; positivity
  have h1 := localize_price hβ hs (box r) (box l) f hf
    (transfer_inner hβ hs hk (PathScales_miss hp hr hβ hs ht))
  have h2 := localize_price hβ' hs' (box r) (box l) f hf
    (transfer_inner hβ' hs' hk (PathScales_miss hp hr hβ' hs' ht'))
  have h3 := htv (fun n m => f (innerSet (box l) (box r) (n,m))) (fun _ _ => hf _)
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]

theorem w_temp (hβ : 0 ≤ β) (hs : Summable (G β)) (hβ' : 0 ≤ β')
    (hs' : Summable (G β')) (d : ℕ) (hp : PathScales θ B I K r l) (hr : r ≤ l)
    (hK : 0 ≤ K) (ht : β ≤ θ) (ht' : β' ≤ θ)
    (htv : ∀ f : ObservedCounts (box l) → ObservedCounts (box l) → ℝ,
      (∀ n m, |f n m| ≤ 1) →
      |(armsWeights hβ hs 0 (box l)).avg (fun p => f p.1.2 p.2.2) -
       (armsWeights hβ' hs' 0 (box l)).avg (fun p => f p.1.2 p.2.2)| ≤ ε)
    (hU : ∀ F ⊆ (↑(box r) : Set Site), |U β d F - U β' d F| ≤ δ) :
    |w β d r - w β' d r| ≤ δ + 16*β'*(ε + 4*(K*pathProfile r l)) := by
  have hu {γ : ℝ} (hg : 0 ≤ γ) (hg' : Summable (G γ)) (P : Finset Site) :
      |localPrice (U γ d) r P| ≤ 16*γ := by
    unfold localPrice
    rw [abs_of_nonneg (U_bounds hg hg' _ _).1]
    exact (U_bounds hg hg' _ _).2
  have h1 := (palmWeights hβ hs 0).avg_diff (hu hβ hs) (hu hβ' hs')
    (fun _ => hU _ Set.inter_subset_right)
  let f (P) := localPrice (U β' d) r P / (16*β')
  have hf (P) : |f P| ≤ 1 := by
    by_cases h0 : β' = 0
    · simp [f,h0]
    have hm : 0 < 16*β' := mul_pos (by norm_num) (lt_of_le_of_ne hβ' (Ne.symm h0))
    rw [show f P = _ / (16*β') from rfl,abs_div,abs_of_pos hm,div_le_iff₀ hm,one_mul]
    exact hu hβ' hs' P
  have he (P : Finset Site) : 16*β'*f (box r ∩ P) = localPrice (U β' d) r P := by
    unfold f
    rw [localPrice_inner]
    by_cases h0 : 16*β' = 0
    · have hn := hu hβ' hs' P
      rw [h0,abs_nonpos_iff] at hn
      rw [hn,zero_div,mul_zero]
    exact mul_div_cancel₀ _ h0
  have h2 := mul_le_mul_of_nonneg_left (palm_temp hβ hs hβ' hs' hp hr hK ht ht' htv f hf)
    (show 0 ≤ 16*β' by positivity)
  rw [← abs_of_nonneg (show 0 ≤ 16*β' by positivity),← abs_mul,mul_sub,
    ← PalmWeights.avg_mul,← PalmWeights.avg_mul] at h2
  simp_rw [he,abs_of_nonneg (show 0 ≤ 16*β' by positivity)] at h2
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)

end
end IsingLattice.Charges
