import Ising4D.formal.FrozenArm
import Ising4D.formal.PalmDraw

/-!
# Coupled observations of two independent starred arms

Telescoping acts on the two unnormalised integrals. The test need not
be a product of one-arm functions. The same finite-volume threshold
works for all admissible profiles and masks.
-/

namespace IsingLattice.Temperature
noncomputable section
open IsingCurrent IsingCurrent.Hellinger CurrentSwitch Finset Real Filter Cylinder
open scoped Classical Topology

variable {S : Finset Site} {m : ℕ} {β β' ε Z : ℝ}

def starPair (S : Finset Site) (β : ℝ) (j : bonds S → ℝ) (X : Set S) (a b : S)
    (F : Counts (bonds S) → Counts (bonds S) → ℝ) :=
  starTest S β j X a (fun n => starTest S β j X b (F n))

theorem star_sub (β : ℝ) (j : bonds S → ℝ) (X : Set S) (a : S)
    (F H : Counts (bonds S) → ℝ) (hf : ∀ n, |F n| ≤ 1) (hh : ∀ n, |H n| ≤ 1) :
    starTest S β j X a (fun n => F n - H n) =
      starTest S β j X a F - starTest S β j X a H := by
  simp only [starTest,terminalObserve,observe_sub _ _ _ F H hf hh,mul_sub,sum_sub_distrib]

def PairAgreement (β β' : ℝ) (m : ℕ) (ε : ℝ) : Prop :=
  ∀ᶠ S : Finset Site in atTop,
    ∀ u X, Inner S m u X → ∀ a b : S, radiusAt S 0 a ≤ m → radiusAt S 0 b ≤ m →
    ∀ F : Counts (bonds S) → Counts (bonds S) → ℝ,
      PairObserves (insideCut S 0 m) (insideCut S 0 m) F → (∀ n l, |F n l| ≤ 1) →
      |starPair S β (profile u β) X a b F - starPair S β' (profile u β') X a b F| ≤ ε

theorem Agreement.pair (q : Agreement β β' m ε) (hβ : 0 ≤ β) (hs : Summable (G β))
    (hβ' : 0 ≤ β') (hs' : Summable (G β')) : PairAgreement β β' m (2*ε) := by
  filter_upwards [q] with S hS u X i a b ha hb F hf hF
  let f := fun t n => starTest S t (profile u t) X b (F n)
  have h₀ (n) : |f β n| ≤ 1 := star_bound hβ hs _ (i.bounded hβ) X b _ (hF n)
  have h₁ (n) : |f β' n| ≤ 1 := star_bound hβ' hs' _ (i.bounded hβ') X b _ (hF n)
  have hw : Observes (insideCut S 0 m) (f β) := by
    intro n n' hn
    have hh : F n = F n' := funext fun l => hf n l n' l hn (fun _ _ => rfl)
    simp only [f,hh]
  have hv (n) : Observes (insideCut S 0 m) (F n) :=
    fun l l' hl => hf n l n l' (fun _ _ => rfl) hl
  have h₂ := hS u X i a ha 1 zero_le_one (f β) hw h₀
  have h₃ (n) : |f β n - f β' n| ≤ 1*ε :=
    hS u X i b hb 1 zero_le_one (F n) (hv n) (hF n)
  have ht := star_bound hβ' hs' _ (i.bounded hβ') X a _ h₃
  rw [star_sub _ _ _ _ _ _ h₀ h₁] at ht
  exact (abs_sub_le _ _ _).trans ((add_le_add h₂ ht).trans_eq (by ring))

theorem unmodified (S : Finset Site) (m : ℕ) : Inner S m (fun _ => 1) ∅ :=
  ⟨fun _ => ⟨zero_le_one,le_rfl⟩,Set.empty_subset _,fun _ _ => rfl⟩

theorem full_profile (S : Finset Site) (β : ℝ) :
    profile (fun _ : bonds S => 1) β = fun _ => β := funext fun _ => mul_one _

/-- Full-graph one-arm transfer for signed tests of all observed counts. -/
theorem Agreement.arm (q : Agreement β β' m ε) (hβ : 0 ≤ β) (hs : Summable (G β))
    (hβ' : 0 ≤ β') (hs' : Summable (G β')) {H : Finset Edge} (ho : Local H 0 m)
    (F : Counts H → ℝ) (hf : ∀ n, |F n| ≤ 1) :
    |(armWeights hβ hs 0 H).avg (fun p => F p.2) -
      (armWeights hβ' hs' 0 H).avg (fun p => F p.2)| ≤ ε := by
  have h := windowDraw_tendsto hβ hs H (fun _ => F) F (fun _ => hf)
    (fun _ => tendsto_const_nhds)
  have h' := windowDraw_tendsto hβ' hs' H (fun _ => F) F (fun _ => hf)
    (fun _ => tendsto_const_nhds)
  apply le_of_tendsto (h.sub h').abs
  filter_upwards [q,eventually_site 0,eventually_window H] with S hS h0 hw
  let a : S := ⟨0,h0⟩
  have ha : radiusAt S 0 a ≤ m := by simp [radiusAt,a]
  have ht := hS _ _ (unmodified S m) a ha 1 zero_le_one _ (ho.observes hw F)
    (fun n => hf (readCounts H S n))
  rw [one_mul,full_profile,full_profile] at ht
  rw [windowDraw_eq _ _ _ a rfl,windowDraw_eq _ _ _ a rfl]
  exact ht

theorem Agreement.arms (q : Agreement β β' m ε) (hβ : 0 ≤ β) (hs : Summable (G β))
    (hβ' : 0 ≤ β') (hs' : Summable (G β')) {l : ℕ} (hl : l ≤ m)
    (F : ObservedCounts (box l) → ObservedCounts (box l) → ℝ)
    (hf : ∀ n r, |F n r| ≤ 1) :
    |(armsWeights hβ hs 0 (box l)).avg (fun p => F p.1.2 p.2.2) -
      (armsWeights hβ' hs' 0 (box l)).avg (fun p => F p.1.2 p.2.2)| ≤ 2*ε := by
  let W := armWeights hβ hs 0 (Cylinder.window (box l))
  let V := armWeights hβ' hs' 0 (Cylinder.window (box l))
  let f := fun n => W.avg (fun a => F n a.2)
  let g := fun n => V.avg (fun a => F n a.2)
  have h₀ (n) : |f n| ≤ 1 := W.avg_abs (fun a => hf n a.2)
  have h₁ (n) : |g n| ≤ 1 := V.avg_abs (fun a => hf n a.2)
  have h₂ := q.arm hβ hs hβ' hs' (local_box hl) _ h₀
  have h₃ (a : Arm (Cylinder.window (box l))) : |f a.2 - g a.2| ≤ ε :=
    q.arm hβ hs hβ' hs' (local_box hl) _ (hf a.2)
  have ht := V.avg_diff (fun a => h₀ a.2) (fun a => h₁ a.2) h₃
  change |(W.prod W).avg (fun p => F p.1.2 p.2.2) - (V.prod V).avg (fun p => F p.1.2 p.2.2)| ≤ 2*ε
  rw [W.avg_prod W (F := fun p => F p.1.2 p.2.2) (fun p => hf p.1.2 p.2.2),
    V.avg_prod V (F := fun p => F p.1.2 p.2.2) (fun p => hf p.1.2 p.2.2)]
  exact (abs_sub_le _ _ _).trans ((add_le_add h₂ ht).trans_eq (by ring))

end
end IsingLattice.Temperature
