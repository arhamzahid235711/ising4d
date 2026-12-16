import Ising4D.formal.TrailScale

/-!
# A uniform local path bound on all finite reductions

This proves the three finite laws of the local path corollary at every
integer radius. The terminal weights need only satisfy the indicated
nonnegative row bound. In particular they may charge interior sites.
The homogeneous spin inputs refer to one common upper temperature.
-/

namespace IsingLattice

noncomputable section

open IsingCurrent Detector Trail Finset
open scoped Classical

variable {β γ A B I c K F H : ℝ} {n N M : ℕ}

theorem missMass_le {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (G : Bonds E V) (j : E → ℝ) (X : Set V) (a : V) (h : V → ℝ)
    (r : V → ℕ) (n N : ℕ) (hj : ∀ e, 0 ≤ j e) (hh : ∀ x, 0 ≤ h x) :
    missMass G j X a h r n N ≤ terminalRow G j X a h := by
  rw [missMass,terminalObserve_eq_sum,terminalRow_eq_sum]
  apply sum_le_sum
  intro x _
  rw [← observe_one]
  apply mul_le_mul_of_nonneg_left _ (terminalWeight_nonneg hh X a x)
  refine observe_mono _ _ _ hj (L := 1) (R := 1) ?_ (by simp) ?_
  · intro s; split <;> simp
  · intro s; split <;> simp

theorem missMass_mono {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (G : Bonds E V) (j : E → ℝ) (X : Set V) (a : V) (h : V → ℝ)
    (r : V → ℕ) (N : ℕ) (hj : ∀ e, 0 ≤ j e) (hh : ∀ x, 0 ≤ h x) (hn : n ≤ M) :
    missMass G j X a h r n N ≤ missMass G j X a h r M N := by
  simp only [missMass,terminalObserve_eq_sum]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (terminalWeight_nonneg hh X a x)
  refine observe_mono _ _ _ hj (L := 1) (R := 1) ?_ ?_ ?_
  · intro s; split <;> simp
  · intro s; split <;> simp
  · intro s
    split
    next h =>
      obtain ⟨z,hz,p,q⟩ := h
      rw [if_pos (show Miss G s a r M N from ⟨z,hz.trans hn,p,q⟩)]
    · split <;> simp

theorem pairMissMass_mono {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (G : Bonds E V) (j k : E → ℝ) (X Y : Set V) (a : V) (h l : V → ℝ)
    (r : V → ℕ) (N : ℕ) (hj : ∀ e, 0 ≤ j e) (hk : ∀ e, 0 ≤ k e)
    (hh : ∀ x, 0 ≤ h x) (hl : ∀ x, 0 ≤ l x) (hn : n ≤ M) :
    pairMissMass G j k X Y a h l r n N ≤ pairMissMass G j k X Y a h l r M N := by
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (terminalWeight_nonneg hh X a x) (terminalWeight_nonneg hl Y a y))
  refine pairW_mono _ _ _ _ _ hj hk (eventTest_bound _) (eventTest_bound _) ?_
  intro s t _ _
  unfold eventTest
  split
  next h =>
    obtain ⟨z,hz,p,q⟩ := h
    rw [if_pos (show Miss G (s+t) a r M N from ⟨z,hz.trans hn,p,q⟩)]
  · split <;> simp

theorem PathScales.one (hs : PathScales β B I K n N) (hn : n ≤ N)
    (S : Finset Site) (o : Site) (j : bonds S → ℝ) (hj : ∀ e, 0 ≤ j e)
    (hub : ∀ e, j e ≤ β) (a : S) (ha : radiusAt S o a ≤ n) (X : Set S)
    (h : S → ℝ) (hh : ∀ x, 0 ≤ h x)
    (hx : ∀ z, radiusAt S o z ≤ 2*N → terminalRow (spinGraph S) j ∅ z h ≤ F) :
    missMass (spinGraph S) j X a h (radiusAt S o) n N ≤ F * (K * pathProfile n N) := by
  have hr := (terminalRow_mono (spinGraph S) j j ∅ X a h hj le_rfl
    (Set.empty_subset X) hh).trans (hx a (by omega))
  have hF := (terminalRow_nonneg (spinGraph S) j X a h hj hh).trans hr
  rcases hs with hs|⟨M,U,m,hM,h₈,g,f,hN,hm,hcost⟩
  · exact ((missMass_le _ _ _ _ _ _ _ _ hj hh).trans hr).trans
      (le_mul_of_one_le_right hF hs)
  · apply (missMass_mono _ _ _ _ _ _ _ hj hh (hM.trans g.lt.le)).trans
    exact (detnear_single f hN hm S o j j hj le_rfl hub a (by omega) X h hh hF hx).trans
      (mul_le_mul_of_nonneg_left ((localPathRate_le_pair g f hN).trans hcost) hF)

theorem PathScales.two (hs : PathScales β B I K n N) (hn : n ≤ N)
    (S : Finset Site) (o : Site) (j : bonds S → ℝ) (hj : ∀ e, 0 ≤ j e)
    (hub : ∀ e, j e ≤ β) (a : S) (ha : radiusAt S o a ≤ n) (X Y : Set S)
    (h l : S → ℝ) (hh : ∀ x, 0 ≤ h x) (hl : ∀ y, 0 ≤ l y)
    (hx : ∀ z, radiusAt S o z ≤ 2*N → terminalRow (spinGraph S) j ∅ z h ≤ F)
    (hy : ∀ z, radiusAt S o z ≤ 2*N → terminalRow (spinGraph S) j ∅ z l ≤ H) :
    pairMissMass (spinGraph S) j j X Y a h l (radiusAt S o) n N ≤
      F * H * (K * pathProfile n N) := by
  have hr := (terminalRow_mono (spinGraph S) j j ∅ X a h hj le_rfl
    (Set.empty_subset X) hh).trans (hx a (by omega))
  have ht := (terminalRow_mono (spinGraph S) j j ∅ Y a l hj le_rfl
    (Set.empty_subset Y) hl).trans (hy a (by omega))
  have hF := (terminalRow_nonneg (spinGraph S) j X a h hj hh).trans hr
  have hl' := terminalRow_nonneg (spinGraph S) j Y a l hj hl
  have hH := hl'.trans ht
  rcases hs with hs|⟨M,U,m,hM,h₈,g,f,hN,hm,hcost⟩
  · exact ((pairMissMass_le _ _ _ _ _ _ _ _ _ _ _ hj hj hh hl).trans
      (mul_le_mul hr ht hl' hF)).trans (le_mul_of_one_le_right (mul_nonneg hF hH) hs)
  · apply (pairMissMass_mono _ _ _ _ _ _ _ _ _ _ hj hj hh hl hM).trans
    exact (detnear_pair g f hN hm S o j j hj hub hj hub (fun _ _ => rfl)
      a (by omega) X Y h l hh hl hF hH hx hy).trans
      (mul_le_mul_of_nonneg_left hcost (mul_nonneg hF hH))

theorem PathScales.supplement (hs : PathScales β B I K n N) (hn : n ≤ N)
    (S : Finset Site) (o : Site) (j : bonds S → ℝ) (hj : ∀ e, 0 ≤ j e)
    (hub : ∀ e, j e ≤ β) (a : S) (ha : radiusAt S o a ≤ n) (X : Set S)
    (h : S → ℝ) (hh : ∀ x, 0 ≤ h x)
    (hx : ∀ z, radiusAt S o z ≤ 2*N → terminalRow (spinGraph S) j ∅ z h ≤ F) :
    supplementedMiss S o j X a h n N ≤ F * (K * pathProfile n N) := by
  rw [supplementedMiss_eq]
  simpa only [mul_one] using hs.two hn S o j hj hub a ha X ∅ h
    (fun y => if y = a then 1 else 0) hh (by intro y; by_cases h : y = a <;> simp [h])
    hx (fun z _ => point_row S j hj a z)

/-- Full-lattice terminal row, including summability. -/
def RowBound (γ : ℝ) (o : Site) (N : ℕ) (h : Site → ℝ) (F : ℝ) : Prop :=
  (∀ x, 0 ≤ h x) ∧ ∀ z, maxRadius (z-o) ≤ 2*N →
    ∃ u : ℝ, u ≤ F ∧ HasSum (fun y => G γ (y-z) * h y) u

theorem RowBound.finite {o : Site} {h : Site → ℝ} (ht : RowBound γ o N h F) (hγ : 0 ≤ γ)
    (S : Finset Site) (j : bonds S → ℝ) (hj : ∀ e, 0 ≤ j e) (hub : ∀ e, j e ≤ γ)
    (z : S) (hz : radiusAt S o z ≤ 2*N) :
    terminalRow (spinGraph S) j ∅ z (fun y => h y.val) ≤ F := by
  obtain ⟨u,hu,h'⟩ := ht.2 z.val hz
  exact (ambient_row_le hγ S j hj hub ∅ z h ht.1 h').trans hu

/-- Uniform version of all three conclusions. K is independent of the
volume, reductions, temperatures up to β, radii and weight choices.
A site deletion is represented by a mask and vanishing incident couplings. -/
theorem detnear (h : SharpEnvelope β A B c) (hI : 0 ≤ I) (hIR : InfraredMajorant β I) :
    ∃ K : ℝ, 0 < K ∧ ∀ n N : ℕ, 0 < n → n ≤ N →
      ∀ γ : ℝ, 0 ≤ γ → γ ≤ β → ∀ (S : Finset Site) (o : Site) (j : bonds S → ℝ),
      (∀ e, 0 ≤ j e) → (∀ e, j e ≤ γ) → ∀ a : S, radiusAt S o a ≤ n →
      ∀ (X Y : Set S) (f l : Site → ℝ) (F H : ℝ),
      RowBound γ o N f F → RowBound γ o N l H →
      missMass (spinGraph S) j X a (fun x => f x.val) (radiusAt S o) n N ≤
        F * (K * pathProfile n N) ∧
      supplementedMiss S o j X a (fun x => f x.val) n N ≤ F * (K * pathProfile n N) ∧
      pairMissMass (spinGraph S) j j X Y a (fun x => f x.val) (fun y => l y.val)
        (radiusAt S o) n N ≤ F * H * (K * pathProfile n N) := by
  obtain ⟨K,hK,hs⟩ := uniform_pathScales h hI hIR
  refine ⟨K,hK,?_⟩
  intro n N hn hN γ hγ hβ S o j hj hub a ha X Y f l F H hf hl
  have hsc := hs n N hn hN
  have hb (e) := (hub e).trans hβ
  have hx := hf.finite hγ S j hj hub
  have hy := hl.finite hγ S j hj hub
  exact ⟨hsc.one hN S o j hj hb a ha X _ (fun _ => hf.1 _) hx,
    hsc.supplement hN S o j hj hb a ha X _ (fun _ => hf.1 _) hx,
    hsc.two hN S o j hj hb a ha X Y _ _ (fun _ => hf.1 _) (fun _ => hl.1 _) hx hy⟩

end
end IsingLattice
