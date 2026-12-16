import Ising4D.formal.FoldLattice

/-!
# Deterministic price at a single face

The infimum over cuts inside B is a minimum independent of the
ambient volume T. Compare it with a folded expectation only when
the origin is dry. This costs exactly the factor 1-G_T(0,R0).
-/

namespace IsingLattice.FoldCut
open IsingCurrent CurrentSwitch Finset Filter
open scoped Classical Topology
noncomputable section

variable {B T : Finset Site} {β : ℝ} {r : Mirror T}
  (D : Folding (spinGraph T) r)

theorem dry_sum_le {ι : Type} [Fintype ι] (hβ : 0 ≤ β) (a : T)
    (hb : D.balanced (fun _ => β)) (ha : 0 ≤ r.height a) (x y : ι → T)
    (hx : ∀ i, 0 ≤ r.height (x i)) (hy : ∀ i, 0 ≤ r.height (y i))
    (m : ℝ) (hm : ∀ n, ¬ D.touch n a → m ≤ ∑ i, wetPrice D β a (x i) (y i) n) :
    m * (1 - correlation (spinGraph T) (fun _ => β) (pair a (r.reflect a))) ≤
      ∑ i, (correlation (spinGraph T) (fun _ => β) (pair a (x i)) -
        correlation (spinGraph T) (fun _ => β) (pair a (r.reflect (x i)))) *
        correlation (spinGraph T) (fun _ => β) (pair (y i) (r.reflect (y i))) := by
  let J : bonds T → ℝ := fun _ => β
  let p := W (spinGraph T) J 0
  let q := fun n => p n * (if D.touch n a then (1:ℝ) else 0)
  let z := fun i n => p n * wetPrice D β a (x i) (y i) n
  have hJ : ∀ e, 0 ≤ J e := fun _ => hβ
  have hp : Summable p := summable_W _ _ _
  have hq : Summable q := Folding.massOn_summable hJ 0 (fun n => D.touch n a)
  have hz (i : ι) (_ : i ∈ univ) : Summable (z i) := wet_summable D hβ a (x i) (y i)
  have hp' : (∑' n, p n) = 1 := (tsum_W _ _ _).trans (correlation_zero _ _ hJ)
  have hq' : (∑' n, q n) = correlation (spinGraph T) J (pair a (r.reflect a)) :=
    D.folded_touch J a hJ hb ha
  calc
    _ = ∑' n, m * (p n - q n) := by
      rw [tsum_mul_left,hp.tsum_sub hq,hp',hq']
    _ ≤ ∑' n, ∑ i, z i n := by
      refine Summable.tsum_le_tsum (fun n => ?_) ((hp.sub hq).mul_left m)
        (summable_sum hz)
      have hpn : 0 ≤ p n := W_nonneg _ _ _ hJ _
      simp only [z,q]
      by_cases ht : D.touch n a
      · rw [if_pos ht,mul_one,sub_self,mul_zero]
        exact sum_nonneg fun i _ => mul_nonneg hpn (wetPrice_nonneg D hβ _ _ _ _)
      · rw [if_neg ht,mul_zero,sub_zero,mul_comm,← mul_sum]
        exact mul_le_mul_of_nonneg_left (hm n ht) hpn
    _ ≤ _ := by
      rw [Summable.tsum_finsetSum hz]
      exact sum_le_sum fun i _ => D.folded_exit J a (x i) (y i) hJ hb ha (hx i) (hy i)

variable (R : LatticeMirror)

def Admissible (B A : Finset Site) : Prop :=
  A ⊆ B ∧ (0 : Site) ∈ A ∧ ∀ x ∈ A, R.height x ≠ 0

theorem minimizer (hB : (0 : Site) ∈ B) (h₀ : 0 < R.height 0) (β : ℝ) :
    ∃ A, Admissible R B A ∧ ∀ A', Admissible R B A' → cost β B A ≤ cost β B A' := by
  let C := B.powerset.filter (Admissible R B)
  have hm (A : Finset Site) : A ∈ C ↔ Admissible R B A := by
    rw [show C = _ from rfl, mem_filter,mem_powerset]
    exact and_iff_right_of_imp fun h => h.1
  have hn : C.Nonempty := by
    refine ⟨{0},(hm _).mpr ⟨singleton_subset_iff.mpr hB,mem_singleton_self _,?_⟩⟩
    intro x hx
    rw [mem_singleton.mp hx]
    exact h₀.ne'
  obtain ⟨A,hA,h⟩ := exists_min_image C (cost β B) hn
  exact ⟨A,(hm _).mp hA,fun A' hA' => h _ ((hm _).mpr hA')⟩

theorem finite_min (hs : R.Separates) (hβ : 0 ≤ β) (hB : (0 : Site) ∈ B)
    (hside : ∀ x ∈ B, 0 ≤ R.height x) (hBT : B ⊆ T) (hT : R.Closed T)
    {m : ℝ} (hm : ∀ A, Admissible R B A → m ≤ cost β B A) :
    m * (1 - finiteCorr T β (pair 0 (R.reflect 0))) ≤ ∑ e ∈ arcs B,
      (finiteCorr T β (pair 0 e.1) - finiteCorr T β (pair 0 (R.reflect e.1))) *
        finiteCorr T β (pair e.2 (R.reflect e.2)) := by
  let a : T := ⟨0,hBT hB⟩
  let x : arcs B → T := fun e => ⟨e.val.1,hBT (mem_arcs.mp e.property).1.1⟩
  let y : arcs B → T := fun e => ⟨e.val.2,hBT (mem_arcs.mp e.property).1.2⟩
  let D := R.folding hs hT
  have hn (n) (ha : ¬ D.touch n a) : m ≤ ∑ e, wetPrice D β a (x e) (y e) n := by
    have ha' := (dry_mem D n a hB).mpr ha
    have h : Admissible R B (dry D B n) := by
      refine ⟨filter_subset _ _,ha',fun z hz he => ?_⟩
      obtain ⟨-,ht,hd⟩ := mem_filter.mp hz
      exact hd (D.touch_plane n (x := ⟨z,ht⟩) he)
    apply (hm _ h).trans
    rw [cost,← sum_attach]
    exact sum_le_sum fun e _ =>
      dry_price D hβ hBT n a (x e) (y e) rfl ha' (mem_arcs.mp e.property).1.2
  have h := dry_sum_le D hβ a (fun _ => rfl) (hside _ hB) x y
    (fun e => hside _ (mem_arcs.mp e.property).1.1)
    (fun e => hside _ (mem_arcs.mp e.property).1.2) m hn
  simp only [← finiteCorr_embed_pair] at h
  rw [← sum_attach]
  exact h

end
end IsingLattice.FoldCut
