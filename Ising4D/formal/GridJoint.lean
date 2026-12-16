import Ising4D.formal.GridMeasure
import Ising4D.formal.TerminalTV

/-!
# Infinite-volume comparison for all joint measurable tests

The single current and the independent pair are observed in the same
space. Fill unobserved counts by zero. When the regions are disjoint
this loses no information about either restriction. The endpoint in
both observations is the actual site under the given terminal rule.
-/

namespace IsingLattice.Grid

noncomputable section

open MeasureTheory IsingCurrent CurrentSwitch Filter Cylinder Cylinder.Modified
open scoped Classical Topology

def splice {E : Type*} (I O : E → Prop) (r l : Counts E) : Counts E :=
  fun e => if I e then r e else if O e then l e else 0

theorem splice_observes {E : Type*} (I O : E → Prop) (f : Counts E → ℝ) :
    PairObserves I O (fun r l => f (splice I O r l)) := by
  intro r l s k hr hl
  apply congrArg f
  funext e
  by_cases hi : I e
  · simp [splice,hi,hr e hi]
  by_cases ho : O e
  · simp [splice,hi,ho,hl e ho]
  · simp [splice,hi,ho]

theorem splice_measurable {α E : Type*} [MeasurableSpace α] (I O : E → Prop)
    {r l : α → Counts E} (hr : Measurable r) (hl : Measurable l) :
    Measurable (fun p => splice I O (r p) (l p)) := by
  apply measurable_pi_lambda
  intro e
  by_cases hi : I e
  · simpa [splice,hi] using (measurable_pi_apply e).comp hr
  by_cases ho : O e
  · simpa [splice,hi,ho] using (measurable_pi_apply e).comp hl
  · simp only [splice,if_neg hi,if_neg ho]
    exact measurable_const

def leftView (I O : Edge → Prop) (p : EndpointSpace) : EndpointSpace :=
  (p.1,splice I O p.2 p.2)

def rightView (I O : Edge → Prop) (p : EndpointSpace × EndpointSpace) : EndpointSpace :=
  (p.2.1,splice I O p.1.2 p.2.2)

theorem leftView_measurable (I O : Edge → Prop) : Measurable (leftView I O) :=
  measurable_fst.prodMk (splice_measurable _ _ measurable_snd measurable_snd)

theorem rightView_measurable (I O : Edge → Prop) : Measurable (rightView I O) :=
  (measurable_fst.comp measurable_snd).prodMk (splice_measurable _ _
    (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd))

def singleView (o : Site) (m M : ℕ) (p : EndpointSpace) : EndpointSpace :=
  (p.1,splice (innerSide o m) (outerSide o M) p.2 p.2)

def productView (o : Site) (m M : ℕ) (p : EndpointSpace × EndpointSpace) : EndpointSpace :=
  (p.2.1,splice (innerSide o m) (outerSide o M) p.1.2 p.2.2)

theorem singleView_measurable (o : Site) (m M : ℕ) : Measurable (singleView o m M) :=
  measurable_fst.prodMk (splice_measurable _ _ measurable_snd measurable_snd)

theorem productView_measurable (o : Site) (m M : ℕ) : Measurable (productView o m M) :=
  (measurable_fst.comp measurable_snd).prodMk (splice_measurable _ _
    (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd))

variable {γ Z d : ℝ} {o a b : Site} {m n M : ℕ} {h : Site → ℝ}
variable {J L D : Edge → ℝ} {X Y : Set Site}

theorem Comparison.sectionsOn (q : Comparison γ o h m n M d) (hs : Summable (G γ))
    (u : RowData γ a h) (v : RowData γ b h) (t : Changes γ o m M J L D X Y)
    (ha : maxRadius (a-o) ≤ m) (hb : maxRadius (b-o) ≤ n)
    {I O : Edge → Prop} (hi : ∀ e, I e → innerSide o m e) (ho : ∀ e, O e → outerSide o M e)
    (f : EndpointSpace → ℝ) (hf : Measurable f) (hz : ∀ p, |f p| ≤ Z) :
    |(∫ p, f (leftView I O p) ∂terminal D (X ∪ Y) a h) -
      ∫ p, f (rightView I O p)
        ∂(terminal J X a (fun _ => (chi γ)⁻¹)).prod (terminal L Y b h)| ≤ Z*d := by
  letI := terminal_finite u t.both (X ∪ Y)
  letI := terminal_finite (RowData.constant u.beta hs a) t.inner X
  letI := terminal_finite v t.outer Y
  have h₁ := (leftView_measurable I O)
  have h₂ := (rightView_measurable I O)
  rw [← integral_map h₁.aemeasurable hf.aestronglyMeasurable,
    ← integral_map h₂.aemeasurable hf.aestronglyMeasurable]
  refine tv_of_cylinders ((abs_nonneg _).trans (hz (a,0))) ?_ f hf hz
  intro H g hg
  have hm : Measurable (fun p => g (Modified.read H p)) := (measurable_of_countable g).comp (read_measurable H)
  rw [integral_map h₁.aemeasurable hm.aestronglyMeasurable,
    integral_map h₂.aemeasurable hm.aestronglyMeasurable]
  exact q.cylinder hs u v t ha hb (fun y r l =>
    g (y,splice (fun e : H => I e.val) (fun e : H => O e.val) r l))
      (fun y r l r' l' hr hl => splice_observes (fun e : H => I e.val) (fun e : H => O e.val)
        (fun w => g (y,w)) r l r' l' (fun e he => hr e (hi _ he)) (fun e he => hl e (ho _ he)))
      (fun _ _ _ => hg _)

theorem Comparison.sections (q : Comparison γ o h m n M d) (hs : Summable (G γ))
    (u : RowData γ a h) (v : RowData γ b h) (t : Changes γ o m M J L D X Y)
    (ha : maxRadius (a-o) ≤ m) (hb : maxRadius (b-o) ≤ n)
    (f : EndpointSpace → ℝ) (hf : Measurable f) (hz : ∀ p, |f p| ≤ Z) :
    |(∫ p, f (singleView o m M p) ∂terminal D (X ∪ Y) a h) -
      ∫ p, f (productView o m M p)
        ∂(terminal J X a (fun _ => (chi γ)⁻¹)).prod (terminal L Y b h)| ≤ Z*d :=
  q.sectionsOn hs u v t ha hb (I := innerSide o m) (O := outerSide o M)
    (fun _ he => he) (fun _ he => he) f hf hz

/-- Exact paper TV convention for the two allowed edge sets.
A joint test need only be measurable on the diagonal since it is
unchanged by splicing the restrictions. -/
theorem Comparison.jointOn (q : Comparison γ o h m n M d) (hs : Summable (G γ))
    (u : RowData γ a h) (v : RowData γ b h) (t : Changes γ o m M J L D X Y)
    (ha : maxRadius (a-o) ≤ m) (hb : maxRadius (b-o) ≤ n)
    {I O : Edge → Prop} (hi : ∀ e, I e → innerSide o m e) (ho : ∀ e, O e → outerSide o M e)
    (hdis : ∀ e, O e → ¬ I e)
    (f : Site → Counts Edge → Counts Edge → ℝ)
    (hf : Measurable (fun p : EndpointSpace => f p.1 p.2 p.2))
    (hw : ∀ y, PairObserves I O (f y))
    (hz : ∀ y r l, |f y r l| ≤ Z) :
    |(∫ p, f p.1 p.2 p.2 ∂terminal D (X ∪ Y) a h) -
      ∫ p, f p.2.1 p.1.2 p.2.2
        ∂(terminal J X a (fun _ => (chi γ)⁻¹)).prod (terminal L Y b h)| ≤ Z*d := by
  have he (y r l) : f y (splice I O r l)
      (splice I O r l) = f y r l := by
    refine hw y _ _ _ _ (fun _ hi => if_pos hi) ?_
    intro e he
    simp only [splice,if_neg (hdis e he),if_pos he]
  have hq := q.sectionsOn hs u v t ha hb hi ho _ hf (fun _ => hz _ _ _)
  simp only [leftView,rightView,he] at hq
  exact hq

theorem Comparison.joint (q : Comparison γ o h m n M d) (hs : Summable (G γ))
    (u : RowData γ a h) (v : RowData γ b h) (t : Changes γ o m M J L D X Y)
    (ha : maxRadius (a-o) ≤ m) (hb : maxRadius (b-o) ≤ n) (hm : m ≤ M)
    (f : Site → Counts Edge → Counts Edge → ℝ)
    (hf : Measurable (fun p : EndpointSpace => f p.1 p.2 p.2))
    (hw : ∀ y, PairObserves (innerSide o m) (outerSide o M) (f y))
    (hz : ∀ y r l, |f y r l| ≤ Z) :
    |(∫ p, f p.1 p.2 p.2 ∂terminal D (X ∪ Y) a h) -
      ∫ p, f p.2.1 p.1.2 p.2.2
        ∂(terminal J X a (fun _ => (chi γ)⁻¹)).prod (terminal L Y b h)| ≤ Z*d :=
  q.jointOn hs u v t ha hb (I := innerSide o m) (O := outerSide o M)
    (fun _ he => he) (fun _ he => he) (fun _ he hi => not_lt.mpr (le_trans hi hm) he) f hf hw hz

end
end IsingLattice.Grid
