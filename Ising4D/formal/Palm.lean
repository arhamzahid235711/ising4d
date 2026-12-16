import Ising4D.formal.ThreeVisit
import Ising4D.formal.Ordered
import Ising4D.formal.Lattice

/-!
# Two marks under the rooted Ising current law

The measure at the root is the two-terminal sum of a supplemented
pair restricted to a visit to the root. The rooted interpretation
with two independent arms follows from Ordered.current_marked_rooted.
Here we sum the three-visit bound, square it for two independent
components and sum over pairs of sites in four-dimensional boxes.
-/

namespace IsingCurrent.Palm

open Finset Ordered IsingLattice
open scoped Classical
noncomputable section

variable {V E : Type*} [Fintype V]

/-- Joint visit mass at two specified sites, allowing equality. -/
def joint (w : Set V → ℝ) (p q : V) : ℝ :=
  ∑ K : Set V, w K * (if p ∈ K ∧ q ∈ K then 1 else 0)

theorem joint_nonneg (w : Set V → ℝ) (p q : V) (hw : ∀ K, 0 ≤ w K) :
    0 ≤ joint w p q := by
  refine sum_nonneg fun K _ => mul_nonneg (hw K) ?_
  split <;> norm_num

/-- Summation in the two terminal labels with prescribed weights. -/
def integrate (h : V → ℝ) (f : V → V → ℝ) : ℝ :=
  ∑ x, ∑ y, h x * h y * f x y

theorem integrate_add (h : V → ℝ) (f g : V → V → ℝ) :
    integrate h (fun x y => f x y + g x y) = integrate h f + integrate h g := by
  simp only [integrate, mul_add, sum_add_distrib]

theorem integrate_le (h : V → ℝ) (f g : V → V → ℝ) (hh : ∀ x, 0 ≤ h x)
    (hfg : ∀ x y, f x y ≤ g x y) :
    integrate h f ≤ integrate h g :=
  sum_le_sum fun x _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (hfg x y) (mul_nonneg (hh x) (hh y))

variable [Fintype E] [DecidableEq V] (G : Bonds E V) (J : E → ℝ) (h : V → ℝ)

/-- One common mark at the root and two test sites. -/
theorem marked_pair (o p q : V) :
    joint (marked (clusterMass G J) h o) p q =
      integrate h (fun x y => threeVisit G J x y o p q) := by
  unfold joint marked integrate threeVisit
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun K _ => ?_
  by_cases ho : o ∈ K
  · by_cases hpq : p ∈ K ∧ q ∈ K <;> simp [ho,hpq]
  · simp [ho]

/-- Both terminal factors are the original rows. -/
theorem integrate_path (i j k : V) :
    integrate h (fun x y => threePath G J x y i j k) =
      row (remaining G J) h i ∅ * row (remaining G J) h k ∅ *
      (correlation G J (pair i j) * correlation G J (pair j k)) := by
  unfold integrate row threePath
  rw [sum_mul_sum, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [remaining_empty, remaining_empty, pair_comm i x]
  ring

theorem integrate_path_le (i j k : V)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x)
    (hr : ∀ x, row (remaining G J) h x ∅ ≤ 1) :
    integrate h (fun x y => threePath G J x y i j k) ≤
      correlation G J (pair i j) * correlation G J (pair j k) := by
  rw [integrate_path]
  have hk : 0 ≤ row (remaining G J) h k ∅ :=
    sum_nonneg fun y _ => mul_nonneg (hh y) (remaining_nonneg _ _ _ _ _ hJ)
  exact mul_le_of_le_one_left
    (mul_nonneg (correlation_nonneg _ _ _ hJ) (correlation_nonneg _ _ _ hJ))
    (mul_le_one₀ (hr i) hk (hr k))

/-- Three trees with a factor two from orientation of the chain. No
probability normalisation is imposed on the marked mass at the root. -/
theorem marked_pair_le (o p q : V) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x)
    (hr : ∀ x, row (remaining G J) h x ∅ ≤ 1) :
    joint (marked (clusterMass G J) h o) p q ≤
      2 * (correlation G J (pair o p) * correlation G J (pair p q) +
           correlation G J (pair o p) * correlation G J (pair o q) +
           correlation G J (pair o q) * correlation G J (pair p q)) := by
  rw [marked_pair]
  refine le_trans (integrate_le h _ _ hh (fun x y => three_visit_upper G J x y o p q hJ)) ?_
  simp_rw [integrate_add]
  have hl (i j k : V) := integrate_path_le G J h i j k hJ hh hr
  refine le_trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (hl o p q) (hl o q p)) (hl p o q)) (hl p q o)) (hl q o p)) (hl q p o)) (le_of_eq ?_)
  rw [pair_comm p o, pair_comm q o, pair_comm q p]
  ring

/-- Squared diagram for two independent components. -/
def diagram (a b c : ℝ) : ℝ := 12 * (a^2 * b^2 + a^2 * c^2 + b^2 * c^2)

private theorem square_le_diagram {a b c z : ℝ} (hz : 0 ≤ z)
    (hle : z ≤ 2 * (a*c + a*b + b*c)) : z^2 ≤ diagram a b c := by
  unfold diagram
  refine le_trans (pow_le_pow_left₀ hz hle 2) ?_
  linarith only [sq_nonneg (a*c-a*b),sq_nonneg (a*c-b*c),sq_nonneg (a*b-b*c)]

theorem marked_pair_sq (o p q : V) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x)
    (hr : ∀ x, row (remaining G J) h x ∅ ≤ 1) :
    joint (marked (clusterMass G J) h o) p q ^ 2 ≤
      diagram (correlation G J (pair o p)) (correlation G J (pair o q))
        (correlation G J (pair p q)) :=
  square_le_diagram
    (joint_nonneg _ _ _ (fun K => current_marked_nonneg G J h o K hJ hh))
    (marked_pair_le G J h o p q hJ hh hr)

theorem diagram_mono {a b c a' b' c' : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha' : a ≤ a') (hb' : b ≤ b') (hc' : c ≤ c') :
    diagram a b c ≤ diagram a' b' c' := by
  have H {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : x ≤ u) (h2 : y ≤ v) :
      x^2 * y^2 ≤ u^2 * v^2 :=
    mul_le_mul (pow_le_pow_left₀ hx h1 2) (pow_le_pow_left₀ hy h2 2)
      (sq_nonneg _) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (H ha hb ha' hb') (H ha hc ha' hc')) (H hb hc hb' hc'))
    (by norm_num)

section Count

variable (φ : Site → V) (w : Set V → ℝ)

/-- The number of common sites in the prescribed set of coordinates. -/
def count (S : Finset Site) (K L : Set V) : ℝ :=
  ∑ p ∈ S, if φ p ∈ K ∧ φ p ∈ L then 1 else 0

/-- The number of ordered pairs of common sites in the prescribed relation. -/
def pairCount (A : Finset (Site × Site)) (K L : Set V) : ℝ :=
  ∑ z ∈ A, if (φ z.1 ∈ K ∧ φ z.2 ∈ K) ∧ (φ z.1 ∈ L ∧ φ z.2 ∈ L) then 1 else 0

omit [Fintype V] [DecidableEq V] in
theorem count_square (S : Finset Site) (K L : Set V) :
    count φ S K L ^ 2 = pairCount φ (S ×ˢ S) K L := by
  rw [count,pow_two,sum_mul_sum,pairCount,sum_product]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases hpK : φ p ∈ K <;> by_cases hpL : φ p ∈ L <;>
    by_cases hqK : φ q ∈ K <;> by_cases hqL : φ q ∈ L <;>
      simp [hpK,hpL,hqK,hqL]

omit [DecidableEq V] in
/-- Product measure formula for arbitrary joint site constraints. -/
theorem pairCount_sum (A : Finset (Site × Site)) :
    (∑ K, ∑ L, w K * w L * pairCount φ A K L) =
      ∑ z ∈ A, joint w (φ z.1) (φ z.2) ^ 2 := by
  unfold pairCount
  simp_rw [mul_sum]
  conv_lhs =>
    arg 2
    ext
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [joint,pow_two,sum_mul_sum]
  refine sum_congr rfl fun K _ => sum_congr rfl fun L _ => ?_
  by_cases hK : φ z.1 ∈ K ∧ φ z.2 ∈ K <;>
    by_cases hL : φ z.1 ∈ L ∧ φ z.2 ∈ L <;> simp [hK,hL]

end Count

section Shell

/-- A change of variables on ordered pairs. The image may be a
strict subset, so we enlarge it using positivity. -/
private theorem sum_increments (g : Site → ℝ) (A : Finset (Site × Site)) (S : Finset Site)
    (F : Site × Site → Site × Site) (hinj : Function.Injective F)
    (hF : ∀ z ∈ A, (F z).1 ∈ S ∧ (F z).2 ∈ S) :
    (∑ z ∈ A, g (F z).1 ^ 2 * g (F z).2 ^ 2) ≤ (∑ p ∈ S, g p ^ 2) ^ 2 := by
  have hs : A.image F ⊆ S ×ˢ S := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    exact mem_product.mpr (hF z hz)
  calc
    _ = ∑ w ∈ A.image F, g w.1 ^ 2 * g w.2 ^ 2 :=
      (sum_image (fun _ _ _ _ h => hinj h)).symm
    _ ≤ ∑ w ∈ S ×ˢ S, g w.1 ^ 2 * g w.2 ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hs fun w _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    _ = _ := by rw [sum_product,pow_two,sum_mul_sum]

/-- The three edge choices are injective on ordered pairs, including
the diagonal. The same increment set controls all three diagrams. -/
theorem sum_diagram (g : Site → ℝ) (A : Finset (Site × Site)) (S : Finset Site)
    (hS : ∀ z ∈ A, z.1 ∈ S ∧ z.2 ∈ S ∧ z.1-z.2 ∈ S) :
    (∑ z ∈ A, diagram (g z.1) (g z.2) (g (z.1-z.2))) ≤ 36 * (∑ p ∈ S, g p ^ 2) ^ 2 := by
  have h₁ := sum_increments g A S id Function.injective_id
    (fun z hz => ⟨(hS z hz).1,(hS z hz).2.1⟩)
  have h₂ := sum_increments g A S (fun z => (z.1,z.1-z.2)) (by
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    obtain ⟨rfl,he⟩ := Prod.mk.inj h
    exact Prod.ext rfl (sub_right_inj.mp he))
    (fun z hz => ⟨(hS z hz).1,(hS z hz).2.2⟩)
  have h₃ := sum_increments g A S (fun z => (z.2,z.1-z.2)) (by
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    obtain ⟨rfl,he⟩ := Prod.mk.inj h
    exact Prod.ext (sub_left_inj.mp he) rfl)
    (fun z hz => ⟨(hS z hz).2.1,(hS z hz).2.2⟩)
  simp only [diagram, ← mul_sum, sum_add_distrib]
  dsimp only [id] at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃]

/-- Outer marks and their difference all avoid the smaller box. -/
def farPairs (R L : ℕ) : Finset (Site × Site) :=
  ((box R) ×ˢ (box R)).filter fun z =>
    z.1 ∉ box L ∧ z.2 ∉ box L ∧ z.1-z.2 ∉ box L

theorem box_increments (R : ℕ) (z : Site × Site) (hz : z ∈ box R ×ˢ box R) :
    z.1 ∈ box (2*R) ∧ z.2 ∈ box (2*R) ∧ z.1-z.2 ∈ box (2*R) := by
  obtain ⟨hp,hq⟩ := mem_product.mp hz
  have hs := box_mono (show R ≤ 2*R by omega)
  refine ⟨hs hp,hs hq,mem_box.mpr fun i => ?_⟩
  have := mem_box.mp hp i
  have := mem_box.mp hq i
  rw [Pi.sub_apply]
  omega

theorem far_increments (R L : ℕ) (z : Site × Site) (hz : z ∈ farPairs R L) :
    z.1 ∈ box (2*R) \ box L ∧ z.2 ∈ box (2*R) \ box L ∧
    z.1-z.2 ∈ box (2*R) \ box L := by
  obtain ⟨hz,hp,hq,hd⟩ := mem_filter.mp hz
  obtain ⟨hp',hq',hd'⟩ := box_increments R z hz
  exact ⟨mem_sdiff.mpr ⟨hp',hp⟩,mem_sdiff.mpr ⟨hq',hq⟩,mem_sdiff.mpr ⟨hd',hd⟩⟩

end Shell

section Moment

variable (o : V) (φ : Site → V) (g : Site → ℝ)

/-- On the tested coordinates, g majorises correlations from the root
and on differences. No homogeneity of the finite graph is assumed. -/
def Envelope (R : ℕ) : Prop :=
  (∀ p ∈ box R, correlation G J (pair o (φ p)) ≤ g p) ∧
  (∀ p ∈ box R, ∀ q ∈ box R, correlation G J (pair (φ p) (φ q)) ≤ g (p-q))

theorem pairCount_le (R : ℕ) (A : Finset (Site × Site)) (S : Finset Site)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x)
    (hr : ∀ x, row (remaining G J) h x ∅ ≤ 1)
    (hg : Envelope G J o φ g R) (hA : A ⊆ box R ×ˢ box R)
    (hS : ∀ z ∈ A, z.1 ∈ S ∧ z.2 ∈ S ∧ z.1-z.2 ∈ S) :
    (∑ K, ∑ L, marked (clusterMass G J) h o K * marked (clusterMass G J) h o L *
      pairCount φ A K L) ≤ 36 * (∑ p ∈ S, g p ^ 2) ^ 2 := by
  rw [pairCount_sum]
  refine le_trans (sum_le_sum (s := A) ?_) (sum_diagram g A S hS)
  intro z hz
  obtain ⟨hp,hq⟩ := mem_product.mp (hA hz)
  refine le_trans (marked_pair_sq G J h o _ _ hJ hh hr) ?_
  exact diagram_mono (correlation_nonneg _ _ _ hJ) (correlation_nonneg _ _ _ hJ)
    (correlation_nonneg _ _ _ hJ) (hg.1 _ hp) (hg.1 _ hq) (hg.2 _ hp _ hq)

/-- Raw second moment bound with both terminal weights fixed. -/
theorem second_moment (R : ℕ)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x)
    (hr : ∀ x, row (remaining G J) h x ∅ ≤ 1)
    (hg : Envelope G J o φ g R) :
    (∑ K, ∑ L, marked (clusterMass G J) h o K * marked (clusterMass G J) h o L *
      count φ (box R) K L ^ 2) ≤ 36 * bubble g (2*R) ^ 2 := by
  simp_rw [count_square]
  exact pairCount_le G J h o φ g R _ _ hJ hh hr hg (Subset.refl _) (box_increments R)

/-- Separated ordered pairs cost the square of a bubble increment.
All three increments must lie outside the small box. -/
theorem far_moment (R L : ℕ) (hL : L ≤ R)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x)
    (hr : ∀ x, row (remaining G J) h x ∅ ≤ 1)
    (hg : Envelope G J o φ g R) :
    (∑ K, ∑ M, marked (clusterMass G J) h o K * marked (clusterMass G J) h o M *
      pairCount φ (farPairs R L) K M) ≤ 36 * (bubble g (2*R) - bubble g L) ^ 2 := by
  have hs : box L ⊆ box (2*R) := box_mono (by omega)
  have he : bubble g (2*R) - bubble g L = ∑ p ∈ box (2*R) \ box L, g p ^ 2 :=
    (eq_sub_iff_add_eq.mpr (sum_sdiff hs)).symm
  rw [he]
  exact pairCount_le G J h o φ g R _ _ hJ hh hr hg (filter_subset _ _) (far_increments R L)

end Moment

section Embedding

variable (ι : V → Site) (g : Site → ℝ) (χ : ℝ)

/-- A finite system embedded in a homogeneous summable envelope uses
the susceptibility of the envelope, unchanged even near the boundary. -/
theorem embedded_row (hinj : Function.Injective ι) (hχ : 0 < χ)
    (hg : ∀ z, 0 ≤ g z) (hs : HasSum g χ)
    (hG : ∀ x y, correlation G J (pair x y) ≤ g (ι x - ι y)) (x : V) :
    row (remaining G J) (fun _ => 1 / χ) x ∅ ≤ 1 := by
  unfold row
  simp_rw [remaining_empty]
  rw [← mul_sum, one_div, inv_mul_le_iff₀ hχ, mul_one]
  let F : V → Site := fun y => ι x - ι y
  have hF : Function.Injective F := fun _ _ he => hinj (sub_right_inj.mp he)
  calc
    _ ≤ ∑ y, g (F y) := sum_le_sum fun y _ => hG x y
    _ = ∑ z ∈ univ.image F, g z := (sum_image (fun _ _ _ _ he => hF he)).symm
    _ ≤ χ := sum_le_hasSum _ (fun z _ => hg z) hs

omit [Fintype V] in
theorem embedded_envelope (o : V) (φ : Site → V) (R : ℕ)
    (hG : ∀ x y, correlation G J (pair x y) ≤ g (ι x - ι y))
    (hφ : ∀ p ∈ box R, ι (φ p) = p + ι o) :
    Envelope G J o φ g R := by
  constructor
  · intro p hp
    rw [pair_comm]
    simpa only [hφ p hp, add_sub_cancel_right] using hG (φ p) o
  · intro p hp q hq
    simpa only [hφ p hp, hφ q hq, add_sub_add_right_eq_sub] using hG (φ p) (φ q)

/-- The two finite estimates behind the Laplace argument, with both
rooted laws using the full susceptibility. Passing to the infinite
measure still requires a thermodynamic limit for the visit events. -/
theorem embedded_moments (o : V) (φ : Site → V) (R L : ℕ) (hL : L ≤ R)
    (hJ : ∀ e, 0 ≤ J e) (hinj : Function.Injective ι) (hχ : 0 < χ)
    (hg : ∀ z, 0 ≤ g z) (hs : HasSum g χ)
    (hG : ∀ x y, correlation G J (pair x y) ≤ g (ι x - ι y))
    (hφ : ∀ p ∈ box R, ι (φ p) = p + ι o) :
    let w := marked (clusterMass G J) (fun _ => 1 / χ) o
    (∑ K, ∑ M, w K * w M * count φ (box R) K M ^ 2) ≤ 36 * bubble g (2*R) ^ 2 ∧
    (∑ K, ∑ M, w K * w M * pairCount φ (farPairs R L) K M) ≤
      36 * (bubble g (2*R) - bubble g L) ^ 2 := by
  have hr := embedded_row G J ι g χ hinj hχ hg hs hG
  have henv := embedded_envelope G J ι g o φ R hG hφ
  have hh (_ : V) : (0 : ℝ) ≤ 1 / χ := by positivity
  exact ⟨second_moment G J _ o φ g R hJ hh hr henv, far_moment G J _ o φ g R L hL hJ hh hr henv⟩

end Embedding

end
end IsingCurrent.Palm
