import Ising4D.formal.PriceSandwich
import Ising4D.formal.Response
import Ising4D.formal.BondCovariance

/-!
# Interpolation through one vertex

Every bond of the finite graph is counted once. Only bonds incident to
the marked vertex vary. The two assignments of the terminals are both
present even for an unoriented bond. The holes are removed before forming
the source pairs, including coincident labels.
-/

namespace IsingCurrent.Price
noncomputable section

open CurrentSwitch Finset ConnectedHit Ordered Detector
open scoped Classical

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
variable (G : Bonds E V) (β : ℝ) (p : V) (F : Set V)

def incidentPath (u : ℝ) (e : E) : ℝ :=
  if incident G {p} e then u else β

def speed (e : E) : ℝ := if incident G {p} e then 1 else 0

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem incidentPath_nonneg {u : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u) (e : E) :
    0 ≤ incidentPath G β p u e := by
  unfold incidentPath
  split <;> assumption

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem incidentPath_top : incidentPath G β p β = (fun _ => β) := by
  funext e
  simp [incidentPath]

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem incidentPath_zero : incidentPath G β p 0 = eraseSites G {p} (fun _ => β) := by
  funext e
  simp [incidentPath,eraseSites,eraseBonds,replaceOn]

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem incidentPath_deriv (u : ℝ) (e : E) :
    HasDerivAt (fun t => eraseSites G F (incidentPath G β p t) e)
      (eraseSites G F (speed G p) e) u := by
  by_cases he : incident G F e
  · simpa [eraseSites,eraseBonds,replaceOn,he] using (hasDerivAt_const u (0 : ℝ))
  by_cases hi : incident G {p} e
  · simpa [eraseSites,eraseBonds,replaceOn,he,hi,incidentPath,speed] using (hasDerivAt_id' u)
  simpa [eraseSites,eraseBonds,replaceOn,he,hi,incidentPath,speed] using (hasDerivAt_const u β)

/- At u = 0 the marked site is isolated. Its diagonal pair retains
weight one. This term would be lost by first summing sources modulo two. -/
omit [Fintype V] in
theorem incidentPath_isolated (x y : V) (hβ : 0 ≤ β) (hp : p ∉ F) :
    remaining G (incidentPath G β p 0) F x y =
      remaining G (fun _ => β) (insert p F) x y + (if x = p ∧ y = p then 1 else 0) := by
  by_cases hx : x ∈ F
  · have hne : x ≠ p := fun h => hp (h ▸ hx)
    simp [remaining,hx,hne]
  by_cases hy : y ∈ F
  · have hne : y ≠ p := fun h => hp (h ▸ hy)
    simp [remaining,hy,hne]
  by_cases hxp : x = p
  · subst x
    by_cases hyp : y = p
    · subst y
      rw [remaining_self _ _ _ _ (incidentPath_nonneg G β p hβ le_rfl) hp]
      simp [remaining]
    have he := Triple.correlation_isolated G (fun _ => β) (insert p F) y p
      (by simp [hy,hyp]) (by simp)
    simp [remaining,hp,hy,hyp,incidentPath_zero,eraseSites_twice,pair_comm p y,he]
  by_cases hyp : y = p
  · subst y
    have he := Triple.correlation_isolated G (fun _ => β) (insert p F) x p
      (by simp [hx,hxp]) (by simp)
    simp [remaining,hp,hx,hxp,incidentPath_zero,eraseSites_twice,he]
  simp [remaining,hx,hy,hxp,hyp,incidentPath_zero,eraseSites_twice]

def edgeRate (x y : V) (u : ℝ) : ℝ :=
  ∑ e, speed G p e * (
    afterDeletion G (incidentPath G β p u) disconnection F (G.left e) x (G.right e) y +
    afterDeletion G (incidentPath G β p u) disconnection F (G.left e) y (G.right e) x)

theorem edgeRate_deriv (x y : V) {u : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u) :
    HasDerivAt (fun t => remaining G (incidentPath G β p t) F x y)
      (edgeRate G β p F x y u) u := by
  by_cases hx : x ∈ F
  · simpa [remaining,hx,edgeRate,afterDeletion] using hasDerivAt_const u (0 : ℝ)
  by_cases hy : y ∈ F
  · simpa [remaining,hy,edgeRate,afterDeletion] using hasDerivAt_const u (0 : ℝ)
  simp only [remaining,if_neg (not_or.mpr ⟨hx,hy⟩)]
  refine (twoPoint_path_hasDerivAt G (fun t => eraseSites G F (incidentPath G β p t))
    (eraseSites G F (speed G p)) x y u (incidentPath_deriv G β p F u)
    (eraseSites_nonneg _ _ _ (incidentPath_nonneg G β p hβ hu))).congr_deriv ?_
  refine sum_congr rfl fun e _ => ?_
  by_cases he : G.left e ∈ F ∨ G.right e ∈ F <;>
    simp [afterDeletion,hx,hy,eraseSites,eraseBonds,replaceOn,incident,he]

def contact (h k : V → ℝ) (u : ℝ) : ℝ :=
  ∑ e, speed G p e * (
    apart G (incidentPath G β p u) (G.left e) (G.right e) h k F +
    apart G (incidentPath G β p u) (G.left e) (G.right e) k h F)

theorem contact_average (h k : V → ℝ) (u : ℝ) :
    average h k (fun x y => edgeRate G β p F x y u) = contact G β p F h k u := by
  let M := fun e x y => afterDeletion G (incidentPath G β p u) disconnection F
    (G.left e) x (G.right e) y
  rw [show average h k (fun x y => edgeRate G β p F x y u) =
      ∑ e, average h k (fun x y => speed G p e * (M e x y + M e y x)) from
    average_sum h k (fun e x y => speed G p e * (M e x y + M e y x))]
  refine sum_congr rfl fun e _ => ?_
  change (∑ x, ∑ y, h x * k y * (speed G p e * (M e x y + M e y x))) =
    speed G p e * ((∑ x, ∑ y, h x * k y * M e x y) + (∑ x, ∑ y, k x * h y * M e x y))
  rw [sum_comm (f := fun x y => k x * h y * M e x y)]
  simp only [← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem contact_deriv (h k : V → ℝ) {u : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u) :
    HasDerivAt (fun t => average h k (remaining G (incidentPath G β p t) F))
      (contact G β p F h k u) u := by
  rw [← contact_average]
  exact HasDerivAt.sum (u := (univ : Finset V)) (fun x _ =>
    HasDerivAt.sum (u := (univ : Finset V)) (fun y _ =>
      (edgeRate_deriv G β p F x y hβ hu).const_mul (h x * k y)))

theorem contact_isolated (h k : V → ℝ) (hβ : 0 ≤ β) (hp : p ∉ F) :
    average h k (remaining G (incidentPath G β p 0) F) =
      average h k (remaining G (fun _ => β) (insert p F)) + h p * k p := by
  rw [show remaining G (incidentPath G β p 0) F =
    (fun x y => remaining G (fun _ => β) (insert p F) x y +
      (if x = p ∧ y = p then 1 else 0)) from
    funext fun x => funext fun y => incidentPath_isolated G β p F x y hβ hp]
  rw [average_add]
  simp [average,ite_and,mul_ite]

/-- The observed radius affects the disconnection test only.
The deleted labels are masked in both rows. -/
def nearby (J : E → ℝ) (a b : V) (h k : V → ℝ) (r : V → ℕ) (d : ℕ) : ℝ :=
  localJ G (eraseSites G F J) a b (terminalWeight h F a) (terminalWeight k F b) r d

def localContact (h k : V → ℝ) (r : V → ℕ) (d : ℕ) (u : ℝ) : ℝ :=
  ∑ e, speed G p e * (
    nearby G F (incidentPath G β p u) (G.left e) (G.right e) h k r d +
    nearby G F (incidentPath G β p u) (G.left e) (G.right e) k h r d)

theorem apart_mask (J : E → ℝ) (a b : V) (h k : V → ℝ) :
    apart G J a b h k F = average (terminalWeight h F a) (terminalWeight k F b)
      (fun x y => disconnection G (eraseSites G F J) a x b y) := by
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases ha : a ∈ F ∨ x ∈ F
  · simp [terminalWeight,afterDeletion,ha]
  by_cases hb : b ∈ F ∨ y ∈ F
  · simp [terminalWeight,afterDeletion,hb]
  simp [terminalWeight,afterDeletion,ha,hb]

theorem apart_le_nearby (J : E → ℝ) (a b : V) (h k : V → ℝ) (r : V → ℕ) (d : ℕ)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (hk : ∀ x, 0 ≤ k x) :
    apart G J a b h k F ≤ nearby G F J a b h k r d := by
  rw [apart_mask]
  refine average_le _ _ (terminalWeight_nonneg hh F a) (terminalWeight_nonneg hk F b)
    fun x y => eventMass_mono _ _ _ _ (eraseSites_nonneg G F J hJ) ?_
  intro _ _ _ _ hn hlocal
  exact hn (hlocal.relax (fun _ he => he.elim))

theorem contact_le_local (h k : V → ℝ) (r : V → ℕ) (d : ℕ)
    {u : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u) (hh : ∀ x, 0 ≤ h x) (hk : ∀ x, 0 ≤ k x) :
    contact G β p F h k u ≤ localContact G β p F h k r d u := by
  have hJ := incidentPath_nonneg G β p hβ hu
  refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
    (add_le_add (apart_le_nearby G F _ _ _ h k r d hJ hh hk)
      (apart_le_nearby G F _ _ _ k h r d hJ hk hh)) ?_
  unfold speed
  split <;> simp

end
end IsingCurrent.Price
