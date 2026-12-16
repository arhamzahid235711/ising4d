import Ising4D.formal.Current
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Reindexing two currents by the total and its colourings

A coloured edge with count N has N labelled copies. At fixed total we count
exactly how many colourings give a prescribed split. Multiplication by the
per-colouring coefficient then recovers the two factorial weights. We do
not divide by a coupling or by a source mass in this argument.
-/

namespace IsingCurrent

noncomputable section

open CurrentSwitch Finset

variable {E V : Type*}

abbrev Copies (N : Counts E) := Σ e : E, Fin (N e)

def tally {N : Counts E} (c : Bits (Copies N)) : Counts E :=
  fun e => #{i : Fin (N e) | c ⟨e, i⟩ = 1}

theorem bit_record (a : Fin 2) : (if a = 1 then (1 : Fin 2) else 0) = a := by
  revert a
  decide

theorem tally_le {N : Counts E} (c : Bits (Copies N)) : tally c ≤ N := by
  intro e
  simpa [tally] using
    card_filter_le (univ : Finset (Fin (N e))) (fun i => c ⟨e,i⟩ = 1)

theorem tally_add_second {N : Counts E} (c : Bits (Copies N)) :
    tally c + tally (second c) = N := by
  have aux : ∀ x : Fin 2, 1 - x = 1 ↔ ¬ x = 1 := by decide
  funext e
  simp only [Pi.add_apply, tally, second, aux]
  rw [filter_card_add_filter_neg_card_eq_card, card_univ, Fintype.card_fin]

theorem tally_second {N : Counts E} (c : Bits (Copies N)) :
    tally (second c) = N - tally c := by
  funext e
  have h := congrFun (tally_add_second c) e
  simp only [Pi.add_apply] at h
  rw [Pi.sub_apply, ← h, Nat.add_sub_cancel_left]

theorem tally_pos {N : Counts E} (c : Bits (Copies N)) (u : Copies N)
    (h : c u ≠ 0) : 0 < tally c u.1 := by
  have hh : ∀ x : Fin 2, x ≠ 0 → x = 1 := by decide
  exact card_pos.mpr ⟨u.2, mem_filter.mpr ⟨mem_univ _, hh _ h⟩⟩

/-- Only for the fibre cardinality argument. -/
def select (N : Counts E) : Bits (Copies N) ≃ (∀ e, Finset (Fin (N e))) where
  toFun c e := {i | c ⟨e,i⟩ = 1}
  invFun s u := if u.2 ∈ s u.1 then 1 else 0
  left_inv c := by
    funext u
    simp only [mem_filter, mem_univ, true_and]
    exact bit_record _
  right_inv s := by
    funext e
    ext i
    simp

variable [Fintype E] [DecidableEq V]

def Bonds.unroll (G : Bonds E V) (N : Counts E) : Graph (Copies N) V where
  left u := G.left u.1
  inc v := (G.inc v).sigma (fun e => (univ : Finset (Fin (N e))))

@[simp] theorem Bonds.mem_unroll_inc (G : Bonds E V) (N : Counts E) (v : V) (u : Copies N) :
    u ∈ (G.unroll N).inc v ↔ v = G.left u.1 ∨ v = G.right u.1 := by
  simp [Bonds.unroll]

/-- The ordinary parity boundary agrees with the labelled boundary. -/
theorem Bonds.unroll_boundary (G : Bonds E V) (N : Counts E) (c : Bits (Copies N)) :
    (G.unroll N).boundary c = G.boundary (tally c) := by
  funext v
  simp only [Graph.boundary, Bonds.unroll, sum_sigma, Bonds.boundary, tally]
  refine sum_congr rfl fun e _ => ?_
  calc
    _ = ∑ i : Fin (N e), if c ⟨e,i⟩ = 1 then (1 : Fin 2) else 0 :=
      sum_congr rfl fun i _ => (bit_record _).symm
    _ = _ := by rw [← sum_filter, sum_const, nsmul_one]

variable [DecidableEq E]

theorem card_tally (N n : Counts E) :
    #{c : Bits (Copies N) | tally c = n} = ∏ e, (N e).choose (n e) := by
  let T := Fintype.piFinset fun e => powersetCard (n e) (univ : Finset (Fin (N e)))
  let U : Finset (Bits (Copies N)) := {c | tally c = n}
  have h (c : Bits (Copies N)) : c ∈ U ↔ select N c ∈ T := by
    simp [T, U, Fintype.mem_piFinset, funext_iff, select, tally]
  have he : U.map (select N).toEmbedding = T := by
    ext s
    constructor
    · intro hs
      obtain ⟨c, hc, rfl⟩ := mem_map.mp hs
      exact (h _).mp hc
    · intro hs
      refine mem_map.mpr ⟨(select N).symm s, (h _).mpr ?_, ?_⟩
      · simpa using hs
      · exact (select N).apply_symm_apply _
  calc
    _ = #(U.map (select N).toEmbedding) := (card_map _).symm
    _ = #T := by rw [he]
    _ = _ := by simp [T, card_powersetCard]

theorem exists_tally {N n : Counts E} (hn : n ≤ N) :
    ∃ c : Bits (Copies N), tally c = n := by
  have h : 0 < #{c : Bits (Copies N) | tally c = n} := by
    rw [card_tally]
    exact prod_pos fun e _ => Nat.choose_pos (hn e)
  obtain ⟨c, hc⟩ := card_pos.mp h
  exact ⟨c, (mem_filter.mp hc).2⟩

def splits (N : Counts E) : Finset (Counts E) :=
  Fintype.piFinset fun e => range (N e + 1)

@[simp] theorem mem_splits (N n : Counts E) : n ∈ splits N ↔ n ≤ N := by
  simp [splits, Fintype.mem_piFinset, Nat.lt_succ_iff, Pi.le_def]

theorem sum_tally (N : Counts E) (F : Counts E → ℝ) :
    (∑ c : Bits (Copies N), F (tally c)) =
      ∑ n ∈ splits N, (∏ e, ((N e).choose (n e) : ℝ)) * F n := by
  have h (c : Bits (Copies N)) (_ : c ∈ univ) : tally c ∈ splits N :=
    (mem_splits _ _).mpr (tally_le c)
  rw [← sum_fiberwise_of_maps_to' h F]
  apply sum_congr rfl
  intro n _
  rw [sum_const, card_tally, nsmul_eq_mul, Nat.cast_prod]

def splitEquiv (N : Counts E) :
    (splits N) ≃ {p : Counts E × Counts E // p.1 + p.2 = N} where
  toFun n := ⟨(n.1, N - n.1), funext fun e => Nat.add_sub_of_le (((mem_splits _ _).mp n.2) e)⟩
  invFun p := ⟨p.1.1, (mem_splits _ _).mpr <|
    (show p.1.1 ≤ p.1.1 + p.1.2 from le_self_add).trans_eq p.2⟩
  left_inv n := rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change N - p.1.1 = p.1.2
      funext e
      have h := congrFun p.2 e
      simp only [Pi.add_apply] at h
      exact (congrArg (fun i => i - p.1.1 e) h.symm).trans (Nat.add_sub_cancel_left _ _)

theorem tsum_by_total (F : Counts E × Counts E → ℝ) (hF : Summable F) :
    ∑' p, F p = ∑' N, ∑ n ∈ splits N, F (n, N - n) := by
  have h := hF.hasSum.tsum_fiberwise (fun p => p.1 + p.2)
  refine h.tsum_eq.symm.trans (tsum_congr fun N => ?_)
  change (∑' p : {p : Counts E × Counts E // p.1 + p.2 = N}, F p.1) = _
  rw [← (splitEquiv N).tsum_eq, tsum_fintype]
  exact sum_coe_sort (splits N) (fun n => F (n, N - n))

/-- One colouring has this weight when its first tally is n. On equal
couplings it does not depend on the colouring. -/
def labelWeight (J K : E → ℝ) (N n : Counts E) : ℝ :=
  ∏ e, (J e ^ n e * K e ^ (N e - n e)) / ((N e).factorial : ℝ)

theorem choose_factor (j k : ℝ) {N n : ℕ} (h : n ≤ N) :
    (N.choose n : ℝ) * ((j ^ n * k ^ (N - n)) / (N.factorial : ℝ)) =
      j ^ n / (n.factorial : ℝ) * (k ^ (N - n) / ((N - n).factorial : ℝ)) := by
  have he : (N.choose n : ℝ) * ↑n.factorial * ↑(N - n).factorial = ↑N.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  rw [← mul_div_assoc, div_mul_div_comm,
    div_eq_div_iff (Nat.cast_ne_zero.mpr N.factorial_ne_zero)
      (mul_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
        (Nat.cast_ne_zero.mpr (N - n).factorial_ne_zero))]
  rw [← he]
  ac_rfl

omit [DecidableEq E] in
theorem labelWeight_mul_choose (J K : E → ℝ) {N n : Counts E} (h : n ≤ N) :
    (∏ e, ((N e).choose (n e) : ℝ)) * labelWeight J K N n =
      weight J n * weight K (N - n) := by
  rw [labelWeight, weight, weight, ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun e _ => choose_factor _ _ (h e)

omit [DecidableEq E] in
theorem labelWeight_same (J : E → ℝ) {N n : Counts E} (h : n ≤ N) :
    labelWeight J J N n = weight J N := by
  apply prod_congr rfl
  intro e _
  rw [← pow_add, Nat.add_sub_of_le (h e)]

/-- Fixed-total factorial-weight identity. -/
theorem split_eq_color (G : Bonds E V) (J K : E → ℝ) (A B : Bits V)
    (N : Counts E) (F : Counts E → Counts E → ℝ) :
    (∑ n ∈ splits N, pairTerm G J K A B F (n,N-n)) =
      ∑ c : Bits (Copies N), restricted (G.unroll N) A B
        (fun x => labelWeight J K N (tally x) * F (tally x) (tally (second x))) c := by
  classical
  let L := fun n : Counts E => if G.boundary n = A ∧ G.boundary (N-n) = B then
    labelWeight J K N n * F n (N-n) else 0
  calc
    _ = ∑ n ∈ splits N, (∏ e, ((N e).choose (n e) : ℝ)) * L n := by
        refine sum_congr rfl fun n hn => ?_
        have h := labelWeight_mul_choose J K ((mem_splits _ _).mp hn)
        by_cases ha : G.boundary n = A <;> by_cases hb : G.boundary (N - n) = B <;>
          simp [L, pairTerm, mass, ha, hb, ← mul_assoc, h]
    _ = ∑ c : Bits (Copies N), L (tally c) := (sum_tally N L).symm
    _ = _ := by
        refine sum_congr rfl fun c _ => ?_
        simp only [L, restricted, HasSources, Bonds.unroll_boundary, tally_second]

/-- Exact reindexing of the unbounded two-current sum. -/
theorem pairRaw_eq_color (G : Bonds E V) (J K : E → ℝ) (A B : Bits V)
    (F : Counts E → Counts E → ℝ) {M : ℝ} (hF : ∀ n m, |F n m| ≤ M) :
    pairRaw G J K A B F = ∑' N : Counts E, ∑ c : Bits (Copies N),
      restricted (G.unroll N) A B
        (fun x => labelWeight J K N (tally x) * F (tally x) (tally (second x))) c := by
  rw [pairRaw, tsum_by_total _ (summable_pairTerm G J A K B F hF)]
  exact tsum_congr fun N => split_eq_color G J K A B N F

end
end IsingCurrent
