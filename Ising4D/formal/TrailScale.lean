import Ising4D.formal.TrailPairRate

/-!
# Choosing integer radii in the local path estimate

For a fixed large D enlarge n to M = D n. Use successive ratios p,
where p is the fourth-root integer part of N/n. If p ≥ D then
p M = U, p U = m and p m ≤ N. Each annular price is at most a
constant times L(N)²/p². For smaller p the total row mass suffices.
-/

namespace IsingLattice

noncomputable section

open Filter Real

variable {β A B I c : ℝ} {n N D p M U m : ℕ}

def pathProfile (n N : ℕ) : ℝ := crossingLog N ^ 2 * √((n:ℝ)/N)

def pathConstant (B I : ℝ) : ℝ :=
  2 * (shortFactor B I + neutralFactor B I + returnFactor B I) + neutralFactor B I

theorem returnFactor_nonneg (hB : 0 ≤ B) (hI : 0 ≤ I) : 0 ≤ returnFactor B I := by
  have := boxFactor_pos
  have := windowFactor_nonneg hB
  unfold returnFactor
  positivity

theorem pathConstant_nonneg (hB : 0 ≤ B) (hI : 0 ≤ I) : 0 ≤ pathConstant B I := by
  have := shortFactor_nonneg hB hI
  have := neutralFactor_nonneg hB hI
  have := returnFactor_nonneg hB hI
  unfold pathConstant
  positivity

theorem crossingLog_pos (n : ℕ) : 0 < crossingLog n :=
  pow_pos (log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])) _

theorem crossingLog_mono : Monotone crossingLog := by
  intro x y h
  unfold crossingLog
  have hc : (x:ℝ) + 2 ≤ (y:ℝ) + 2 := by gcongr
  have hp : (1:ℝ) ≤ (x:ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) x]
  exact pow_le_pow_left₀ (log_nonneg hp)
    (log_le_log (zero_lt_one.trans_le hp) hc) 8

theorem fourth_scale (hn : 0 < n) (hN : D^4*n ≤ N) (hD : 32 ≤ D) :
    ∃ p : ℕ, D ≤ p ∧ p^4*n ≤ N ∧ N ≤ (2*p)^4*n := by
  have hex : ∃ p : ℕ, N < (p+1)^4*n := by
    refine ⟨N, lt_of_lt_of_le (Nat.lt_succ_self N) ?_⟩
    exact (Nat.le_pow (by decide : 0 < 4)).trans (Nat.le_mul_of_pos_right _ hn)
  let p := Nat.find hex
  have hu : N < (p+1)^4*n := Nat.find_spec hex
  have hp : D ≤ p := by
    by_contra! h
    exact (not_lt_of_ge ((Nat.mul_le_mul_right n
      (Nat.pow_le_pow_left (show p+1 ≤ D by omega) 4)).trans hN)) hu
  refine ⟨p,hp,?_,hu.le.trans (Nat.mul_le_mul_right n
    (Nat.pow_le_pow_left (by omega : p+1 ≤ 2*p) 4))⟩
  have hl := Nat.find_min hex (show p - 1 < p by omega)
  have hs : p-1+1 = p := by omega
  exact le_of_not_gt (by simpa only [hs] using hl)

theorem path_root (hp : 0 < p) (hN : 0 < N) (hu : N ≤ p^4*n) :
    1/(p:ℝ)^2 ≤ √((n:ℝ)/N) := by
  apply le_sqrt_of_sq_le
  rw [div_pow,one_pow,← pow_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast hu

theorem path_ratio (hp : 0 < p) (hN : 0 < N) (hu : N ≤ (2*p)^4*n) :
    crossingLog N ^ 2 / (p:ℝ)^2 ≤ 4 * pathProfile n N := by
  have h := path_root (show 0 < 2*p by omega) hN hu
  calc
    _ = (4 * crossingLog N^2) * (1 / ((↑(2*p) : ℝ)^2)) := by
      push_cast
      field_simp
      ring
    _ ≤ (4 * crossingLog N^2) * √((n:ℝ)/N) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := mul_assoc _ _ _

theorem path_crude (hD : 0 < D) (hN : 0 < N) (hu : N ≤ D^4*n) :
    1 ≤ (D : ℝ)^2 / crossingLog 0^2 * pathProfile n N := by
  have h0 := crossingLog_pos 0
  have h := pow_le_pow_left₀ h0.le (crossingLog_mono (Nat.zero_le N)) 2
  calc
    (1:ℝ) = (D:ℝ)^2 / crossingLog 0^2 * (crossingLog 0^2 * (1/(D:ℝ)^2)) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul h (path_root hD hN hu) (by positivity) (sq_nonneg _)) (by positivity)

theorem radial_pair_cost {x y : ℕ} (hp : 0 < p) (hy : 0 < y)
    (hl : p*x ≤ y) (hu : y ≤ N) :
    (x:ℝ)^2 * crossingLog x * crossingLog y / (y:ℝ)^2 ≤
      crossingLog N ^ 2 / (p:ℝ)^2 := by
  have hl' : (p:ℝ) * x ≤ (y:ℝ) := by exact_mod_cast hl
  have hx := (Nat.le_mul_of_pos_left x hp).trans (hl.trans hu)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = ((p:ℝ)*x)^2 * (crossingLog x * crossingLog y) := by ring
    _ ≤ (y:ℝ)^2 * (crossingLog N * crossingLog N) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hl' 2)
        (mul_le_mul (crossingLog_mono hx) (crossingLog_mono hu)
          (crossingLog_pos _).le (crossingLog_pos _).le)
        (mul_nonneg (crossingLog_pos _).le (crossingLog_pos _).le) (sq_nonneg _)
    _ = _ := by ring

theorem localPathRate_le_pair (g : GapScale β B I M U) (f : GapScale β B I U m)
    (hN : CrossingReady β B N) : localPathRate B I U m N ≤ pairPathRate B I M U m N := by
  unfold pairPathRate
  linarith only [localPathRate_nonneg f hN,g.error_nonneg]

theorem pairPathRate_le (g : GapScale β B I M U) (f : GapScale β B I U m)
    (hN : CrossingReady β B N) (hp : 0 < p)
    (h₁ : p*M ≤ U) (h₂ : p*U ≤ m) (h₃ : p*m ≤ N) :
    pairPathRate B I M U m N ≤ pathConstant B I * (crossingLog N^2/(p:ℝ)^2) := by
  have hm := (Nat.le_mul_of_pos_left m hp).trans h₃
  have hu := f.lt.le.trans hm
  have h₄ : (p:ℝ)^2 ≤ (N:ℝ)^4 := by
    exact_mod_cast (Nat.pow_le_pow_left ((Nat.le_mul_of_pos_right p f.large.pos).trans h₃) 2).trans
      (Nat.pow_le_pow_right hN.pos (by decide : 2 ≤ 4))
  have hb := shortFactor_nonneg g.tail_nonneg g.ir_nonneg
  have hc := neutralFactor_nonneg g.tail_nonneg g.ir_nonneg
  have hd := returnFactor_nonneg g.tail_nonneg g.ir_nonneg
  have hs := div_le_div₀ (mul_nonneg hb (sq_nonneg (crossingLog N)))
    (le_mul_of_one_le_right hb (one_le_pow₀ hN.log_one)) (by positivity) h₄
  rw [mul_div_assoc] at hs
  have he := mul_le_mul_of_nonneg_left (radial_pair_cost hp g.large.pos h₁ hu) hc
  have hf := mul_le_mul_of_nonneg_left (radial_pair_cost hp f.large.pos h₂ hm) hc
  have hg := mul_le_mul_of_nonneg_left (radial_pair_cost hp hN.pos h₃ le_rfl) hd
  unfold pairPathRate localPathRate gapError pathConstant
  exact (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hs hf) hg)
    (by norm_num : (0:ℝ) ≤ 2)) he).trans_eq (by ring)


/-- One numerical alternative for the three laws. The large-gap case
also supplies the intermediate radii used by the detector. -/
def PathScales (β B I K : ℝ) (n N : ℕ) : Prop :=
  1 ≤ K * pathProfile n N ∨ ∃ M U m : ℕ, n ≤ M ∧ 8*n ≤ N ∧
    GapScale β B I M U ∧ GapScale β B I U m ∧ CrossingReady β B N ∧ 16*m ≤ N ∧
    pairPathRate B I M U m N ≤ K * pathProfile n N

theorem uniform_pathScales (h : SharpEnvelope β A B c)
    (hI : 0 ≤ I) (hIR : InfraredMajorant β I) :
    ∃ K : ℝ, 0 < K ∧ ∀ n N : ℕ, 0 < n → n ≤ N → PathScales β B I K n N := by
  obtain ⟨d,hd⟩ := eventually_atTop.mp (eventually_crossingReady h)
  let D := 32 + d
  have hD : 32 ≤ D := by unfold D; omega
  have hD' : 0 < D := by omega
  have h₀ := crossingLog_pos 0
  have hp₀ := pathConstant_nonneg h.constant_nonneg hI
  let K₀ := (D:ℝ)^2 / crossingLog 0^2
  have hK₀ : 0 < K₀ := by unfold K₀; positivity
  refine ⟨K₀ + 4 * pathConstant B I, by positivity,?_⟩
  intro n N hn hle
  have hN := hn.trans_le hle
  have hs : 0 ≤ pathProfile n N := by unfold pathProfile; positivity
  by_cases hlarge : D^4*n ≤ N
  · right
    obtain ⟨p,hp,hl,hu⟩ := fourth_scale hn hlarge hD
    have hp' : 0 < p := hD'.trans_le hp
    let M := D*n
    let U := p*M
    let m := p*U
    have hm : p*m ≤ N := by
      calc
        _ ≤ p*(p*(p*(p*n))) := Nat.mul_le_mul_left p
          (Nat.mul_le_mul_left p (Nat.mul_le_mul_left p (Nat.mul_le_mul_right n hp)))
        _ = p^4*n := by ring
        _ ≤ _ := hl
    have hnm : n ≤ M := Nat.le_mul_of_pos_left n hD'
    have hmu : 32*M ≤ U := Nat.mul_le_mul_right M (hD.trans hp)
    have hum : 32*U ≤ m := Nat.mul_le_mul_right U (hD.trans hp)
    have hmn : 16*m ≤ N := (Nat.mul_le_mul_right m (by omega : 16 ≤ p)).trans hm
    have hdm : d ≤ M := le_trans (by unfold D; omega : d ≤ D) (Nat.le_mul_of_pos_right D hn)
    have hg : GapScale β B I M U := ⟨h.positive.le,h.constant_nonneg,hI,hIR,
      hd M hdm,hd U (by omega),hmu⟩
    have hf : GapScale β B I U m := ⟨h.positive.le,h.constant_nonneg,hI,hIR,
      hg.large,hd m (by omega),hum⟩
    have hN' := hd N (by omega)
    refine ⟨M,U,m,hnm,by omega,hg,hf,hN',hmn,?_⟩
    apply (pairPathRate_le hg hf hN' hp' le_rfl le_rfl hm).trans
    apply (mul_le_mul_of_nonneg_left (path_ratio hp' hN hu) hp₀).trans
    rw [← mul_assoc,mul_comm (pathConstant B I)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK₀.le) hs
  · left
    exact (path_crude hD' hN (le_of_not_ge hlarge)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hs)

end
end IsingLattice
