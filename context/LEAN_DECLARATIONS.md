# Formal theorem inventory

Lean prints the types with all leading arguments, including section variables, via `#check @name`. The corresponding definitions and structure fields in each linked source are part of the hypotheses. The axiom list gives the transitive dependencies of that declaration. Files are checked separately. This inventory supplies no bridge from the Ising model to an abstract hypothesis.

## Flow.lean

[14 theorems](../Ising4D/formal/Flow.lean)

### [`IsingFlow.contraction`](../Ising4D/formal/Flow.lean#L30)

```lean
IsingFlow.contraction : ∀ (u d : ℕ → ℝ) (n : ℕ),
  3 * d n * u n ≤ 1 →
    IsingFlow.gap u (n + 1) ≤ IsingFlow.gap u n - 3 * d n * u n * IsingFlow.gap u n + |IsingFlow.defect u d n|
'IsingFlow.contraction' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`IsingFlow.variable_contraction`](../Ising4D/formal/Flow.lean#L41)

```lean
IsingFlow.variable_contraction : ∀ (u d : ℕ → ℝ) (n : ℕ),
  3 * d n * u n ≤ 1 →
    ∀ a ≤ u n, 0 ≤ d n → IsingFlow.gap u (n + 1) ≤ (1 - 3 * a * d n) * IsingFlow.gap u n + |IsingFlow.defect u d n|
'IsingFlow.variable_contraction' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`IsingFlow.movement`](../Ising4D/formal/Flow.lean#L50)

```lean
IsingFlow.movement : ∀ (u d : ℕ → ℝ) (n : ℕ),
  0 ≤ u n → 0 ≤ d n → |u (n + 1) - u n| ≤ 3 * d n * u n * IsingFlow.gap u n + |IsingFlow.defect u d n|
'IsingFlow.movement' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`IsingFlow.summable_drift`](../Ising4D/formal/Flow.lean#L64)

```lean
@IsingFlow.summable_drift : ∀ {X g e : ℕ → ℝ},
  (∀ (n : ℕ), 0 ≤ X n) →
    (∀ (n : ℕ), 0 ≤ g n) → (∀ (n : ℕ), 0 ≤ e n) → Summable e → (∀ (n : ℕ), g n ≤ X n - X (n + 1) + e n) → Summable g
'IsingFlow.summable_drift' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`IsingFlow.limit_of_increments`](../Ising4D/formal/Flow.lean#L79)

```lean
IsingFlow.limit_of_increments : ∀ (x : ℕ → ℝ),
  (Summable fun n => x (n + 1) - x n) → ∃ a, Filter.Tendsto x Filter.atTop (𝓝 a)
'IsingFlow.limit_of_increments' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`IsingFlow.summable_weighted_gap`](../Ising4D/formal/Flow.lean#L86)

```lean
IsingFlow.summable_weighted_gap : ∀ (u d : ℕ → ℝ),
  (∀ (n : ℕ), 0 ≤ u n) →
    (∀ (n : ℕ), 0 ≤ d n) →
      (∀ (n : ℕ), 3 * d n * u n ≤ 1) →
        Summable (IsingFlow.defect u d) → Summable fun n => 3 * d n * u n * IsingFlow.gap u n
'IsingFlow.summable_weighted_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`IsingFlow.limit_of_marginal`](../Ising4D/formal/Flow.lean#L98)

```lean
IsingFlow.limit_of_marginal : ∀ (u d : ℕ → ℝ),
  (∀ (n : ℕ), 0 ≤ u n) →
    (∀ (n : ℕ), 0 ≤ d n) →
      (∀ (n : ℕ), 3 * d n * u n ≤ 1) →
        Summable (IsingFlow.defect u d) → (¬Summable fun n => d n * u n) → Filter.Tendsto u Filter.atTop (𝓝 (1 / 3))
'IsingFlow.limit_of_marginal' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`IsingFlow.summable_adjustment`](../Ising4D/formal/Flow.lean#L123)

```lean
IsingFlow.summable_adjustment : ∀ (u d : ℕ → ℝ),
  (∀ (n : ℕ), 0 ≤ d n) →
    Filter.Tendsto u Filter.atTop (𝓝 (1 / 3)) →
      (Summable fun n => 3 * d n * u n * IsingFlow.gap u n) → Summable fun n => d n * (1 / 3 - u n)
'IsingFlow.summable_adjustment' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`IsingFlow.persistent_drift`](../Ising4D/formal/Flow.lean#L140)

```lean
IsingFlow.persistent_drift : ∀ (u d v err : ℕ → ℝ),
  (∀ (n : ℕ), 0 ≤ d n) →
    ¬Summable d →
      (∀ (n : ℕ), 0 < v n) →
        (Summable fun n => Real.log (v (n + 1)) - Real.log (v n) + d n * u n) →
          ∀ (c : ℝ),
            0 < c →
              Filter.Tendsto err Filter.atTop (𝓝 0) →
                (∀ᶠ (n : ℕ) in Filter.atTop, c * v n ^ 4 ≤ u n + err n) → ¬Summable fun n => d n * u n
'IsingFlow.persistent_drift' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`IsingFlow.log_amplitude`](../Ising4D/formal/Flow.lean#L169)

```lean
IsingFlow.log_amplitude : ∀ (u d h b : ℕ → ℝ),
  (∀ (n : ℕ), 0 ≤ u n) →
    (∀ (n : ℕ), 0 ≤ d n) →
      (∀ (n : ℕ), 3 * d n * u n ≤ 1) →
        Summable (IsingFlow.defect u d) →
          (Summable fun n => h (n + 1) - h n + d n * u n) →
            (Summable fun n => b (n + 1) - b n - d n) →
              (¬Summable fun n => d n * u n) →
                Filter.Tendsto u Filter.atTop (𝓝 (1 / 3)) ∧
                  ∃ L, Filter.Tendsto (fun n => h n + b n / 3) Filter.atTop (𝓝 L)
'IsingFlow.log_amplitude' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`IsingFlow.log_error`](../Ising4D/formal/Flow.lean#L188)

```lean
IsingFlow.log_error : ∀ (x : ℝ), 1 / 2 ≤ x → |Real.log x - (x - 1)| ≤ 2 * (x - 1) ^ 2
'IsingFlow.log_error' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`IsingFlow.log_increment_bound`](../Ising4D/formal/Flow.lean#L208)

```lean
IsingFlow.log_increment_bound : ∀ (x p : ℝ),
  -(1 / 3) ≤ p → |x - 1 - p| ≤ 1 / 6 → |Real.log x - p| ≤ 4 * p ^ 2 + 5 * |x - 1 - p|
'IsingFlow.log_increment_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`IsingFlow.summable_log_error`](../Ising4D/formal/Flow.lean#L219)

```lean
IsingFlow.summable_log_error : ∀ (x p : ℕ → ℝ),
  (∀ (i : ℕ), 0 < x i) →
    (∀ (i : ℕ), -(1 / 3) ≤ p i) →
      (Summable fun i => p i ^ 2) →
        Summable (IsingFlow.ratioError x p) → Summable fun i => Real.log (x (i + 1)) - Real.log (x i) - p i
'IsingFlow.summable_log_error' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`IsingFlow.positive_amplitude`](../Ising4D/formal/Flow.lean#L233)

```lean
IsingFlow.positive_amplitude : ∀ (u v B d err : ℕ → ℝ) (C : ℝ),
  (∀ (i : ℕ), 0 ≤ u i) →
    (∀ (i : ℕ), u i ≤ C) →
      (∀ (i : ℕ), 0 ≤ d i) →
        (∀ (i : ℕ), 3 * d i * u i ≤ 1) →
          (∀ (i : ℕ), 0 < v i) →
            (∀ (i : ℕ), 0 < B i) →
              (∀ (i : ℕ), B (i + 1) / B i - 1 = d i) →
                (Summable fun i => d i ^ 2) →
                  Summable (IsingFlow.defect u d) →
                    (Summable fun i => v (i + 1) / v i - 1 + d i * u i) →
                      ¬Summable d →
                        ∀ (c : ℝ),
                          0 < c →
                            Filter.Tendsto err Filter.atTop (𝓝 0) →
                              (∀ᶠ (n : ℕ) in Filter.atTop, c * v n ^ 4 ≤ u n + err n) →
                                Filter.Tendsto u Filter.atTop (𝓝 (1 / 3)) ∧
                                  ∃ Q, 0 < Q ∧ Filter.Tendsto (fun i => v i * B i ^ (1 / 3)) Filter.atTop (𝓝 Q)
'IsingFlow.positive_amplitude' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Overlap.lean

[13 theorems](../Ising4D/formal/Overlap.lean)

### [`IsingOverlap.amgm`](../Ising4D/formal/Overlap.lean#L25)

```lean
IsingOverlap.amgm : ∀ (x y : ℝ≥0∞), 2 * x * y ≤ x ^ 2 * IsingOverlap.hit y + IsingOverlap.hit x * y ^ 2
'IsingOverlap.amgm' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`IsingOverlap.tsum_product`](../Ising4D/formal/Overlap.lean#L40)

```lean
@IsingOverlap.tsum_product : ∀ {ι : Type u_1} {κ : Type u_2} (u : ι → ℝ≥0∞) (v : κ → ℝ≥0∞),
  (∑' (i : ι), u i) * ∑' (j : κ), v j = ∑' (i : ι) (j : κ), u i * v j
'IsingOverlap.tsum_product' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`IsingOverlap.second_moment`](../Ising4D/formal/Overlap.lean#L44)

```lean
@IsingOverlap.second_moment : ∀ {Ω : Type u_1} (w z : Ω → ℝ≥0∞),
  (∑' (i : Ω), w i * z i) ^ 2 ≤ (∑' (i : Ω), w i * z i ^ 2) * ∑' (i : Ω), w i * IsingOverlap.hit (z i)
'IsingOverlap.second_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`IsingOverlap.sum_overlap`](../Ising4D/formal/Overlap.lean#L72)

```lean
@IsingOverlap.sum_overlap : ∀ {V : Type u_1} [inst : AddCommGroup V] (u v : V → ℝ≥0∞),
  ∑' (b : V), IsingOverlap.overlap u v b = (∑' (x : V), u x) * ∑' (y : V), v y
'IsingOverlap.sum_overlap' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`IsingOverlap.square_expansion`](../Ising4D/formal/Overlap.lean#L80)

```lean
@IsingOverlap.square_expansion : ∀ {V : Type u_1} [inst : AddCommGroup V] (u v : V → ℝ≥0∞) (b : V),
  IsingOverlap.overlap u v b ^ 2 =
    ∑' (d : V), IsingOverlap.overlap (fun x => u x * u (x + d)) (fun y => v y * v (y + d)) b
'IsingOverlap.square_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`IsingOverlap.sum_overlap_sq`](../Ising4D/formal/Overlap.lean#L92)

```lean
@IsingOverlap.sum_overlap_sq : ∀ {V : Type u_1} [inst : AddCommGroup V] (u v : V → ℝ≥0∞),
  ∑' (b : V), IsingOverlap.overlap u v b ^ 2 = ∑' (d : V), IsingOverlap.corr u d * IsingOverlap.corr v d
'IsingOverlap.sum_overlap_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`IsingOverlap.pair_sum`](../Ising4D/formal/Overlap.lean#L104)

```lean
@IsingOverlap.pair_sum : ∀ {Ω : Type u_1} {V : Type u_2} (p : Ω → ℝ≥0∞) (f : Ω × Ω × V → ℝ≥0∞),
  ∑' (z : Ω × Ω × V), IsingOverlap.pairW p z * f z = ∑' (i : Ω) (j : Ω), p i * p j * ∑' (b : V), f (i, j, b)
'IsingOverlap.pair_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`IsingOverlap.pair_product`](../Ising4D/formal/Overlap.lean#L112)

```lean
@IsingOverlap.pair_product : ∀ {Ω : Type u_1} (p u : Ω → ℝ≥0∞),
  ∑' (i : Ω) (j : Ω), p i * p j * (u i * u j) = (∑' (i : Ω), p i * u i) ^ 2
'IsingOverlap.pair_product' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`IsingOverlap.mean_overlap`](../Ising4D/formal/Overlap.lean#L117)

```lean
@IsingOverlap.mean_overlap : ∀ {Ω : Type u_1} {V : Type u_2} [inst : AddCommGroup V] (p : Ω → ℝ≥0∞) (S : Ω → V → ℝ≥0∞),
  ∑' (z : Ω × Ω × V), IsingOverlap.pairW p z * IsingOverlap.mark S z = (∑' (i : Ω), p i * ∑' (x : V), S i x) ^ 2
'IsingOverlap.mean_overlap' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`IsingOverlap.square_overlap`](../Ising4D/formal/Overlap.lean#L123)

```lean
@IsingOverlap.square_overlap : ∀ {Ω : Type u_1} {V : Type u_2} [inst : AddCommGroup V] (p : Ω → ℝ≥0∞)
  (S : Ω → V → ℝ≥0∞),
  ∑' (z : Ω × Ω × V), IsingOverlap.pairW p z * IsingOverlap.mark S z ^ 2 =
    ∑' (d : V), (∑' (i : Ω), p i * IsingOverlap.corr (S i) d) ^ 2
'IsingOverlap.square_overlap' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`IsingOverlap.corr_bound`](../Ising4D/formal/Overlap.lean#L135)

```lean
@IsingOverlap.corr_bound : ∀ {Ω : Type u_1} {V : Type u_2} [inst : AddCommGroup V] (p : Ω → ℝ≥0∞) (S : Ω → V → ℝ≥0∞)
  (G : V → ℝ≥0∞),
  (∀ (x d : V), ∑' (i : Ω), p i * (S i x * S i (x + d)) ≤ G x * G d + G (x + d) * G d) →
    ∀ (d : V), ∑' (i : Ω), p i * IsingOverlap.corr (S i) d ≤ (2 * ∑' (x : V), G x) * G d
'IsingOverlap.corr_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`IsingOverlap.sum_square_bound`](../Ising4D/formal/Overlap.lean#L147)

```lean
@IsingOverlap.sum_square_bound : ∀ {Ω : Type u_1} {V : Type u_2} [inst : AddCommGroup V] (p : Ω → ℝ≥0∞)
  (S : Ω → V → ℝ≥0∞) (G : V → ℝ≥0∞),
  (∀ (x d : V), ∑' (i : Ω), p i * (S i x * S i (x + d)) ≤ G x * G d + G (x + d) * G d) →
    ∑' (z : Ω × Ω × V), IsingOverlap.pairW p z * IsingOverlap.mark S z ^ 2 ≤
      4 * (∑' (x : V), G x) ^ 2 * ∑' (d : V), G d ^ 2
'IsingOverlap.sum_square_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`IsingOverlap.pivotal_bound`](../Ising4D/formal/Overlap.lean#L161)

```lean
@IsingOverlap.pivotal_bound : ∀ {Ω : Type u_1} {V : Type u_2} [inst : AddCommGroup V] (p : Ω → ℝ≥0∞) (S : Ω → V → ℝ≥0∞)
  (G : V → ℝ≥0∞) (χ a g : ℝ≥0∞),
  ∑' (x : V), G x = χ →
    χ ≠ 0 →
      χ ≠ ⊤ →
        χ * a ≤ ∑' (i : Ω), p i * ∑' (x : V), S i x →
          ∑' (z : Ω × Ω × V), IsingOverlap.pairW p z * IsingOverlap.hit (IsingOverlap.mark S z) ≤ χ ^ 2 * g →
            (∀ (x d : V), ∑' (i : Ω), p i * (S i x * S i (x + d)) ≤ G x * G d + G (x + d) * G d) →
              a ^ 4 ≤ (4 * ∑' (d : V), G d ^ 2) * g
'IsingOverlap.pivotal_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Residual.lean

[6 theorems](../Ising4D/formal/Residual.lean)

### [`IsingResidual.capped`](../Ising4D/formal/Residual.lean#L25)

```lean
@IsingResidual.capped : ∀ {a : ℝ} {v : ℕ → ℝ} (i : ℕ),
  (∀ l < i, 0 ≤ a * v l ∧ a * v l ≤ 1) → 0 ≤ IsingResidual.residual a v i ∧ IsingResidual.residual a v i ≤ 1
'IsingResidual.capped' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`IsingResidual.telescope`](../Ising4D/formal/Residual.lean#L33)

```lean
IsingResidual.telescope : ∀ (a : ℝ) (v : ℕ → ℝ) (k : ℕ),
  1 = IsingResidual.residual a v k + a * ∑ i ∈ Finset.range k, IsingResidual.residual a v i * v i
'IsingResidual.telescope' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`IsingResidual.Estimates.endpoint_variation`](../Ising4D/formal/Residual.lean#L73)

```lean
@IsingResidual.Estimates.endpoint_variation : ∀ {Y : Type u_1} {Z : Type u_2} [inst : Fintype Z] {k : ℕ} {a ε : ℝ}
  (E : IsingResidual.Estimates Y Z k a ε),
  ∀ i ≤ k, ∀ {y y' : Y}, y ∈ E.S i → y' ∈ E.S i → |E.P i y - E.P i y'| ≤ 2 * ↑i * a * ε
'IsingResidual.Estimates.endpoint_variation' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`IsingResidual.Estimates.averaged_gap`](../Ising4D/formal/Residual.lean#L95)

```lean
@IsingResidual.Estimates.averaged_gap : ∀ {Y : Type u_1} {Z : Type u_2} [inst : Fintype Z] {k : ℕ} {a ε : ℝ}
  (E : IsingResidual.Estimates Y Z k a ε),
  ∀ i < k, ∀ {y : Y}, y ∈ E.S i → |∑ z, E.mu i z * E.P i (E.next i z) - E.P i y| ≤ 2 * ↑i * a * ε
'IsingResidual.Estimates.averaged_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`IsingResidual.Estimates.geometric_approximation`](../Ising4D/formal/Residual.lean#L110)

```lean
@IsingResidual.Estimates.geometric_approximation : ∀ {Y : Type u_1} {Z : Type u_2} [inst : Fintype Z] {k : ℕ} {a ε : ℝ}
  (E : IsingResidual.Estimates Y Z k a ε), ∀ i ≤ k, ∀ {y : Y}, y ∈ E.S i → |E.P i y - (1 - a) ^ i| ≤ ↑i ^ 2 * a * ε
'IsingResidual.Estimates.geometric_approximation' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`IsingResidual.Estimates.remainder_bound`](../Ising4D/formal/Residual.lean#L136)

```lean
@IsingResidual.Estimates.remainder_bound : ∀ {Y : Type u_1} {Z : Type u_2} [inst : Fintype Z] {k : ℕ} {a ε : ℝ}
  (E : IsingResidual.Estimates Y Z k a ε) {y : Y}, y ∈ E.S k → E.P k y ≤ rexp (-↑k * a) + ↑k ^ 2 * a * ε
'IsingResidual.Estimates.remainder_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Switch.lean

[11 theorems](../Ising4D/formal/Switch.lean)

### [`CurrentSwitch.bit_cancel`](../Ising4D/formal/Switch.lean#L32)

```lean
CurrentSwitch.bit_cancel : ∀ (x y : Fin 2), x + y + y = x
'CurrentSwitch.bit_cancel' depends on axioms: [propext]
```

### [`CurrentSwitch.bit_second`](../Ising4D/formal/Switch.lean#L36)

```lean
CurrentSwitch.bit_second : ∀ (x y : Fin 2), 1 - (x + y) = 1 - x + y
'CurrentSwitch.bit_second' depends on axioms: [propext]
```

### [`CurrentSwitch.add_cancel`](../Ising4D/formal/Switch.lean#L40)

```lean
@CurrentSwitch.add_cancel : ∀ {E : Type u_1} (c t : CurrentSwitch.Bits E), c + t + t = c
'CurrentSwitch.add_cancel' depends on axioms: [propext, Quot.sound]
```

### [`CurrentSwitch.second_add`](../Ising4D/formal/Switch.lean#L44)

```lean
@CurrentSwitch.second_add : ∀ {E : Type u_1} (c t : CurrentSwitch.Bits E),
  CurrentSwitch.second (c + t) = CurrentSwitch.second c + t
'CurrentSwitch.second_add' depends on axioms: [propext, Quot.sound]
```

### [`CurrentSwitch.boundary_add`](../Ising4D/formal/Switch.lean#L54)

```lean
@CurrentSwitch.boundary_add : ∀ {E : Type u_1} {V : Type u_2} (G : CurrentSwitch.Graph E V)
  (c t : CurrentSwitch.Bits E), G.boundary (c + t) = G.boundary c + G.boundary t
'CurrentSwitch.boundary_add' depends on axioms: [propext, Quot.sound]
```

### [`CurrentSwitch.source_change`](../Ising4D/formal/Switch.lean#L62)

```lean
@CurrentSwitch.source_change : ∀ {E : Type u_1} {V : Type u_2} (G : CurrentSwitch.Graph E V)
  (A B D : CurrentSwitch.Bits V) (c t : CurrentSwitch.Bits E),
  G.boundary t = D → (CurrentSwitch.HasSources G A B c ↔ CurrentSwitch.HasSources G (A + D) (B + D) (c + t))
'CurrentSwitch.source_change' depends on axioms: [propext, Quot.sound]
```

### [`CurrentSwitch.boundary_cut`](../Ising4D/formal/Switch.lean#L75)

```lean
@CurrentSwitch.boundary_cut : ∀ {E : Type u_1} {V : Type u_2} (G : CurrentSwitch.Graph E V) (c : CurrentSwitch.Bits E)
  (S : V → Prop),
  CurrentSwitch.ClosedOn G c S → G.boundary (CurrentSwitch.cut (S ∘ G.left) c) = CurrentSwitch.cut S (G.boundary c)
'CurrentSwitch.boundary_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`CurrentSwitch.from_components`](../Ising4D/formal/Switch.lean#L95)

```lean
@CurrentSwitch.from_components : ∀ {E : Type u_1} {V : Type u_2} (G : CurrentSwitch.Graph E V) (I O : E → Prop)
  (c : CurrentSwitch.Bits E) (S T : V → Prop) (D : CurrentSwitch.Bits V),
  CurrentSwitch.ClosedOn G c S →
    CurrentSwitch.ClosedOn G (CurrentSwitch.second c) T →
      (∀ (e : E), I e → ¬S (G.left e) ∧ ¬T (G.left e)) →
        (∀ (e : E), O e → S (G.left e) ∧ T (G.left e)) →
          CurrentSwitch.cut S (G.boundary c) + CurrentSwitch.cut T (G.boundary (CurrentSwitch.second c)) = D →
            ∃ t, CurrentSwitch.GoodToggle G I O D t
'CurrentSwitch.from_components' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`CurrentSwitch.read_switch`](../Ising4D/formal/Switch.lean#L118)

```lean
@CurrentSwitch.read_switch : ∀ {E : Type u_1} {V : Type u_2} {M : Type u_3} (G : CurrentSwitch.Graph E V)
  (I O : E → Prop) (D : CurrentSwitch.Bits V) (F : CurrentSwitch.Bits E → CurrentSwitch.Bits E → M),
  CurrentSwitch.Reads I O F →
    ∀ (c t : CurrentSwitch.Bits E),
      CurrentSwitch.GoodToggle G I O D t → F c c = F (c + t) (CurrentSwitch.second (c + t))
'CurrentSwitch.read_switch' depends on axioms: [propext, Quot.sound]
```

### [`CurrentSwitch.constrained_switch`](../Ising4D/formal/Switch.lean#L138)

```lean
@CurrentSwitch.constrained_switch : ∀ {E : Type u_1} {V : Type u_2} {M : Type u_3} [inst : AddCommMonoid M]
  [inst_1 : Fintype E] [inst_2 : DecidableEq E] (G : CurrentSwitch.Graph E V) (I O : E → Prop)
  (A B D : CurrentSwitch.Bits V) (F : CurrentSwitch.Bits E → CurrentSwitch.Bits E → M),
  CurrentSwitch.Reads I O F →
    (∃ t, CurrentSwitch.GoodToggle G I O D t) →
      ∑ c, CurrentSwitch.restricted G A B (fun k => F k k) c =
        ∑ c, CurrentSwitch.restricted G (A + D) (B + D) (fun k => F k (CurrentSwitch.second k)) c
'CurrentSwitch.constrained_switch' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`CurrentSwitch.unrestricted_switch`](../Ising4D/formal/Switch.lean#L155)

```lean
@CurrentSwitch.unrestricted_switch : ∀ {E : Type u_1} {V : Type u_2} {M : Type u_3} [inst : AddCommMonoid M]
  [inst_1 : Fintype E] [inst_2 : DecidableEq E] (G : CurrentSwitch.Graph E V) (A B D : CurrentSwitch.Bits V) (w : M),
  (∃ t, G.boundary t = D) →
    ∑ c, CurrentSwitch.restricted G A B (fun x => w) c = ∑ c, CurrentSwitch.restricted G (A + D) (B + D) (fun x => w) c
'CurrentSwitch.unrestricted_switch' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Transfer.lean

[6 theorems](../Ising4D/formal/Transfer.lean)

### [`AnnulusTransfer.double_subtract`](../Ising4D/formal/Transfer.lean#L34)

```lean
@AnnulusTransfer.double_subtract : ∀ {X : Type u_1} {Y : Type u_2} {U : Type u_3} {V : Type u_4} {Z : Type u_5}
  [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype U] [inst_3 : Fintype V] [inst_4 : Fintype Z] (μ : Z → ℝ)
  (ψ : Z → U → V → ℝ) (F : X → Y → ℝ) (L L₀ : Z → X → U → ℝ) (R R₀ : Z → Y → V → ℝ),
  AnnulusTransfer.join μ ψ F (L - L₀) (R - R₀) =
    AnnulusTransfer.join μ ψ F L R - AnnulusTransfer.join μ ψ F L₀ R - AnnulusTransfer.join μ ψ F L R₀ +
      AnnulusTransfer.join μ ψ F L₀ R₀
'AnnulusTransfer.double_subtract' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`AnnulusTransfer.point_bound`](../Ising4D/formal/Transfer.lean#L52)

```lean
@AnnulusTransfer.point_bound : ∀ {l r p f K : ℝ}, |p| ≤ K → |f| ≤ 1 → |l * r * p * f| ≤ K * (|l| * |r|)
'AnnulusTransfer.point_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`AnnulusTransfer.bound_sum`](../Ising4D/formal/Transfer.lean#L60)

```lean
@AnnulusTransfer.bound_sum : ∀ {X : Type u_1} {Y : Type u_2} {U : Type u_3} {V : Type u_4} {Z : Type u_5}
  [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype U] [inst_3 : Fintype V] (ψ : Z → U → V → ℝ) (F : X → Y → ℝ)
  (L : Z → X → U → ℝ) (R : Z → Y → V → ℝ) (z : Z) (K : ℝ),
  (∀ (z : Z) (u : U) (v : V), |ψ z u v| ≤ K) →
    (∀ (x : X) (y : Y), |F x y| ≤ 1) →
      |∑ x, ∑ u, ∑ y, ∑ v, L z x u * R z y v * ψ z u v * F x y| ≤ K * ((∑ x, ∑ u, |L z x u|) * ∑ y, ∑ v, |R z y v|)
'AnnulusTransfer.bound_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`AnnulusTransfer.signed_bound`](../Ising4D/formal/Transfer.lean#L79)

```lean
@AnnulusTransfer.signed_bound : ∀ {X : Type u_1} {Y : Type u_2} {U : Type u_3} {V : Type u_4} {Z : Type u_5}
  [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype U] [inst_3 : Fintype V] [inst_4 : Fintype Z] (μ : Z → ℝ)
  (ψ : Z → U → V → ℝ) (F : X → Y → ℝ) (L : Z → X → U → ℝ) (R : Z → Y → V → ℝ) {K a b : ℝ},
  (∀ (z : Z), 0 ≤ μ z) →
    ∑ z, μ z = 1 →
      0 ≤ K →
        0 ≤ a →
          (∀ (z : Z) (u : U) (v : V), |ψ z u v| ≤ K) →
            (∀ (x : X) (y : Y), |F x y| ≤ 1) →
              (∀ (z : Z), ∑ x, ∑ u, |L z x u| ≤ a) →
                (∀ (z : Z), ∑ y, ∑ v, |R z y v| ≤ b) → |AnnulusTransfer.join μ ψ F L R| ≤ K * (a * b)
'AnnulusTransfer.signed_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`AnnulusTransfer.quadratic_error`](../Ising4D/formal/Transfer.lean#L103)

```lean
@AnnulusTransfer.quadratic_error : ∀ {X : Type u_1} {Y : Type u_2} {U : Type u_3} {V : Type u_4} {Z : Type u_5}
  [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype U] [inst_3 : Fintype V] [inst_4 : Fintype Z] (μ : Z → ℝ)
  (ψ : Z → U → V → ℝ) (F : X → Y → ℝ) (L L₀ : Z → X → U → ℝ) (R R₀ : Z → Y → V → ℝ) {m p K a b ε : ℝ},
  (∀ (z : Z), 0 ≤ μ z) →
    ∑ z, μ z = 1 →
      0 ≤ K →
        0 ≤ a →
          (∀ (z : Z) (u : U) (v : V), |ψ z u v| ≤ K) →
            (∀ (x : X) (y : Y), |F x y| ≤ 1) →
              (∀ (z : Z), ∑ x, ∑ u, |L z x u - L₀ z x u| ≤ a) →
                (∀ (z : Z), ∑ y, ∑ v, |R z y v - R₀ z y v| ≤ b) →
                  |m - AnnulusTransfer.join μ ψ F L R| ≤ ε →
                    |p - AnnulusTransfer.join μ ψ F L R₀| ≤ ε →
                      |p - AnnulusTransfer.join μ ψ F L₀ R| ≤ ε →
                        |p - AnnulusTransfer.join μ ψ F L₀ R₀| ≤ ε → |m - p| ≤ K * (a * b) + 4 * ε
'AnnulusTransfer.quadratic_error' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [`AnnulusTransfer.dyadic_decay`](../Ising4D/formal/Transfer.lean#L122)

```lean
AnnulusTransfer.dyadic_decay : ∀ (E : ℕ → ℝ) (q r : ℝ),
  2 ≤ q →
    (∀ (i : ℕ), 0 ≤ E i) →
      E 0 ≤ r / q ^ 12 →
        (∀ (i : ℕ), E (i + 1) ≤ q ^ 10 * E i ^ 2 + r ^ 2 ^ (i + 1) / q ^ 14) → ∀ (k : ℕ), E k ≤ r ^ 2 ^ k / q ^ 12
'AnnulusTransfer.dyadic_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
```
