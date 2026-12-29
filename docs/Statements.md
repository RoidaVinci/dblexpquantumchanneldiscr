# Statements checked by Lean

[Equation index](Equations.md) · [Notation](PaperMap.md) · [Challenge](../Challenge.lean) · [Offline reader](../Read.html)

The types below include section variables. Each heading links to the declaration.

- [Paper statements](#group-1)
- [Classification and the parallel bound](#group-2)
- [Shareability and replacement noise](#group-3)
- [Detector, qutrit and finite optimum](#group-4)
- [Physical ports and the surviving records](#group-5)
- [Sign loss, reversal and recovery](#group-6)
- [The two-call experiment and Figure 2](#group-7)
- [The general curve in B.5 and B.6](#group-8)
- [The balanced detector and its numerical bounds](#group-9)
- [Measurable classical records](#group-10)
- [Dephasing and capacity](#group-11)
- [Batch schedules and error bounds](#group-12)
- [Tensor inputs and the operational batch model](#group-13)

<a id="group-1"></a>

## Paper statements

### [Paper.height_recursion](../Challenge.lean#L26)

[(5), p. 2](../paper/Quantum_Discrimination_and_Memory.pdf#page=2)

```lean
Quantum.Paper.height_recursion {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] (U V : Height.Space E F) (j : ℕ) (x : E) :
  Height.level U V 0 = ⊤ ∧
    (x ∈ Height.level U V (j + 1) ↔
      x ∈ Height.level U V j ∧ ∀ X ∈ U, ∀ Y ∈ V, (∀ z ∈ Height.level U V j, X z = Y z) → X x = 0)
```

### [Paper.theorem1](../Challenge.lean#L58)

[Theorem 1, p. 2](../paper/Quantum_Discrimination_and_Memory.pdf#page=2) · [(6), p. 2](../paper/Quantum_Discrimination_and_Memory.pdf#page=2)

```lean
Quantum.Paper.theorem1 {I J E F : Type} [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {A : Individual.Channel I E F} {B : Individual.Channel J E F}
  (distinct : General.channelAction A ≠ General.channelAction B) :
  ((LinearMap.id ∈ Height.crossSpan (Height.space A) (Height.space B) ∨
        IsLeast {j | Height.level (Height.space A) (Height.space B) j = ⊥} 1) ∧
      ∃ c C,
        0 < c ∧
          0 < C ∧
            ∀ (n : ℕ),
              0 < n →
                0 < Paper.P A B 1 n ∧ c * ↑n ≤ -Real.log (Paper.P A B 1 n) ∧ -Real.log (Paper.P A B 1 n) ≤ C * ↑n) ∨
    (LinearMap.id ∉ Height.crossSpan (Height.space A) (Height.space B) ∧
        (∃ j,
            Height.level (Height.space A) (Height.space B) j ≠ ⊥ ∧
              ∀ (k : ℕ),
                Height.level (Height.space A) (Height.space B) (j + k) =
                  Height.level (Height.space A) (Height.space B) j) ∧
          ∃ n, 0 ∈ Paper.errors A B 1 n) ∨
      LinearMap.id ∉ Height.crossSpan (Height.space A) (Height.space B) ∧
        ∃ h,
          2 ≤ h ∧
            IsLeast {j | Height.level (Height.space A) (Height.space B) j = ⊥} h ∧
              ∃ L,
                0 < L ∧
                  (∀ (n : ℕ), 0 < Paper.P A B 1 n) ∧
                    ∃ C, 0 ≤ C ∧ ∀ (n : ℕ), |-Real.log (Paper.P A B 1 n) - L * ↑h ^ n| ≤ C * (↑n + 1)
```

### [Paper.theorem1_spans](../Challenge.lean#L77)

[(6), p. 2](../paper/Quantum_Discrimination_and_Memory.pdf#page=2)

```lean
Quantum.Paper.theorem1_spans {I J E F : Type} [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {A : Individual.Channel I E F} {B : Individual.Channel J E F} {I' J' : Type} [Fintype I'] [Fintype J']
  {A' : Individual.Channel I' E F} {B' : Individual.Channel J' E F} {h : ℕ} (a : Height.space A' = Height.space A)
  (b : Height.space B' = Height.space B) (e : LinearMap.id ∉ Height.crossSpan (Height.space A) (Height.space B))
  (height : Height.HasHeight (Height.space A) (Height.space B) h) (hh : 1 < h) :
  ∃ L, 0 < L ∧ Paper.heightLaw (Paper.P A B 1) h L ∧ Paper.heightLaw (Paper.P A' B' 1) h L
```

### [Paper.theorem1_parallel](../Challenge.lean#L95)

[(7), p. 2](../paper/Quantum_Discrimination_and_Memory.pdf#page=2) · [A.4, p. 10](../paper/Quantum_Discrimination_and_Memory.pdf#page=10)

```lean
Quantum.Paper.theorem1_parallel {I J : Type} [Fintype I] [Fintype J] {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X]
  (a : I → FilterPower.Op X Y) (b : J → FilterPower.Op X Y) {d : ℕ}
  (height : Height.level (FilterPower.spans a) (FilterPower.spans b) (d + 1) = ⊥) :
  ∃ C,
    0 < C ∧
      ∀ (n : ℕ),
        0 < n →
          0 < FilterPower.optimum a b n ∧
            -Real.log (FilterPower.optimum a b n) ≤ 2 * ↑d * ↑n * Real.log ↑n + 2 * ↑n * Real.log C + Real.log 8
```

### [Paper.theorem1_sharp](../Challenge.lean#L104)

[(7), p. 2](../paper/Quantum_Discrimination_and_Memory.pdf#page=2) · [A.4, p. 10](../paper/Quantum_Discrimination_and_Memory.pdf#page=10)

```lean
Quantum.Paper.theorem1_sharp (d : ℕ) (hd : 0 < d) :
  ∃ k D L C,
    Height.HasHeight (Height.space (Parallel.Measurement.first d)) (Height.space (Parallel.Measurement.second D))
        (d + 1) ∧
      LinearMap.id ∉
          Height.crossSpan (Height.space (Parallel.Measurement.first d))
            (Height.space (Parallel.Measurement.second D)) ∧
        0 < L ∧
          Paper.heightLaw (Paper.P (Parallel.Measurement.first d) (Parallel.Measurement.second D) 1) (d + 1) L ∧
            0 ≤ C ∧
              ∀ (n : ℕ),
                0 < n →
                  0 < Parallel.Measurement.optimum D n ∧
                    |-Real.log (Parallel.Measurement.optimum D n) - 2 * ↑d * ↑n * Real.log ↑n| ≤ C * ↑n
```

### [Paper.one_call_power](../Challenge.lean#L117)

[(9), p. 3](../paper/Quantum_Discrimination_and_Memory.pdf#page=3) · [A.3, p. 8](../paper/Quantum_Discrimination_and_Memory.pdf#page=8)

```lean
Quantum.Paper.one_call_power {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {d : ℕ} (U V : Height.Space E F)
  (height : IsLeast {j | Height.level U V j = ⊥} (d + 1)) :
  ∃ a b,
    0 < a ∧
      0 < b ∧
        ∀ δ ∈ Set.Icc 0 (1 / 2),
          a * δ ^ (d + 1) ≤ 1 - Height.gain U V (1 - δ) ∧ 1 - Height.gain U V (1 - δ) ≤ b * δ ^ (d + 1)
```

### [Paper.error_sandwich](../Challenge.lean#L125)

[(10), p. 3](../paper/Quantum_Discrimination_and_Memory.pdf#page=3) · [A.2, p. 7](../paper/Quantum_Discrimination_and_Memory.pdf#page=7)

```lean
Quantum.Paper.error_sandwich {I J E F : Type} [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {A : Individual.Channel I E F} {B : Individual.Channel J E F} {d : ℕ}
  (e : LinearMap.id ∉ Height.crossSpan (Height.space A) (Height.space B))
  (height : Height.HasHeight (Height.space A) (Height.space B) (d + 1)) (hd : 1 < d + 1) :
  ∃ C,
    0 ≤ C ∧
      ∀ (n : ℕ),
        have c := (General.curve A B)^[n] 0;
        Real.exp (-C * (↑n + 1)) * (1 - c) ≤ 2 * Paper.P A B 1 n ∧ 2 * Paper.P A B 1 n ≤ 1 - c
```

### [Paper.backward_rule](../Challenge.lean#L142)

[(8), p. 3](../paper/Quantum_Discrimination_and_Memory.pdf#page=3) · [A.1, p. 5](../paper/Quantum_Discrimination_and_Memory.pdf#page=5) · [(C5), p. 24](../paper/Quantum_Discrimination_and_Memory.pdf#page=24)

```lean
Quantum.Paper.backward_rule {I J E F : Type} [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [Nontrivial E]
  (A : Individual.Channel I E F) (B : Individual.Channel J E F) {m : ℕ} (hm : 0 < m) (n : ℕ) :
  IsGreatest (Physical.overlaps A B m n) ((fun t => General.curve A B (t ^ m))^[n] 0)
```

### [Paper.perfect_at_budget](../Challenge.lean#L148)

[(8), p. 3](../paper/Quantum_Discrimination_and_Memory.pdf#page=3) · [A.1, p. 5](../paper/Quantum_Discrimination_and_Memory.pdf#page=5) · [(C5), p. 24](../paper/Quantum_Discrimination_and_Memory.pdf#page=24)

```lean
Quantum.Paper.perfect_at_budget {I J E F : Type} [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [Nontrivial E]
  (A : Individual.Channel I E F) (B : Individual.Channel J E F) {m : ℕ} (hm : 0 < m) (n : ℕ) :
  0 ∈ Paper.errors A B m n ↔ (fun t => General.curve A B (t ^ m))^[n] 0 = 1
```

### [Paper.cutoff_formula](../Challenge.lean#L155)

[(11), p. 3](../paper/Quantum_Discrimination_and_Memory.pdf#page=3) · [(C6), p. 24](../paper/Quantum_Discrimination_and_Memory.pdf#page=24)

```lean
Quantum.Paper.cutoff_formula (g : ℝ → ℝ) :
  have U := {u | u ∈ Set.Ioo 0 1 ∧ g u < 1};
  Cutoff.cutoff g = if U.Nonempty then ↑(sInf ((fun u => Real.log u / Real.log (g u)) '' U)) else ⊤
```

### [Paper.theorem2](../Challenge.lean#L162)

[(6), p. 2](../paper/Quantum_Discrimination_and_Memory.pdf#page=2) · [Theorem 2, p. 3](../paper/Quantum_Discrimination_and_Memory.pdf#page=3) · [C.2, p. 23](../paper/Quantum_Discrimination_and_Memory.pdf#page=23) · [Theorem 2 restated, p. 24](../paper/Quantum_Discrimination_and_Memory.pdf#page=24) · [(C7), p. 24](../paper/Quantum_Discrimination_and_Memory.pdf#page=24)

```lean
Quantum.Paper.theorem2 {I J E F : Type} [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {A : Individual.Channel I E F} {B : Individual.Channel J E F} {h m : ℕ} (hm : 0 < m) (hh : 1 < h)
  (e : LinearMap.id ∉ Height.crossSpan (Height.space A) (Height.space B))
  (height : Height.HasHeight (Height.space A) (Height.space B) h) (fast : ↑↑m < Cutoff.cutoff (General.curve A B)) :
  ∃ p L,
    (∀ (n : ℕ), p n ∈ FixedSymmetric.risks A B (m - 1) n) ∧
      0 < L ∧
        Filter.Tendsto (fun n => -Real.log (1 - (fun t => General.curve A B (t ^ m))^[n] 0) / ↑h ^ n) Filter.atTop
            (nhds L) ∧
          Paper.heightLaw p h L ∧ Paper.heightLaw (Paper.P A B m) h L
```

### [Paper.theorem2_infinite](../Challenge.lean#L179)

[Theorem 2, p. 3](../paper/Quantum_Discrimination_and_Memory.pdf#page=3) · [Theorem 2 restated, p. 24](../paper/Quantum_Discrimination_and_Memory.pdf#page=24)

```lean
Quantum.Paper.theorem2_infinite {I J E F : Type} [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {A : Individual.Channel I E F} {B : Individual.Channel J E F} {j m : ℕ} (hm : 0 < m)
  (e : LinearMap.id ∉ Height.crossSpan (Height.space A) (Height.space B))
  (nonzero : Height.level (Height.space A) (Height.space B) j ≠ ⊥)
  (stable : Height.level (Height.space A) (Height.space B) (j + 1) = Height.level (Height.space A) (Height.space B) j) :
  (∃ n, 0 ∈ FixedSymmetric.risks A B (m - 1) n) ↔ ↑↑m < Cutoff.cutoff (General.curve A B)
```

### [Paper.theorem2_exponential](../Challenge.lean#L190)

[Theorem 2, p. 3](../paper/Quantum_Discrimination_and_Memory.pdf#page=3) · [(11), p. 3](../paper/Quantum_Discrimination_and_Memory.pdf#page=3) · [Theorem 2 restated, p. 24](../paper/Quantum_Discrimination_and_Memory.pdf#page=24)

```lean
Quantum.Paper.theorem2_exponential {I J E F : Type} [Fintype I] [Fintype J] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {A : Individual.Channel I E F} {B : Individual.Channel J E F} {m : ℕ} (hm : 0 < m)
  (distinct : General.channelAction A ≠ General.channelAction B)
  (slow :
    (LinearMap.id ∈ Height.crossSpan (Height.space A) (Height.space B) ∨
        Height.HasHeight (Height.space A) (Height.space B) 1) ∨
      LinearMap.id ∉ Height.crossSpan (Height.space A) (Height.space B) ∧
        Height.level (Height.space A) (Height.space B) 1 ≠ ⊥ ∧ Cutoff.cutoff (General.curve A B) ≤ ↑↑m) :
  ∃ c C,
    0 < c ∧
      0 < C ∧
        ∀ (n : ℕ),
          0 < n → 0 < Paper.P A B m n ∧ c * ↑n ≤ -Real.log (Paper.P A B m n) ∧ -Real.log (Paper.P A B m n) ≤ C * ↑n
```

### [Paper.replacement](../Challenge.lean#L203)

[Noise, p. 2](../paper/Quantum_Discrimination_and_Memory.pdf#page=2)

```lean
Quantum.Paper.replacement {I J E F : Type} [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {D : Type} [Fintype D]
  (A : Individual.Channel I E F) (B : Individual.Channel J E F) (W : Individual.Channel D E F) {η : ℝ}
  (he : η ∈ Set.Icc 0 1) (n : ℕ) :
  Crossover.expectation η n (Hidden.clean A B) ≤ Hidden.noisy A B W n η ∧
    Hidden.noisy A B W n η ≤ Hidden.clean A B n + ↑n * η
```

### [Paper.qutrit_transition](../Challenge.lean#L212)

[Sharing for spins, p. 4](../paper/Quantum_Discrimination_and_Memory.pdf#page=4) · [C.3, p. 26](../paper/Quantum_Discrimination_and_Memory.pdf#page=26)

```lean
Quantum.Paper.qutrit_transition :
  ∃ L,
    0 < L ∧
      Paper.heightLaw (Paper.P QutritDevice.plus QutritDevice.minus 4) 2 L ∧
        ∃ c C,
          0 < c ∧
            0 < C ∧
              ∀ (n : ℕ),
                0 < n →
                  0 < Paper.P QutritDevice.plus QutritDevice.minus 5 n ∧
                    c * ↑n ≤ -Real.log (Paper.P QutritDevice.plus QutritDevice.minus 5 n) ∧
                      -Real.log (Paper.P QutritDevice.plus QutritDevice.minus 5 n) ≤ C * ↑n
```

### [Paper.common_mass_jump](../Challenge.lean#L227)

[(2), p. 1](../paper/Quantum_Discrimination_and_Memory.pdf#page=1)

```lean
Quantum.Paper.common_mass_jump :
  IsGreatest (Spin.Jump.fullMasses 0) 1 ∧
    (∀ z ∈ Set.Ioo 0 1, IsGreatest (Spin.Jump.fullMasses z) (z / 2)) ∧
      ¬ContinuousWithinAt (fun z => sSup (Spin.Jump.fullMasses z)) (Set.Icc 0 1) 0
```

### [Paper.one_qubit](../Challenge.lean#L235)

[(3), p. 2](../paper/Quantum_Discrimination_and_Memory.pdf#page=2) · [Two calls, p. 4](../paper/Quantum_Discrimination_and_Memory.pdf#page=4) · [B.3, p. 15](../paper/Quantum_Discrimination_and_Memory.pdf#page=15)

```lean
Quantum.Paper.one_qubit (n : ℕ) :
  have p := Spin.Circuit.optimum Spin.balanced n;
  (∃ f, Spin.Ports.Experiment Spin.Bit n f ∧ (f true (Spin.front 1) + f false (Spin.front 1)) / 2 = p) ∧
    (∀ {H : Type} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] (f : Bool → H → ℝ),
        Spin.Ports.Experiment H n f → ∀ (x : H), ‖x‖ = 1 → p ≤ (f true x + f false x) / 2) ∧
      IsLeast (Paper.errors QutritDevice.plus QutritDevice.minus 1 n) p
```

### [Paper.balanced_rate](../Challenge.lean#L244)

[(4), p. 2](../paper/Quantum_Discrimination_and_Memory.pdf#page=2)

```lean
Quantum.Paper.balanced_rate :
  (∀ (n : ℕ),
      0 < Spin.Circuit.optimum Spin.balanced n ∧ Spin.Circuit.optimum Spin.balanced n ≤ 1 / (2 * (2 ^ 2 ^ n - 1))) ∧
    Paper.heightLaw (Paper.P QutritDevice.plus QutritDevice.minus 1) 2 (Real.log 2)
```

### [Paper.phase_capacity](../Challenge.lean#L256)

[Capacity, p. 3](../paper/Quantum_Discrimination_and_Memory.pdf#page=3) · [C.4, p. 26](../paper/Quantum_Discrimination_and_Memory.pdf#page=26)

```lean
Quantum.Paper.phase_capacity {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
  have q := 1 + (p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2;
  Capacity.quantumCapacity (Spin.Coding.phase p) / Real.log 2 = q ∧
    Capacity.quantumCapacity (Spin.Coding.padded p) / Real.log 2 = q
```

### [Paper.capacity_reversal](../Challenge.lean#L266)

[Capacity, p. 3](../paper/Quantum_Discrimination_and_Memory.pdf#page=3) · [C.4, p. 26](../paper/Quantum_Discrimination_and_Memory.pdf#page=26)

```lean
Quantum.Paper.capacity_reversal {ε : ℝ} (positive : 0 < ε) :
  Capacity.quantumCapacity (Individual.Examples.kernel (Individual.Examples.symmetricMemory 1)) = 0 ∧
    (∃ v L,
        (∀ (n : ℕ), v n ∈ FixedSymmetric.risks QutritDevice.plus QutritDevice.minus 1 n) ∧
          0 < L ∧ Paper.heightLaw v 2 L ∧ Paper.heightLaw (Paper.P QutritDevice.plus QutritDevice.minus 2) 2 L) ∧
      ∃ p ∈ Set.Ioo 0 (1 / 2),
        Capacity.channel (Spin.Coding.phase p) ∧
          Capacity.channel (Spin.Coding.padded p) ∧
            1 - ε < Capacity.quantumCapacity (Spin.Coding.phase p) / Real.log 2 ∧
              1 - ε < Capacity.quantumCapacity (Spin.Coding.padded p) / Real.log 2 ∧
                ∀ (n : ℕ),
                  have e := sInf (Spin.Phase.Measured.risks p (n + 1));
                  (2 * p) ^ n * (1 / 9 ^ (n + 1) / 4) ≤ e ∧ e ≤ (1 / 3) ^ (n + 1) / 2
```

### [Paper.record_penalty](../Challenge.lean#L292)

[(B6), p. 17](../paper/Quantum_Discrimination_and_Memory.pdf#page=17)

```lean
Quantum.Paper.record_penalty {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ} {f : Bool → H → ℝ}
  {g : ℕ → Bool → H → ℝ} (test : Spin.Ports.Observed H n f g) (x : H) (unit : ‖x‖ = 1) :
  1 + ∑ i ∈ Finset.range n, (1 - √(1 - ((g i true x - g i false x) / 2) ^ 2)) ≤
    (f true x + f false x) / 2 / Spin.Circuit.optimum Spin.balanced n
```

### [Paper.zero_evidence](../Challenge.lean#L298)

[Loss, p. 4](../paper/Quantum_Discrimination_and_Memory.pdf#page=4) · [B.4, p. 17](../paper/Quantum_Discrimination_and_Memory.pdf#page=17) · [(B6), p. 17](../paper/Quantum_Discrimination_and_Memory.pdf#page=17)

```lean
Quantum.Paper.zero_evidence {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ} {f : Bool → H → ℝ}
  {g : ℕ → Bool → H → ℝ} (test : Spin.Ports.Observed H n f g) (x : H) (unit : ‖x‖ = 1)
  (optimal : (f true x + f false x) / 2 = Spin.Circuit.optimum Spin.balanced n) (i : ℕ) :
  i < n → g i true x = g i false x
```

### [Paper.restart_after_loss](../Challenge.lean#L304)

[Loss, p. 4](../paper/Quantum_Discrimination_and_Memory.pdf#page=4) · [B.4, p. 17](../paper/Quantum_Discrimination_and_Memory.pdf#page=17) · [(B8), p. 18](../paper/Quantum_Discrimination_and_Memory.pdf#page=18)

```lean
Quantum.Paper.restart_after_loss {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
  (C : Spin.Ports.Plan H n) (x : H) (unit : ‖x‖ = 1) {i : ℕ} (hi : i < n)
  (optimal : C.error x = Spin.Circuit.optimum Spin.balanced n) :
  IsLeast (C.recoveries x i) (Spin.Circuit.optimum Spin.balanced (n - (i + 1)))
```

### [Paper.final_sign_flip](../Challenge.lean#L310)

[Hidden flip, p. 18](../paper/Quantum_Discrimination_and_Memory.pdf#page=18)

```lean
Quantum.Paper.final_sign_flip {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
  (C : Spin.Ports.Plan H (n + 1)) (x : H) (unit : ‖x‖ = 1)
  (optimal : C.error x = Spin.Circuit.optimum Spin.balanced (n + 1)) {p : ℝ} (hp : p ∈ Set.Icc 0 (1 / 2)) :
  IsLeast (C.noisy x p) (p + (1 - 2 * p) * Spin.Circuit.optimum Spin.balanced (n + 1))
```

### [Paper.two_call_errors](../Challenge.lean#L327)

[Two calls, p. 4](../paper/Quantum_Discrimination_and_Memory.pdf#page=4) · [B.5, p. 18](../paper/Quantum_Discrimination_and_Memory.pdf#page=18)

```lean
Quantum.Paper.two_call_errors :
  (26003229e-9 ≤ Spin.Circuit.optimum Spin.balanced 2 ∧ Spin.Circuit.optimum Spin.balanced 2 < 26003230e-9) ∧
    ∀ e ∈ Spin.Phase.Measured.risks (1 / 2) 2, 4289e-5 ≤ e
```

### [Paper.two_call_parallel](../Challenge.lean#L333)

[Two calls, p. 4](../paper/Quantum_Discrimination_and_Memory.pdf#page=4) · [B.5, p. 18](../paper/Quantum_Discrimination_and_Memory.pdf#page=18)

```lean
Quantum.Paper.two_call_parallel {G H : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (x : Height.Ref Spin.ParallelTwo.Word G) (unit : ‖x‖ = 1)
  (M : Spin.ParallelTwo.Out → Height.Ref Spin.ParallelTwo.Word G →ₗᵢ[ℂ] Double H) :
  4356e-5 ≤ Spin.ParallelTwo.error (1 / 2) x M ∧ 3945e-5 ≤ Spin.ParallelTwo.error 0.48 x M
```

### [Paper.two_call_frontier](../Challenge.lean#L342)

[(B9), p. 19](../paper/Quantum_Discrimination_and_Memory.pdf#page=19)

```lean
Quantum.Paper.two_call_frontier (D : Spin.Optics) {d : ℝ} (hd : d ∈ Set.Icc 0 √D.t) :
  ∃ X,
    Spin.Weighted.valid D X ∧
      d ≤ X.early ∧
        (∀ (Y : Spin.Point),
            Spin.Weighted.valid D Y → d ≤ Y.early → Spin.Weighted.score D Y ≤ Spin.Weighted.score D X) ∧
          IsLeast {p | Spin.Weighted.Accessible D d p} ((1 - Spin.Weighted.score D X) / 2) ∧
            IsLeast {p | Spin.Weighted.Erased D d p} ((1 - Spin.Weighted.score D X) / 2)
```

### [Paper.backup_at_eighty_percent](../Challenge.lean#L351)

[Fig. 2, p. 18](../paper/Quantum_Discrimination_and_Memory.pdf#page=18)

```lean
Quantum.Paper.backup_at_eighty_percent :
  (∀ (p : ℝ), Spin.Feasible 0.6 p → 3448450429e-11 ≤ p) ∧ ∃ p, Spin.Feasible 0.6 p ∧ p < 3448450440e-11
```

### [Paper.announced_loss](../Challenge.lean#L357)

[B.6, p. 20](../paper/Quantum_Discrimination_and_Memory.pdf#page=20) · [Trial, p. 20](../paper/Quantum_Discrimination_and_Memory.pdf#page=20)

```lean
Quantum.Paper.announced_loss :
  (∀ (d p : ℝ), Spin.Recoverable d p → 5227675144838e-14 < (8 * p + (1 - d) / 2) / 9) ∧
    ∃ d p,
      Spin.Recoverable d p ∧
        (8 * p + (1 - d) / 2) / 9 < 5227675144840e-14 ∧
          p ∈ Set.Ioo 371840356188e-13 371840356189e-13 ∧ (1 - d) / 2 ∈ Set.Ioo 0.1730184780848 0.1730184780850
```

### [Paper.trial_predictions](../Challenge.lean#L366)

[B.6, p. 20](../paper/Quantum_Discrimination_and_Memory.pdf#page=20) · [Trial, p. 20](../paper/Quantum_Discrimination_and_Memory.pdf#page=20)

```lean
Quantum.Paper.trial_predictions {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (comparison : 718e-4 ≤ p)
  (protected_error : q ≤ 5728e-5) : Trials.pass 14000 880 p < 16e-6 ∧ 0.9976 < Trials.pass 14000 880 q
```

### [Paper.fixed_schedule](../Challenge.lean#L380)

[C.1, p. 20](../paper/Quantum_Discrimination_and_Memory.pdf#page=20) · [(C2), p. 22](../paper/Quantum_Discrimination_and_Memory.pdf#page=22) · [(C3), p. 23](../paper/Quantum_Discrimination_and_Memory.pdf#page=23)

```lean
Quantum.Paper.fixed_schedule (s : List ℕ) (positive : ∀ b ∈ s, 1 ≤ b) :
  have w := (Spin.Batch.schedule s).w;
  IsLeast (Spin.Batch.Lab.costs true fun x => x = s) (1 / w) ∧
    sInf (Spin.Batch.Lab.costs false fun x => x = s) ∈ Set.Icc (1 / w / 2 ^ (s.sum + 4)) (1 / w / 2)
```

### [Paper.batch_law](../Challenge.lean#L388)

[Batches, p. 2](../paper/Quantum_Discrimination_and_Memory.pdf#page=2) · [C.1, p. 20](../paper/Quantum_Discrimination_and_Memory.pdf#page=20)

```lean
Quantum.Paper.batch_law {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) (abstention : Bool) :
  have allowed := fun s => (s.sum = n ∧ ∀ b ∈ s, 1 ≤ b) ∧ s.length ≤ k;
  have R := sInf (Spin.Batch.Lab.costs abstention allowed);
  0 < R ∧
    |-Real.log R - Real.log 3 * (↑n / ↑k) ^ k| ≤ (2 * ↑k * 2 ^ (k - 1) + ↑k + 6) * (↑n ^ (k - 1) * Real.log (3 * ↑n))
```


<a id="group-2"></a>

## Classification and the parallel bound

### [Physical.classification](../Quantum/Adaptive/Physical/Physical.lean#L44)

[Theorem 1, p. 2](../paper/Quantum_Discrimination_and_Memory.pdf#page=2)

```lean
Quantum.Physical.classification {E F I J : Type} [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {A : Individual.Channel I E F} {B : Individual.Channel J E F}
  (d : General.channelAction A ≠ General.channelAction B) :
  (LinearMap.id ∈ Height.crossSpan (Height.space A) (Height.space B) ∨
        Height.HasHeight (Height.space A) (Height.space B) 1) ∧
      General.Exponential (Physical.optimum A B 1) ∨
    (LinearMap.id ∉ Height.crossSpan (Height.space A) (Height.space B) ∧
        (∃ j,
            Height.level (Height.space A) (Height.space B) j ≠ ⊥ ∧
              ∀ (k : ℕ),
                Height.level (Height.space A) (Height.space B) (j + k) =
                  Height.level (Height.space A) (Height.space B) j) ∧
          ∃ k, 0 ∈ Physical.risks A B 1 k) ∨
      LinearMap.id ∉ Height.crossSpan (Height.space A) (Height.space B) ∧
        ∃ h,
          2 ≤ h ∧
            Height.HasHeight (Height.space A) (Height.space B) h ∧ ∃ L, 0 < L ∧ Rate (Physical.optimum A B 1) (↑h) L
```

### [Physical.sharp_rate](../Quantum/Adaptive/Physical/PhysicalRate.lean#L66)

[(C7), p. 24](../paper/Quantum_Discrimination_and_Memory.pdf#page=24)

```lean
Quantum.Physical.sharp_rate {E F I J : Type} [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {A : Individual.Channel I E F} {B : Individual.Channel J E F} {m d : ℕ}
  (e : LinearMap.id ∉ Height.crossSpan (Height.space A) (Height.space B))
  (h : Height.HasHeight (Height.space A) (Height.space B) (d + 1)) (hd : 1 < d + 1) (hm : 0 < m)
  (fast : ↑↑m < Cutoff.cutoff (General.curve A B)) :
  ∃ L,
    0 < L ∧
      Filter.Tendsto (fun n => Adaptive.loss ((General.step A B m)^[n] 0) / ↑(d + 1) ^ n) Filter.atTop (nhds L) ∧
        Rate (Physical.optimum A B m) (↑(d + 1)) L ∧ Rate (General.optimum A B m) (↑(d + 1)) L
```

### [Physical.sandwich](../Quantum/Adaptive/Physical/Sandwich.lean#L18)

[(10), p. 3](../paper/Quantum_Discrimination_and_Memory.pdf#page=3)

```lean
Quantum.Physical.sandwich {E F I J : Type} [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {A : Individual.Channel I E F} {B : Individual.Channel J E F} {d : ℕ}
  (e : LinearMap.id ∉ Height.crossSpan (Height.space A) (Height.space B))
  (h : Height.HasHeight (Height.space A) (Height.space B) (d + 1)) (hd : 1 < d + 1) :
  ∃ C,
    0 ≤ C ∧
      ∀ (n : ℕ),
        Real.exp (-C * (↑n + 1)) * (1 - (General.curve A B)^[n] 0) ≤ 2 * Physical.optimum A B 1 n ∧
          2 * Physical.optimum A B 1 n ≤ 1 - (General.curve A B)^[n] 0
```

### [Physical.risks_one](../Quantum/Adaptive/Physical/PhysicalAllClean.lean#L106)

```lean
Quantum.Physical.risks_one {E F I J : Type} [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [Nontrivial E]
  (A : Individual.Channel I E F) (B : Individual.Channel J E F) (n : ℕ) : Physical.risks A B 1 n = Hidden.errors A B n
```

### [Physical.optimum_one](../Quantum/Adaptive/Physical/PhysicalAllClean.lean#L112)

```lean
Quantum.Physical.optimum_one {E F I J : Type} [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [Nontrivial E]
  (A : Individual.Channel I E F) (B : Individual.Channel J E F) (n : ℕ) : Physical.optimum A B 1 n = Hidden.clean A B n
```

### [FilterPower.all_parallel](../Quantum/Parallel/Bounds/ParallelConverse.lean#L46)

[(A7), p. 11](../paper/Quantum_Discrimination_and_Memory.pdf#page=11)

```lean
Quantum.FilterPower.all_parallel {I J L S : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype S]
  (a : I → FilterPower.Op J L) (b : S → FilterPower.Op J L) {d : ℕ}
  (h : Height.level (FilterPower.spans a) (FilterPower.spans b) (d + 1) = ⊥) :
  ∃ C,
    0 < C ∧
      ∀ (n : ℕ),
        0 < n →
          ∀ (K : Type) [inst : Fintype K] [inst_1 : DecidableEq K] (x : K × Sharing.Word J n → ℂ),
            FilterPower.len x = 1 →
              ∀ (T : FilterPower.Readout K L n),
                1 / (8 * ((C * ↑n ^ d) ^ n) ^ 2) ≤ FilterPower.risk a b n x T ∧
                  -Real.log (FilterPower.risk a b n x T) ≤ 2 * ↑d * ↑n * Real.log ↑n + 2 * ↑n * Real.log C + Real.log 8
```

### [FilterPower.optimum_bound](../Quantum/Parallel/Bounds/ParallelBudget.lean#L27)

[(7), p. 2](../paper/Quantum_Discrimination_and_Memory.pdf#page=2) · [(A7), p. 11](../paper/Quantum_Discrimination_and_Memory.pdf#page=11)

```lean
Quantum.FilterPower.optimum_bound {I J L S : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype S] [Nonempty J]
  (a : I → FilterPower.Op J L) (b : S → FilterPower.Op J L) {d : ℕ}
  (h : Height.level (FilterPower.spans a) (FilterPower.spans b) (d + 1) = ⊥) :
  ∃ C,
    0 < C ∧
      ∀ (n : ℕ),
        0 < n →
          0 < FilterPower.optimum a b n ∧
            -Real.log (FilterPower.optimum a b n) ≤ 2 * ↑d * ↑n * Real.log ↑n + 2 * ↑n * Real.log C + Real.log 8
```

### [Parallel.Measurement.family](../Quantum/Parallel/Sharpness/ParallelSharp.lean#L36)

[A.4, p. 10](../paper/Quantum_Discrimination_and_Memory.pdf#page=10)

```lean
Quantum.Parallel.Measurement.family {h : ℕ} (hh : 0 < h) :
  ∃ d D L C,
    Height.HasHeight (Height.space (Parallel.Measurement.first h)) (Height.space (Parallel.Measurement.second D))
        (h + 1) ∧
      LinearMap.id ∉
          Height.crossSpan (Height.space (Parallel.Measurement.first h))
            (Height.space (Parallel.Measurement.second D)) ∧
        0 < L ∧
          Rate (Hidden.clean (Parallel.Measurement.first h) (Parallel.Measurement.second D)) (↑(h + 1)) L ∧
            Rate (General.optimum (Parallel.Measurement.first h) (Parallel.Measurement.second D) 1) (↑(h + 1)) L ∧
              0 ≤ C ∧
                ∀ (n : ℕ),
                  0 < n →
                    0 < Parallel.Measurement.optimum D n ∧
                      |-Real.log (Parallel.Measurement.optimum D n) - 2 * ↑h * ↑n * Real.log ↑n| ≤ C * ↑n
```

### [Height.height_power](../Quantum/Adaptive/Height/Power.lean#L32)

[(9), p. 3](../paper/Quantum_Discrimination_and_Memory.pdf#page=3)

```lean
Quantum.Height.height_power {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] {A B : Height.Space E F} {d : ℕ}
  (h : Height.HasHeight A B (d + 1)) :
  ∃ a b,
    0 < a ∧
      0 < b ∧
        ∀ δ ∈ Set.Icc 0 (1 / 2),
          a * δ ^ (d + 1) ≤ 1 - Height.gain A B (1 - δ) ∧ 1 - Height.gain A B (1 - δ) ≤ b * δ ^ (d + 1)
```

### [Choi.full_height](../Quantum/Geometry/Choi/ChoiSupport.lean#L143)

[Noise, p. 2](../paper/Quantum_Discrimination_and_Memory.pdf#page=2)

```lean
Quantum.Choi.full_height {E F I J : Type} [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {A : Individual.Channel I E F} {B : Individual.Channel J E F} [Nontrivial E] (h : Choi.Full A ∨ Choi.Full B) :
  Height.HasHeight (Height.space A) (Height.space B) 1
```


<a id="group-3"></a>

## Shareability and replacement noise

### [Capacity.Shareable.zero_capacity](../Quantum/Memory/Capacity/CapacityRate.lean#L64)

[(C4), p. 23](../paper/Quantum_Discrimination_and_Memory.pdf#page=23)

```lean
Quantum.Capacity.Shareable.zero_capacity {A B : Type} [Fintype A] [Fintype B] {K : Capacity.Kernel A B} {m : ℕ}
  (h : Capacity.Shareable m K) (hm : 2 ≤ m) : Capacity.quantumCapacity K = 0
```

### [Physical.Tree.integral](../Quantum/Adaptive/Physical/PhysicalTree.lean#L79)

```lean
Quantum.Physical.Tree.integral {E F I J H G : Type} [Fintype I] [Fintype J] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [FiniteDimensional ℂ G] {A : Individual.Channel I E F} {B : Individual.Channel J E F} {m n : ℕ} {ph : Bool} {Ω : Type}
  [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {T : Ω → G →ₗ[ℂ] H} {a b : Ω → H → ℝ}
  (mass : ∀ (x : G), ∫ (ω : Ω), ‖(T ω) x‖ ^ 2 ∂μ = ‖x‖ ^ 2)
  (l : ∀ (x : G), MeasureTheory.AEStronglyMeasurable (fun ω => a ω ((T ω) x)) μ)
  (r : ∀ (x : G), MeasureTheory.AEStronglyMeasurable (fun ω => b ω ((T ω) x)) μ)
  (cont : ∀ᵐ (ω : Ω) ∂μ, Physical.Tree A B m H n ph (a ω) (b ω)) :
  Physical.Tree A B m G n ph (fun x => ∫ (ω : Ω), a ω ((T ω) x) ∂μ) fun x => ∫ (ω : Ω), b ω ((T ω) x) ∂μ
```

### [Physical.exact_max_all](../Quantum/Adaptive/Physical/PhysicalAll.lean#L83)

[A.1, p. 5](../paper/Quantum_Discrimination_and_Memory.pdf#page=5) · [C.2, p. 23](../paper/Quantum_Discrimination_and_Memory.pdf#page=23)

```lean
Quantum.Physical.exact_max_all {E F I J : Type} [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  (A : Individual.Channel I E F) (B : Individual.Channel J E F) {m : ℕ} [Nontrivial E] (hm : 0 < m) (n : ℕ) :
  IsGreatest (Physical.overlaps A B m n) ((General.step A B m)^[n] 0)
```

### [Physical.perfect_iff_all](../Quantum/Adaptive/Physical/PhysicalAll.lean#L92)

```lean
Quantum.Physical.perfect_iff_all {E F I J : Type} [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  (A : Individual.Channel I E F) (B : Individual.Channel J E F) {m : ℕ} [Nontrivial E] (hm : 0 < m) (n : ℕ) :
  0 ∈ Physical.risks A B m n ↔ (General.step A B m)^[n] 0 = 1
```

### [FixedSymmetric.exact_max_all](../Quantum/Adaptive/Physical/PhysicalAll.lean#L58)

[C.2, p. 23](../paper/Quantum_Discrimination_and_Memory.pdf#page=23)

```lean
Quantum.FixedSymmetric.exact_max_all {E F I J : Type} [Fintype I] [Fintype J] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  (A : Individual.Channel I E F) (B : Individual.Channel J E F) [Nontrivial E] (m n : ℕ) :
  IsGreatest {s | FixedSymmetric.attainable A B m n s} ((General.step A B (m + 1))^[n] 0)
```

### [Hidden.binomial](../Quantum/Noise/Replacement/HiddenNoise.lean#L90)

```lean
Quantum.Hidden.binomial {E F I J D : Type} [Fintype I] [Fintype J] [Fintype D] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  (A : Individual.Channel I E F) (B : Individual.Channel J E F) (W : Individual.Channel D E F) {η : ℝ}
  (he : η ∈ Set.Icc 0 1) (n : ℕ) :
  Crossover.expectation η n (Hidden.clean A B) ≤ Hidden.noisy A B W n η ∧
    Hidden.noisy A B W n η ≤ Hidden.clean A B n + ↑n * η
```

### [Hidden.fixed](../Quantum/Noise/Replacement/HiddenFixed.lean#L76)

```lean
Quantum.Hidden.fixed {E F I J D : Type} [Fintype I] [Fintype J] [Fintype D] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {A : Individual.Channel I E F} {B : Individual.Channel J E F} {η : ℝ}
  (d : General.channelAction A ≠ General.channelAction B) (W : Individual.Channel D E F) (he : η ∈ Set.Ioo 0 1) :
  ∃ q ∈ Set.Ioo 0 1, ∀ (n : ℕ), η ^ n / 2 ≤ Hidden.noisy A B W n η ∧ Hidden.noisy A B W n η ≤ q ^ n / 2
```

### [QutritDevice.curve_eq](../Quantum/Examples/Qutrit/QutritDeviceBridge.lean#L142)

[B.2, p. 15](../paper/Quantum_Discrimination_and_Memory.pdf#page=15)

```lean
Quantum.QutritDevice.curve_eq {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
  General.curve QutritDevice.plus QutritDevice.minus s = Qutrit.gain s
```

### [QutritDevice.cutoff_interval](../Quantum/Examples/Qutrit/QutritDevice.lean#L33)

[C.3, p. 26](../paper/Quantum_Discrimination_and_Memory.pdf#page=26)

```lean
Quantum.QutritDevice.cutoff_interval :
  4 < Cutoff.cutoff (General.curve QutritDevice.plus QutritDevice.minus) ∧
    Cutoff.cutoff (General.curve QutritDevice.plus QutritDevice.minus) < 5
```

### [QutritDevice.cutoff_iff](../Quantum/Examples/Qutrit/QutritDevice.lean#L27)

[Sharing for spins, p. 4](../paper/Quantum_Discrimination_and_Memory.pdf#page=4) · [C.3, p. 26](../paper/Quantum_Discrimination_and_Memory.pdf#page=26)

```lean
Quantum.QutritDevice.cutoff_iff {m : ℕ} (hm : 0 < m) :
  ↑↑m < Cutoff.cutoff (General.curve QutritDevice.plus QutritDevice.minus) ↔ m ≤ 4
```

### [QutritDevice.imperfect](../Quantum/Examples/Qutrit/QutritDevice.lean#L23)

```lean
Quantum.QutritDevice.imperfect {m : ℕ} (hm : 0 < m) (n : ℕ) :
  0 ∉ Physical.risks QutritDevice.plus QutritDevice.minus m n
```

### [QutritDevice.fixed_fast](../Quantum/Examples/Qutrit/QutritDevice.lean#L73)

```lean
Quantum.QutritDevice.fixed_fast {m : ℕ} (hu : m + 1 ≤ 4) :
  ∃ p L,
    (∀ (n : ℕ), p n ∈ FixedSymmetric.risks QutritDevice.plus QutritDevice.minus m n) ∧
      0 < L ∧ Rate p 2 L ∧ Rate (Physical.optimum QutritDevice.plus QutritDevice.minus (m + 1)) 2 L
```


<a id="group-4"></a>

## Detector, qutrit and finite optimum

### [Spin.row_mass](../Quantum/Spin/Records/SignLoss.lean#L26)

[(B1), p. 14](../paper/Quantum_Discrimination_and_Memory.pdf#page=14)

```lean
Quantum.Spin.row_mass {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup G]
  [InnerProductSpace ℂ G] (D : Spin.Optics) (T : Spin.Prep H G) (p : Bool) (x : H) :
  ∑ l, ∑ j, ‖Spin.row D T p l j x‖ ^ 2 = ‖x‖ ^ 2
```

### [Spin.singlet](../Quantum/Spin/Detector/SpinGates.lean#L53)

[(1), p. 1](../paper/Quantum_Discrimination_and_Memory.pdf#page=1)

```lean
Quantum.Spin.singlet {G K : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] (T : G →ₗ[ℂ] K) (u v : G) :
  (‖T (u + Spin.amp (1 / 4) v)‖ ^ 2 + ‖T (u - Spin.amp (1 / 4) v)‖ ^ 2) / 2 = ‖T u‖ ^ 2 + ‖T v‖ ^ 2 / 4
```

### [Spin.raw_to_letter](../Quantum/Spin/Detector/SpinGates.lean#L31)

[B.1, p. 14](../paper/Quantum_Discrimination_and_Memory.pdf#page=14) · [(B1), p. 14](../paper/Quantum_Discrimination_and_Memory.pdf#page=14)

```lean
Quantum.Spin.raw_to_letter {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup G]
  [InnerProductSpace ℂ G] (D : Spin.Optics) (T : Spin.Prep H G) (p l j : Bool) (x : H) :
  Spin.correct l j (Spin.row D (Spin.tagProbe T) p l j x) = Spin.phase p l (Spin.amp (1 / 2) (Spin.letter D T p l x))
```

### [Spin.letter_to_raw](../Quantum/Spin/Detector/SpinGates.lean#L36)

[B.1, p. 14](../paper/Quantum_Discrimination_and_Memory.pdf#page=14)

```lean
Quantum.Spin.letter_to_raw {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup G]
  [InnerProductSpace ℂ G] (D : Spin.Optics) (T : Spin.Prep H G) (p l j : Bool) (x : H) :
  Spin.amp (1 / 2) (WithLp.fst (Spin.letter D T p l x) + Spin.sgn j (WithLp.snd (Spin.letter D T p l x))) =
    if l = true then Spin.row D T p l j x else Spin.sgn p (Spin.sgn j (Spin.row D T p l j x))
```

### [Spin.sign_distribution](../Quantum/Spin/Detector/SpinGates.lean#L42)

[(B1), p. 14](../paper/Quantum_Discrimination_and_Memory.pdf#page=14)

```lean
Quantum.Spin.sign_distribution {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup G]
  [InnerProductSpace ℂ G] (D : Spin.Optics) (T : Spin.Prep H G) (p l j : Bool) (x : H) :
  ‖Spin.row D (Spin.tagProbe T) p l j x‖ ^ 2 = 1 / 2 * ‖Spin.letter D T p l x‖ ^ 2
```

### [Spin.Jump.positive](../Quantum/Spin/Detector/CommonMass.lean#L45)

```lean
Quantum.Spin.Jump.positive {z : ℝ} (hz : z ∈ Set.Ioo 0 1) : IsGreatest (Spin.Jump.masses z) (z / 2)
```

### [Spin.Jump.zero](../Quantum/Spin/Detector/CommonMass.lean#L57)

```lean
Quantum.Spin.Jump.zero : IsGreatest (Spin.Jump.masses 0) 1
```

### [Spin.Jump.discontinuous](../Quantum/Spin/Detector/CommonMass.lean#L68)

```lean
Quantum.Spin.Jump.discontinuous : ¬ContinuousWithinAt Spin.Jump.M (Set.Icc 0 1) 0
```

### [Spin.Zstep](../Quantum/Spin/Optimum/Rate.lean#L15)

[(4), p. 2](../paper/Quantum_Discrimination_and_Memory.pdf#page=2)

```lean
Quantum.Spin.Zstep (n : ℕ) : Spin.Z (n + 1) = Spin.Z n ^ 2 / (1 + 2 * Spin.Z n)
```

### [Spin.Zvalues](../Quantum/Spin/Optimum/Rate.lean#L25)

[(4), p. 2](../paper/Quantum_Discrimination_and_Memory.pdf#page=2)

```lean
Quantum.Spin.Zvalues : Spin.Z 4 = 1 / 65535 ∧ Spin.Z 5 = 1 / 4294967295
```

### [Spin.simple](../Quantum/Spin/Optimum/Rate.lean#L29)

[(4), p. 2](../paper/Quantum_Discrimination_and_Memory.pdf#page=2) · [B.2, p. 15](../paper/Quantum_Discrimination_and_Memory.pdf#page=15)

```lean
Quantum.Spin.simple (n : ℕ) {p : ℝ} (hp : 0 ≤ p) :
  Spin.Play Spin.balanced n p 0 (p * Spin.Z n) ∧ Spin.Play Spin.balanced n p (p * Spin.Z n) 0
```

### [Spin.square_bound](../Quantum/Spin/Optimum/Rate.lean#L53)

[B.2, p. 15](../paper/Quantum_Discrimination_and_Memory.pdf#page=15)

```lean
Quantum.Spin.square_bound (n : ℕ) :
  0 < Spin.Circuit.optimum Spin.balanced n ∧ Spin.Circuit.optimum Spin.balanced n ≤ 1 / (2 * (2 ^ 2 ^ n - 1))
```

### [Spin.exact_coefficient](../Quantum/Spin/Optimum/Rate.lean#L70)

[B.2, p. 15](../paper/Quantum_Discrimination_and_Memory.pdf#page=15)

```lean
Quantum.Spin.exact_coefficient : Rate (Physical.optimum QutritDevice.plus QutritDevice.minus 1) 2 (Real.log 2)
```

### [Spin.exact_optimum](../Quantum/Spin/Optimum/Circuits.lean#L118)

[B.3, p. 15](../paper/Quantum_Discrimination_and_Memory.pdf#page=15)

```lean
Quantum.Spin.exact_optimum (D : Spin.Optics) (n : ℕ) :
  IsLeast {e | ∃ u, Spin.Run D n 1 0 e u} (Spin.sheet D n).q ∧ Spin.Play D n 1 0 (Spin.sheet D n).q
```

### [Spin.one_qubit_optimum](../Quantum/Spin/Optimum/Attainment.lean#L79)

```lean
Quantum.Spin.one_qubit_optimum (D : Spin.Optics) (n : ℕ) :
  (∃ C, C.error (Spin.front 1) 0 / 2 = Spin.Circuit.optimum D n) ∧
    ∀ {H : Type} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] (C : Spin.Circuit D H n) (x : H),
      ‖x‖ = 1 → Spin.Circuit.optimum D n ≤ C.error x 0 / 2
```

### [Spin.physical_run](../Quantum/Spin/Detector/Qutrit.lean#L78)

```lean
Quantum.Spin.physical_run {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {n : ℕ}
  {f g : H → ℝ} (T : Hidden.Ideal QutritDevice.plus QutritDevice.minus H n f g) (x y : H) :
  Spin.admits n (‖x‖ ^ 2) (‖y‖ ^ 2) (f (x + y) + g (x - y))
```

### [Spin.physical_lower](../Quantum/Spin/Detector/Qutrit.lean#L99)

```lean
Quantum.Spin.physical_lower (n : ℕ) {e : ℝ} (h : e ∈ Physical.risks QutritDevice.plus QutritDevice.minus 1 n) :
  Spin.Circuit.optimum Spin.balanced n ≤ e
```

### [Spin.Device.recover](../Quantum/Spin/Detector/Qutrit.lean#L158)

```lean
Quantum.Spin.Device.recover (T : Spin.Prep Spin.Bit ℂ) (p : Bool) (x : Spin.Bit) (i : Fin 5) :
  ((Spin.Device.decode.A i) ((Height.amplify QutritDevice.common) ((Spin.Device.load T) x)) =
      if i = 0 then T.A Spin.balanced x else 0) ∧
    (Spin.Device.decode.A i) ((Height.amplify (QutritDevice.signed p)) ((Spin.Device.load T) x)) =
      if i = 1 then Spin.Device.onB T p x else 0
```

### [Spin.Play.implement](../Quantum/Spin/Detector/Qutrit.lean#L217)

[(3), p. 2](../paper/Quantum_Discrimination_and_Memory.pdf#page=2)

```lean
Quantum.Spin.Play.implement {n : ℕ} {p m e : ℝ} (h : Spin.Play Spin.balanced n p m e) :
  ∃ f g,
    Hidden.Ideal QutritDevice.plus QutritDevice.minus Spin.Bit n f g ∧
      f (Spin.front p + Spin.back m) + g (Spin.front p - Spin.back m) = e
```

### [Spin.physical_optimal](../Quantum/Spin/Detector/Qutrit.lean#L249)

```lean
Quantum.Spin.physical_optimal (n : ℕ) :
  IsLeast (Physical.risks QutritDevice.plus QutritDevice.minus 1 n) (Spin.Circuit.optimum Spin.balanced n)
```

### [Spin.physical_eq](../Quantum/Spin/Detector/Qutrit.lean#L261)

[B.3, p. 15](../paper/Quantum_Discrimination_and_Memory.pdf#page=15)

```lean
Quantum.Spin.physical_eq (n : ℕ) :
  Physical.optimum QutritDevice.plus QutritDevice.minus 1 n = Spin.Circuit.optimum Spin.balanced n
```

### [Spin.Jump.full_eq](../Quantum/Spin/Detector/CommonMass.lean#L103)

[(2), p. 1](../paper/Quantum_Discrimination_and_Memory.pdf#page=1)

```lean
Quantum.Spin.Jump.full_eq (z : ℝ) : Spin.Jump.fullMasses z = Spin.Jump.masses z
```

### [Spin.Jump.full_jump](../Quantum/Spin/Detector/CommonMass.lean#L128)

[(2), p. 1](../paper/Quantum_Discrimination_and_Memory.pdf#page=1)

```lean
Quantum.Spin.Jump.full_jump :
  IsGreatest (Spin.Jump.fullMasses 0) 1 ∧
    (∀ z ∈ Set.Ioo 0 1, IsGreatest (Spin.Jump.fullMasses z) (z / 2)) ∧
      ¬ContinuousWithinAt (fun z => sSup (Spin.Jump.fullMasses z)) (Set.Icc 0 1) 0
```

### [Spin.Gates.columns](../Quantum/Spin/Detector/SpinGates.lean#L95)

```lean
Quantum.Spin.Gates.columns : Spin.Gates.rot * (Spin.Gates.cnot * Spin.Gates.hz) = Spin.Gates.bell
```

### [Spin.Gates.raw](../Quantum/Spin/Detector/SpinGates.lean#L102)

[(1), p. 1](../paper/Quantum_Discrimination_and_Memory.pdf#page=1)

```lean
Quantum.Spin.Gates.raw :
  Spin.Gates.ih * (Spin.Gates.rot * (Spin.Gates.cnot * Spin.Gates.hz)) = Spin.Gates.detector 1 ∧
    Spin.Gates.ih * (Spin.Gates.swap * (Spin.Gates.rot * (Spin.Gates.cnot * Spin.Gates.hz))) = Spin.Gates.detector (-1)
```

### [Spin.Device.mark_norm](../Quantum/Spin/Detector/Reference.lean#L48)

```lean
Quantum.Spin.Device.mark_norm {K : Type} [Fintype K] (x : Height.Ref K QutritDevice.Q) :
  ‖(Height.amplify Spin.Device.mark) x‖ ^ 2 = ‖x‖ ^ 2
```

### [Spin.Device.place_norm](../Quantum/Spin/Detector/Reference.lean#L55)

```lean
Quantum.Spin.Device.place_norm {K : Type} [Fintype K] (l : Bool) (x : Height.Ref K Spin.Bit) :
  ‖(Height.amplify (Spin.Device.place l)) x‖ ^ 2 = ‖x‖ ^ 2
```

### [Spin.Device.decode_norm](../Quantum/Spin/Detector/Reference.lean#L62)

```lean
Quantum.Spin.Device.decode_norm {K : Type} [Fintype K] (x : Height.Ref K Spin.Device.W) :
  ∑ j, ‖(Height.amplify (Spin.Device.decode.A j)) x‖ ^ 2 = ‖x‖ ^ 2
```

### [Spin.Device.reversible](../Quantum/Spin/Detector/Reference.lean#L69)

```lean
Quantum.Spin.Device.reversible {K : Type} (p l : Bool) (x : Height.Ref K QutritDevice.Q) :
  (Height.amplify (Spin.Device.place l)) (Spin.Device.letters p l x) =
      (Height.amplify ((QutritDevice.device p).A l)) x ∧
    ∀ (j : Fin 5),
      (Height.amplify (Spin.Device.decode.A j))
          ((Height.amplify (Height.amplify ((QutritDevice.device p).A l))) ((Height.amplify Spin.Device.mark) x)) =
        if j = if l = true then 0 else 1 then Spin.Device.letters p l x else 0
```

### [Spin.Device.with_continuation](../Quantum/Spin/Detector/Reference.lean#L81)

```lean
Quantum.Spin.Device.with_continuation {K : Type} (p : Bool) (x : Height.Ref K QutritDevice.Q)
  (f : Bool → Height.Ref K Spin.Bit → ℝ) (hf : ∀ (l : Bool), f l 0 = 0) :
  ∑ l,
      ∑ j,
        f (decide (j ≠ 1))
          ((Height.amplify (Spin.Device.decode.A j))
            ((Height.amplify (Height.amplify ((QutritDevice.device p).A l))) ((Height.amplify Spin.Device.mark) x))) =
    ∑ l, f l (Spin.Device.letters p l x)
```


<a id="group-5"></a>

## Physical ports and the surviving records

### [Spin.Circuit.gram](../Quantum/Spin/Optimum/Circuits.lean#L218)

```lean
Quantum.Spin.Circuit.gram {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Spin.Optics} {n : ℕ}
  (C : Spin.Circuit D H n) (x y : H) :
  Spin.Run D n (‖x‖ ^ 2) (‖y‖ ^ 2) (C.error x y) (∑ i ∈ Finset.range n, C.defect x y i)
```

### [Spin.Circuit.defect_bound](../Quantum/Spin/Optimum/Circuits.lean#L239)

[(B5), p. 16](../paper/Quantum_Discrimination_and_Memory.pdf#page=16)

```lean
Quantum.Spin.Circuit.defect_bound {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Spin.Optics} {n : ℕ}
  (C : Spin.Circuit D H n) (x : H) (hx : ‖x‖ = 1) :
  Spin.Circuit.optimum D n * (1 + 2 * D.t / D.r * ∑ i ∈ Finset.range n, C.defect x 0 i) ≤ C.error x 0 / 2
```

### [Spin.Circuit.accumulated](../Quantum/Spin/Optimum/Attainment.lean#L222)

[(B5), p. 16](../paper/Quantum_Discrimination_and_Memory.pdf#page=16)

```lean
Quantum.Spin.Circuit.accumulated {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Spin.Optics} {n : ℕ}
  (C : Spin.Circuit D H n) (x : H) (hx : ‖x‖ = 1) :
  1 + D.t / D.r * ∑ i ∈ Finset.range n, (1 - √(1 - C.observed x i ^ 2)) ≤ C.error x 0 / 2 / Spin.Circuit.optimum D n
```

### [Spin.Circuit.all_records](../Quantum/Spin/Optimum/Attainment.lean#L234)

```lean
Quantum.Spin.Circuit.all_records {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Spin.Optics} {n : ℕ}
  {C : Spin.Circuit D H n} {x : H} (hx : ‖x‖ = 1) (he : C.error x 0 / 2 = Spin.Circuit.optimum D n) {i : ℕ} (hi : i < n)
  {d : ℝ} (w : C.Watch x 0 i d) : d = 0
```

### [Spin.Circuit.symmetry](../Quantum/Spin/Records/SignLoss.lean#L60)

[B.4, p. 17](../paper/Quantum_Discrimination_and_Memory.pdf#page=17)

```lean
Quantum.Spin.Circuit.symmetry {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Spin.Optics} {n : ℕ}
  (C : Spin.Circuit D H n) (x y : H) (i : ℕ) (hz : C.defect x y i = 0) :
  Spin.Circuit.AtCall
    (fun {H G} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup G] [InnerProductSpace ℂ G] T u v =>
      ∀ (l j : Bool), Spin.row D T true l j (u + v) = Spin.row D T false l (!j) (u - v))
    C x y i
```

### [Spin.Circuit.Seen.external](../Quantum/Spin/Records/Observers.lean#L74)

```lean
Quantum.Spin.Circuit.Seen.external {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup G]
  [InnerProductSpace ℂ G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] {D : Spin.Optics} {n : ℕ} {T : Spin.Prep H G}
  {L R : Spin.Circuit D (Double G) n} {x y : H} (M : G →ₗᵢ[ℂ] Double K) :
  (Spin.Circuit.call T L R).Seen x y 0 (Spin.outside T M x y)
```

### [Spin.Circuit.Seen.lost](../Quantum/Spin/Records/Observers.lean#L70)

```lean
Quantum.Spin.Circuit.Seen.lost {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup G]
  [InnerProductSpace ℂ G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] {D : Spin.Optics} {n : ℕ} {T : Spin.Prep H G}
  {L R : Spin.Circuit D (Double G) n} {x y : H} (V : Bool → G →ₗᵢ[ℂ] Double K) :
  (Spin.Circuit.call T L R).Seen x y 0 (Spin.erased D T V x y)
```

### [Spin.Circuit.every_observer](../Quantum/Spin/Records/Observers.lean#L86)

```lean
Quantum.Spin.Circuit.every_observer {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Spin.Optics} {n : ℕ}
  {C : Spin.Circuit D H n} {x : H} (hx : ‖x‖ = 1) (he : C.error x 0 / 2 = Spin.Circuit.optimum D n) {i : ℕ} (hi : i < n)
  {d : ℝ} (w : C.Seen x 0 i d) : d = 0
```

### [Spin.Circuit.full_penalty](../Quantum/Spin/Records/Observers.lean#L121)

[(B7), p. 17](../paper/Quantum_Discrimination_and_Memory.pdf#page=17)

```lean
Quantum.Spin.Circuit.full_penalty {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Spin.Optics} {n : ℕ}
  (C : Spin.Circuit D H n) (x : H) (hx : ‖x‖ = 1) :
  1 + D.t / D.r * ∑ i ∈ Finset.range n, (1 - √(1 - C.distinguish x i ^ 2)) ≤ C.error x 0 / 2 / Spin.Circuit.optimum D n
```

### [Spin.Circuit.near_erased](../Quantum/Spin/Records/Observers.lean#L133)

```lean
Quantum.Spin.Circuit.near_erased {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (C : Spin.Circuit Spin.balanced H 2) (x : H) (hx : ‖x‖ = 1) (h : C.error x 0 / 2 ≤ 26017e-6) {d : ℝ}
  (w : C.Seen x 0 1 d) : 0.4837 < (1 - d) / 2
```

### [Spin.Spectral.formula](../Quantum/Spin/Records/TraceDistance.lean#L56)

```lean
Quantum.Spin.Spectral.formula {I J H K : Type} [Fintype I] [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ H] (M : H →ₗᵢ[ℂ] Double K) (x : I → H)
  (y : J → H) :
  Spin.Spectral.gain M x y = (∑ i, Spin.Spectral.eigen x y i * Spin.vote M ((Spin.Spectral.modes x y) i)) / 2
```

### [Spin.Spectral.helstrom](../Quantum/Spin/Records/TraceDistance.lean#L119)

```lean
Quantum.Spin.Spectral.helstrom {I J H : Type} [Fintype I] [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] (x : I → H) (y : J → H) :
  IsGreatest {a | ∃ K x_1 x_2 M, a = Spin.Spectral.gain M x y} (Spin.Spectral.distance x y)
```

### [Spin.Spectral.classical_register](../Quantum/Spin/Records/TraceDistance.lean#L141)

```lean
Quantum.Spin.Spectral.classical_register {I J H L : Type} [Fintype I] [Fintype J] [Fintype L] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (x : L → I → H) (y : L → J → H) :
  IsGreatest {a | ∃ K x_1 x_2 M, a = ∑ l, Spin.Spectral.gain (M l) (x l) (y l)} (Spin.Spectral.displayed x y)
```

### [Spin.Spectral.retained_key](../Quantum/Spin/Records/TraceDistance.lean#L171)

```lean
Quantum.Spin.Spectral.retained_key {I J H L : Type} [Fintype I] [Fintype J] [Fintype L] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (p : L → ℝ) (hp : ∀ (l : L), 0 ≤ p l) (total : ∑ l, p l = 1)
  (U : L → H ≃ₗᵢ[ℂ] H) (x : I → H) (y : J → H) :
  (Spin.Spectral.displayed (fun l i => Spin.amp (p l) ((U l) (x i))) fun l j => Spin.amp (p l) ((U l) (y j))) =
    Spin.Spectral.distance x y
```

### [Spin.Raw.gram](../Quantum/Spin/Records/FourOutcomes.lean#L90)

```lean
Quantum.Spin.Raw.gram {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Spin.Optics} {n : ℕ}
  (C : Spin.Raw D H n) (x y : H) : Spin.Run D n (‖x‖ ^ 2) (‖y‖ ^ 2) (C.error x y) (∑ i ∈ Finset.range n, C.defect x y i)
```

### [Spin.Raw.implements](../Quantum/Spin/Records/FourOutcomes.lean#L176)

```lean
Quantum.Spin.Raw.implements {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Spin.Optics} {n : ℕ}
  (C : Spin.Circuit D H n) (p : Bool) (x : H) : Spin.Raw.wrong p (Spin.Raw.compile C) x = Spin.Circuit.wrong p C x
```

### [Spin.Raw.physical_minimum](../Quantum/Spin/Records/FourOutcomes.lean#L185)

```lean
Quantum.Spin.Raw.physical_minimum (D : Spin.Optics) (n : ℕ) :
  (∃ C, (Spin.Raw.compile C).error (Spin.front 1) 0 / 2 = Spin.Circuit.optimum D n) ∧
    ∀ {H : Type} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] (C : Spin.Raw D H n) (x : H),
      ‖x‖ = 1 → Spin.Circuit.optimum D n ≤ C.error x 0 / 2
```

### [Spin.Raw.joint_printout](../Quantum/Spin/Records/FourOutcomes.lean#L276)

```lean
Quantum.Spin.Raw.joint_printout {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Spin.Optics} {n : ℕ}
  (C : Spin.Circuit D H n) (x : H) (hx : ‖x‖ = 1) (e : C.error x 0 / 2 = Spin.Circuit.optimum D n)
  (w : List (Bool × Bool)) :
  Spin.Raw.likelihood true (Spin.Raw.compile C) x w = Spin.Raw.likelihood false (Spin.Raw.compile C) x w
```

### [Spin.Raw.order](../Quantum/Spin/Records/TracePenalty.lean#L47)

```lean
Quantum.Spin.Raw.order {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup G]
  [InnerProductSpace ℂ G] [FiniteDimensional ℂ G] (D : Spin.Optics) (T : Spin.Prep H G) (x y : H) :
  Spin.Raw.external T x y ≤ Spin.Raw.missing D T x y ∧ Spin.Raw.missing D T x y ≤ Spin.Raw.full D T x y
```

### [Spin.Raw.trace_penalty](../Quantum/Spin/Records/TracePenalty.lean#L107)

[(B6), p. 17](../paper/Quantum_Discrimination_and_Memory.pdf#page=17) · [(B7), p. 17](../paper/Quantum_Discrimination_and_Memory.pdf#page=17)

```lean
Quantum.Spin.Raw.trace_penalty {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Spin.Optics} {n : ℕ}
  (C : Spin.Raw D H n) (x : H) (hx : ‖x‖ = 1) (a : Spin.Raw.Access) (d : ℕ → ℝ)
  (h : ∀ i < n, Spin.Raw.Trace a C x 0 i (d i)) :
  1 + D.t / D.r * ∑ i ∈ Finset.range n, (1 - √(1 - d i ^ 2)) ≤ C.error x 0 / 2 / Spin.Circuit.optimum D n
```

### [Spin.Raw.all_readings](../Quantum/Spin/Records/TracePenalty.lean#L147)

```lean
Quantum.Spin.Raw.all_readings {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Spin.Optics} {n : ℕ}
  (C : Spin.Raw D H n) (fin : C.FiniteRef) (a : Spin.Raw.Access) (x : H) (hx : ‖x‖ = 1) :
  ∃ d,
    (∀ i < n, Spin.Raw.Trace a C x 0 i (d i)) ∧
      1 + D.t / D.r * ∑ i ∈ Finset.range n, (1 - √(1 - d i ^ 2)) ≤ C.error x 0 / 2 / Spin.Circuit.optimum D n ∧
        (C.error x 0 / 2 = Spin.Circuit.optimum D n → ∀ i < n, d i = 0)
```

### [Spin.Raw.trace_zero](../Quantum/Spin/Records/TracePenalty.lean#L122)

```lean
Quantum.Spin.Raw.trace_zero {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Spin.Optics} {n : ℕ}
  {a : Spin.Raw.Access} {C : Spin.Raw D H n} {i : ℕ} {d : ℝ} {x : H} (hx : ‖x‖ = 1)
  (he : C.error x 0 / 2 = Spin.Circuit.optimum D n) (hi : i < n) (h : Spin.Raw.Trace a C x 0 i d) : d = 0
```

### [Spin.Ports.matrix](../Quantum/Spin/Ports/Experiment.lean#L51)

[Fig. 1, p. 1](../paper/Quantum_Discrimination_and_Memory.pdf#page=1) · [(1), p. 1](../paper/Quantum_Discrimination_and_Memory.pdf#page=1)

```lean
Quantum.Spin.Ports.matrix {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup G]
  [InnerProductSpace ℂ G] (T : Spin.Ports.Probe H G) (p l j coin : Bool) (x : H) :
  Spin.Ports.output T p l j coin x =
    WithLp.fst (Spin.row Spin.balanced (Spin.Ports.reduce T) p l j x) +
      Spin.sgn coin (Spin.sgn (!l) (WithLp.snd (Spin.row Spin.balanced (Spin.Ports.reduce T) p l j x)))
```

### [Spin.Ports.average](../Quantum/Spin/Ports/Experiment.lean#L118)

[Fig. 1, p. 1](../paper/Quantum_Discrimination_and_Memory.pdf#page=1)

```lean
Quantum.Spin.Ports.average {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup G]
  [InnerProductSpace ℂ G] {n : ℕ} (T : Spin.Ports.Probe H G) (C : Spin.Raw Spin.balanced G n) (p l j : Bool) (x : H) :
  (Spin.Raw.wrong p C (Spin.Ports.output T p l j true x) + Spin.Raw.wrong p C (Spin.Ports.output T p l j false x)) / 2 =
    Spin.Raw.wrong p (Spin.Ports.inert C) (Spin.row Spin.balanced (Spin.Ports.reduce T) p l j x)
```

### [Spin.Ports.equivalence](../Quantum/Spin/Ports/Experiment.lean#L138)

[Fig. 1, p. 1](../paper/Quantum_Discrimination_and_Memory.pdf#page=1) · [B.1, p. 14](../paper/Quantum_Discrimination_and_Memory.pdf#page=14)

```lean
Quantum.Spin.Ports.equivalence {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ} (f : Bool → H → ℝ) :
  Spin.Ports.Experiment H n f ↔ ∃ C, ∀ (p : Bool) (x : H), f p x = Spin.Raw.wrong p C x
```

### [Spin.Ports.optimum](../Quantum/Spin/Ports/Experiment.lean#L158)

[(3), p. 2](../paper/Quantum_Discrimination_and_Memory.pdf#page=2)

```lean
Quantum.Spin.Ports.optimum (n : ℕ) :
  (∃ f,
      Spin.Ports.Experiment Spin.Bit n f ∧
        (f true (Spin.front 1) + f false (Spin.front 1)) / 2 = Spin.Circuit.optimum Spin.balanced n) ∧
    ∀ {H : Type} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] (f : Bool → H → ℝ),
      Spin.Ports.Experiment H n f →
        ∀ (x : H), ‖x‖ = 1 → Spin.Circuit.optimum Spin.balanced n ≤ (f true x + f false x) / 2
```

### [Spin.Ports.Plan.complete](../Quantum/Spin/Ports/Noise.lean#L39)

```lean
Quantum.Spin.Ports.Plan.complete {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ} {f : Bool → H → ℝ}
  (h : Spin.Ports.Experiment H n f) : ∃ C, ∀ (p : Bool) (x : H), f p x = Spin.Ports.Plan.wrong p C x
```

### [Spin.Ports.Plan.correct](../Quantum/Spin/Ports/Noise.lean#L34)

```lean
Quantum.Spin.Ports.Plan.correct {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
  (C : Spin.Ports.Plan H n) (p : Bool) (x : H) : Spin.Ports.Plan.wrong p C x = Spin.Raw.wrong p C.transfer x
```

### [Spin.Ports.outside_eq](../Quantum/Spin/Ports/Intermediate.lean#L152)

```lean
Quantum.Spin.Ports.outside_eq {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup G]
  [InnerProductSpace ℂ G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] (T : Spin.Ports.Probe H G)
  (M : G →ₗᵢ[ℂ] Double K) (x y : H) :
  Spin.Ports.signal (Spin.Ports.inspect T fun x x_1 => M) x y =
    Spin.bias M (T.c x) (T.c y) + Spin.bias M (T.b x) (T.b y) + Spin.bias M (T.a x) (T.a y) +
      Spin.bias M (T.s x) (T.s y)
```

### [Spin.Ports.Observed.transfer](../Quantum/Spin/Ports/Intermediate.lean#L189)

```lean
Quantum.Spin.Ports.Observed.transfer {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
  {f : Bool → H → ℝ} {g : ℕ → Bool → H → ℝ} (h : Spin.Ports.Observed H n f g) :
  ∃ C, (∀ (p : Bool) (x : H), f p x = Spin.Raw.wrong p C x) ∧ ∀ i < n, Spin.Ports.Reading C i (g i)
```

### [Spin.Ports.Observed.penalty](../Quantum/Spin/Ports/Intermediate.lean#L208)

```lean
Quantum.Spin.Ports.Observed.penalty {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ} {f : Bool → H → ℝ}
  {g : ℕ → Bool → H → ℝ} (h : Spin.Ports.Observed H n f g) (x : H) (hx : ‖x‖ = 1) :
  1 + ∑ i ∈ Finset.range n, (1 - √(1 - Spin.Ports.signal (g i) x 0 ^ 2)) ≤
    (f true x + f false x) / 2 / Spin.Circuit.optimum Spin.balanced n
```

### [Spin.Ports.Observed.zero](../Quantum/Spin/Ports/Intermediate.lean#L223)

```lean
Quantum.Spin.Ports.Observed.zero {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n i : ℕ} {f : Bool → H → ℝ}
  {g : ℕ → Bool → H → ℝ} (h : Spin.Ports.Observed H n f g) (x : H) (hx : ‖x‖ = 1)
  (opt : (f true x + f false x) / 2 = Spin.Circuit.optimum Spin.balanced n) (hi : i < n) : g i true x = g i false x
```


<a id="group-6"></a>

## Sign loss, reversal and recovery

### [Spin.Circuit.loss_lower](../Quantum/Spin/Records/SignLoss.lean#L112)

```lean
Quantum.Spin.Circuit.loss_lower {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup G]
  [InnerProductSpace ℂ G] {D : Spin.Optics} {n : ℕ} {T : Spin.Prep H G} {x y : H} (hz : T.loss x y = 0)
  (V : Bool → Spin.Circuit D G n) : (Spin.sheet D n).q * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ Spin.Circuit.afterLoss T x y V
```

### [Spin.Circuit.restart](../Quantum/Spin/Records/SignLoss.lean#L220)

```lean
Quantum.Spin.Circuit.restart {D : Spin.Optics} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n i : ℕ}
  (C : Spin.Circuit D H n) (x : H) (hx : ‖x‖ = 1) (he : C.error x 0 / 2 = Spin.Circuit.optimum D n) (hi : i < n) :
  IsLeast {p | ∃ e, C.Recovery x 0 i e ∧ p = e / 2} (Spin.Circuit.optimum D (n - (i + 1)))
```

### [Spin.Circuit.last_sign](../Quantum/Spin/Records/SignLoss.lean#L232)

```lean
Quantum.Spin.Circuit.last_sign {D : Spin.Optics} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
  (C : Spin.Circuit D H (n + 1)) (x : H) (hx : ‖x‖ = 1) (he : C.error x 0 / 2 = Spin.Circuit.optimum D (n + 1)) :
  IsLeast {p | ∃ e, C.Recovery x 0 n e ∧ p = e / 2} (1 / 2)
```

### [Spin.Circuit.Last.swap](../Quantum/Spin/Records/LastSign.lean#L46)

```lean
Quantum.Spin.Circuit.Last.swap {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Spin.Optics} {n : ℕ}
  {C : Spin.Circuit D H n} {x y : H} {a b : ℝ} (h : C.Last x y a b) (z : C.defect x y (n - 1) = 0) :
  a + b = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)
```

### [Spin.Circuit.Last.achieve](../Quantum/Spin/Records/LastSign.lean#L162)

```lean
Quantum.Spin.Circuit.Last.achieve {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Spin.Optics} {n : ℕ}
  (C : Spin.Circuit D H (n + 1)) (x y : H) : ∃ b, C.Last x y (C.error x y) b
```

### [Spin.Circuit.Last.better](../Quantum/Spin/Records/LastSign.lean#L105)

```lean
Quantum.Spin.Circuit.Last.better {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Spin.Optics} {n : ℕ}
  {C : Spin.Circuit D H n} {x y : H} {a b : ℝ} (h : C.Last x y a b) : ∃ C', C'.error x y ≤ a
```

### [Spin.Circuit.sign_noise](../Quantum/Spin/Records/LastSign.lean#L191)

```lean
Quantum.Spin.Circuit.sign_noise {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Spin.Optics} {n : ℕ}
  (C : Spin.Circuit D H (n + 1)) (x : H) (hx : ‖x‖ = 1) (he : C.error x 0 / 2 = Spin.Circuit.optimum D (n + 1)) {p : ℝ}
  (hp : p ∈ Set.Icc 0 (1 / 2)) : IsLeast (C.noisy x p) (p + (1 - 2 * p) * Spin.Circuit.optimum D (n + 1))
```

### [Spin.Raw.Recover.bound](../Quantum/Spin/Records/Recovery.lean#L55)

```lean
Quantum.Spin.Raw.Recover.bound {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Spin.Optics} {n i : ℕ}
  {C : Spin.Raw D H n} {x y : H} {e : ℝ} (g : C.Recover x y i e) (h : C.defect x y i = 0) :
  (Spin.sheet D (n - (i + 1))).q * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ e
```

### [Spin.Raw.restart](../Quantum/Spin/Records/Recovery.lean#L92)

[(B8), p. 18](../paper/Quantum_Discrimination_and_Memory.pdf#page=18)

```lean
Quantum.Spin.Raw.restart {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Spin.Optics} {n i : ℕ}
  (C : Spin.Raw D H n) (x : H) (hx : ‖x‖ = 1) (he : C.error x 0 / 2 = Spin.Circuit.optimum D n) (hi : i < n) :
  IsLeast {p | ∃ e, C.Recover x 0 i e ∧ p = e / 2} (Spin.Circuit.optimum D (n - (i + 1)))
```

### [Spin.Raw.Decodes.swap](../Quantum/Spin/Records/Recovery.lean#L152)

```lean
Quantum.Spin.Raw.Decodes.swap {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Spin.Optics} {n : ℕ}
  {C V : Spin.Raw D H n} (k : C.Decodes V) (x y : H) (z : C.defect x y (n - 1) = 0) :
  V.error x y + V.reverseLast.error x y = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)
```

### [Spin.Raw.sign_noise](../Quantum/Spin/Records/Recovery.lean#L165)

```lean
Quantum.Spin.Raw.sign_noise {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Spin.Optics} {n : ℕ}
  (C : Spin.Raw D H (n + 1)) (x : H) (hx : ‖x‖ = 1) (he : C.error x 0 / 2 = Spin.Circuit.optimum D (n + 1)) {p : ℝ}
  (hp : p ∈ Set.Icc 0 (1 / 2)) : IsLeast (C.noisy x p) (p + (1 - 2 * p) * Spin.Circuit.optimum D (n + 1))
```

### [Spin.Ports.Plan.restart](../Quantum/Spin/Ports/Noise.lean#L96)

[(B8), p. 18](../paper/Quantum_Discrimination_and_Memory.pdf#page=18)

```lean
Quantum.Spin.Ports.Plan.restart {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n i : ℕ}
  (C : Spin.Ports.Plan H n) (x : H) (hx : ‖x‖ = 1) (hi : i < n)
  (best : C.error x = Spin.Circuit.optimum Spin.balanced n) :
  IsLeast (C.recoveries x i) (Spin.Circuit.optimum Spin.balanced (n - (i + 1)))
```

### [Spin.Ports.Plan.sign_noise](../Quantum/Spin/Ports/Noise.lean#L171)

[Hidden flip, p. 18](../paper/Quantum_Discrimination_and_Memory.pdf#page=18)

```lean
Quantum.Spin.Ports.Plan.sign_noise {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
  (C : Spin.Ports.Plan H (n + 1)) (x : H) (hx : ‖x‖ = 1) (best : C.error x = Spin.Circuit.optimum Spin.balanced (n + 1))
  {p : ℝ} (hp : p ∈ Set.Icc 0 (1 / 2)) :
  IsLeast (C.noisy x p) (p + (1 - 2 * p) * Spin.Circuit.optimum Spin.balanced (n + 1))
```


<a id="group-7"></a>

## The two-call experiment and Figure 2

### [Spin.two_lower](../Quantum/Spin/TwoCalls/Optimum.lean#L18)

```lean
Quantum.Spin.two_lower : 26003229e-9 ≤ Spin.Circuit.optimum Spin.balanced 2
```

### [Spin.two_upper](../Quantum/Spin/TwoCalls/Optimum.lean#L64)

```lean
Quantum.Spin.two_upper : Spin.Circuit.optimum Spin.balanced 2 < 26003230e-9
```

### [Spin.near](../Quantum/Spin/TwoCalls/Optimum.lean#L76)

```lean
Quantum.Spin.near {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (C : Spin.Circuit Spin.balanced H 2) (x : H)
  (hx : ‖x‖ = 1) (h : C.error x 0 / 2 ≤ 26017e-6) {d : ℝ} (w : C.Watch x 0 1 d) : (1 + d) / 2 < 0.5163
```

### [Spin.reduce_two](../Quantum/Spin/TwoCalls/Frontier.lean#L250)

```lean
Quantum.Spin.reduce_two {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup G]
  [InnerProductSpace ℂ G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] (T : Spin.Prep H G)
  (A : Spin.Circuit Spin.balanced (Double G) 1) (U : Spin.Prep (Double G) K)
  (L R : Spin.Circuit Spin.balanced (Double K) 0) (x : H) (hx : ‖x‖ = 1) {d : ℝ}
  (w : Spin.BackupTest U (T.B Spin.balanced x 0) (T.B Spin.balanced 0 x) d) :
  ∃ P, P.ok ∧ d ≤ P.early ∧ P.intact ≤ (Spin.Circuit.call T A (Spin.Circuit.call U L R)).error x 0 / 2
```

### [Spin.attain_two](../Quantum/Spin/TwoCalls/Preparation.lean#L185)

```lean
Quantum.Spin.attain_two (P : Spin.Point) (ok : P.ok) :
  ∃ T A U L R,
    P.early = Spin.outside U Spin.Xbasis (T.B Spin.balanced (Spin.front 1) 0) (T.B Spin.balanced 0 (Spin.front 1)) ∧
      (Spin.Circuit.call T A (Spin.Circuit.call U L R)).error (Spin.front 1) 0 / 2 = P.intact
```

### [Spin.frontier](../Quantum/Spin/TwoCalls/Backup.lean#L18)

```lean
Quantum.Spin.frontier (d p : ℝ) : Spin.Feasible d p ↔ ∃ P, P.ok ∧ d ≤ P.early ∧ P.intact ≤ p
```


<a id="group-8"></a>

## The general curve in B.5 and B.6

### [Spin.Weighted.reduction](../Quantum/Spin/TwoCalls/Weighted.lean#L108)

```lean
Quantum.Spin.Weighted.reduction (D : Spin.Optics) {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] (T : Spin.Prep H G)
  (A : Spin.Circuit D (Double G) 1) (U : Spin.Prep (Double G) K) (L R : Spin.Circuit D (Double K) 0) (x : H)
  (hx : ‖x‖ = 1) {d : ℝ} (w : Spin.BackupTest U (T.B D x 0) (T.B D 0 x) d) :
  ∃ P,
    Spin.Weighted.valid D P ∧
      d ≤ P.early ∧ (1 - Spin.Weighted.score D P) / 2 ≤ (Spin.Circuit.call T A (Spin.Circuit.call U L R)).error x 0 / 2
```

### [Spin.Weighted.attain](../Quantum/Spin/TwoCalls/Weighted.lean#L205)

```lean
Quantum.Spin.Weighted.attain (D : Spin.Optics) (P : Spin.Point) (ok : Spin.Weighted.valid D P) :
  ∃ T A U L R,
    P.early = Spin.outside U Spin.Xbasis (T.B D (Spin.front 1) 0) (T.B D 0 (Spin.front 1)) ∧
      (Spin.Circuit.call T A (Spin.Circuit.call U L R)).error (Spin.front 1) 0 / 2 = (1 - Spin.Weighted.score D P) / 2
```

### [Spin.Weighted.frontier](../Quantum/Spin/TwoCalls/Weighted.lean#L261)

[B.5, p. 18](../paper/Quantum_Discrimination_and_Memory.pdf#page=18)

```lean
Quantum.Spin.Weighted.frontier (D : Spin.Optics) (d p : ℝ) :
  Spin.Weighted.Accessible D d p ↔ ∃ P, Spin.Weighted.valid D P ∧ d ≤ P.early ∧ (1 - Spin.Weighted.score D P) / 2 ≤ p
```

### [Spin.Weighted.recovery](../Quantum/Spin/TwoCalls/Weighted.lean#L270)

[B.6, p. 20](../paper/Quantum_Discrimination_and_Memory.pdf#page=20)

```lean
Quantum.Spin.Weighted.recovery (D : Spin.Optics) (d p : ℝ) : Spin.Weighted.Erased D d p ↔ Spin.Weighted.Accessible D d p
```

### [Spin.Weighted.simultaneous](../Quantum/Spin/TwoCalls/Weighted.lean#L312)

[(B9), p. 19](../paper/Quantum_Discrimination_and_Memory.pdf#page=19)

```lean
Quantum.Spin.Weighted.simultaneous (D : Spin.Optics) (P : Spin.Point) (h : Spin.Weighted.valid D P) :
  ∃ T L R,
    have x := Spin.front (1 - Spin.Weighted.z D P);
    have y := Spin.back (D.t * Spin.Weighted.z D P);
    Spin.bias Spin.Xbasis (T.c x) (T.c y) + Spin.bias Spin.Xbasis (T.b x) (T.b y) +
          Spin.bias Spin.Xbasis (T.a x) (T.a y) =
        P.early ∧
      (∀ (j : Bool),
          both (Spin.amp D.r (Spin.Written.select j (T.c x))) (Spin.Written.select j (T.a x)) =
              Spin.Weighted.leftX D P ∧
            both (Spin.amp D.r (Spin.Written.select j (T.c y))) (Spin.Written.select j (T.a y)) =
                Spin.Weighted.leftY D P j ∧
              both (Spin.Written.select j (T.b x)) (Spin.amp D.t (Spin.Written.select j (T.c y))) =
                  Spin.Weighted.rightX D P j ∧
                both (Spin.Written.select j (T.b y)) (Spin.amp D.t (Spin.Written.select j (T.c x))) =
                  Spin.Weighted.rightY D P j) ∧
        ∑ j, Spin.Weighted.recordBias D P j (L j) (R j) = Spin.Weighted.finish D P
```

### [Spin.Weighted.endpoint](../Quantum/Spin/TwoCalls/Weighted.lean#L335)

```lean
Quantum.Spin.Weighted.endpoint (D : Spin.Optics) (P : Spin.Point) (ok : Spin.Weighted.valid D P) : P.early ≤ √D.t
```

### [Spin.Weighted.full_backup](../Quantum/Spin/TwoCalls/Weighted.lean#L344)

```lean
Quantum.Spin.Weighted.full_backup (D : Spin.Optics) : ∃ P, Spin.Weighted.valid D P ∧ P.early = √D.t
```

### [Spin.Weighted.maximum](../Quantum/Spin/TwoCalls/Weighted.lean#L374)

```lean
Quantum.Spin.Weighted.maximum (D : Spin.Optics) {d : ℝ} (hd : d ≤ √D.t) :
  ∃ P,
    Spin.Weighted.valid D P ∧
      d ≤ P.early ∧
        ∀ (Q : Spin.Point), Spin.Weighted.valid D Q → d ≤ Q.early → Spin.Weighted.score D Q ≤ Spin.Weighted.score D P
```

### [Spin.Weighted.optimum](../Quantum/Spin/TwoCalls/Weighted.lean#L402)

```lean
Quantum.Spin.Weighted.optimum (D : Spin.Optics) {d : ℝ} (hd : d ≤ √D.t) :
  ∃ P,
    Spin.Weighted.valid D P ∧
      d ≤ P.early ∧
        (∀ (Q : Spin.Point),
            Spin.Weighted.valid D Q → d ≤ Q.early → Spin.Weighted.score D Q ≤ Spin.Weighted.score D P) ∧
          IsLeast {p | Spin.Weighted.Accessible D d p} ((1 - Spin.Weighted.score D P) / 2) ∧
            IsLeast {p | Spin.Weighted.Erased D d p} ((1 - Spin.Weighted.score D P) / 2)
```

### [Spin.Weighted.certificate_bound](../Quantum/Spin/TwoCalls/Weighted.lean#L427)

[(B9), p. 19](../paper/Quantum_Discrimination_and_Memory.pdf#page=19)

```lean
Quantum.Spin.Weighted.certificate_bound (D : Spin.Optics) {u v μ M : ℝ} (h : Spin.Weighted.Certificate D u v μ M)
  {P : Spin.Point} (ok : Spin.Weighted.valid D P) {d : ℝ} (hd : d ≤ P.early) : Spin.Weighted.score D P + μ * d ≤ M
```

### [Spin.Weighted.figure_two](../Quantum/Spin/TwoCalls/Weighted.lean#L275)

[Fig. 2, p. 18](../paper/Quantum_Discrimination_and_Memory.pdf#page=18)

```lean
Quantum.Spin.Weighted.figure_two (d p : ℝ) : Spin.Weighted.Accessible Spin.balanced d p ↔ Spin.Feasible d p
```


<a id="group-9"></a>

## The balanced detector and its numerical bounds

### [Spin.Written.simultaneous](../Quantum/Spin/TwoCalls/Printout.lean#L60)

```lean
Quantum.Spin.Written.simultaneous (P : Spin.Point) (h : P.ok) :
  ∃ T L R,
    have x := Spin.front (1 - P.z);
    have y := Spin.back (P.z / 2);
    Spin.bias Spin.Xbasis (T.c x) (T.c y) + Spin.bias Spin.Xbasis (T.b x) (T.b y) +
          Spin.bias Spin.Xbasis (T.a x) (T.a y) =
        P.early ∧
      (∀ (j : Bool),
          both (Spin.amp (1 / 2) (Spin.Written.select j (T.c x))) (Spin.Written.select j (T.a x)) =
              Spin.Written.leftX P ∧
            both (Spin.amp (1 / 2) (Spin.Written.select j (T.c y))) (Spin.Written.select j (T.a y)) =
                Spin.Written.leftY P j ∧
              both (Spin.Written.select j (T.b x)) (Spin.amp (1 / 2) (Spin.Written.select j (T.c y))) =
                  Spin.Written.rightX P j ∧
                both (Spin.Written.select j (T.b y)) (Spin.amp (1 / 2) (Spin.Written.select j (T.c x))) =
                  Spin.Written.rightY P j) ∧
        ∑ j, Spin.Written.score P j (L j) (R j) = Spin.finish P
```

### [Spin.eighty_percent](../Quantum/Spin/TwoCalls/Backup.lean#L29)

```lean
Quantum.Spin.eighty_percent :
  (∀ (p : ℝ), Spin.Feasible 0.6 p → 3448450429e-11 ≤ p) ∧ ∃ p, Spin.Feasible 0.6 p ∧ p < 3448450440e-11
```

### [Spin.one_in_nine](../Quantum/Spin/TwoCalls/Backup.lean#L40)

```lean
Quantum.Spin.one_in_nine :
  (∀ (d p : ℝ), Spin.Feasible d p → 5227675144838e-14 < Spin.average d p) ∧
    ∃ d p,
      Spin.Feasible d p ∧
        Spin.average d p < 5227675144840e-14 ∧
          p ∈ Set.Ioo 371840356188e-13 371840356189e-13 ∧ (1 - d) / 2 ∈ Set.Ioo 0.1730184780848 0.1730184780850
```

### [Spin.intactMean](../Quantum/Spin/TwoCalls/Backup.lean#L53)

```lean
Quantum.Spin.intactMean : Spin.average 0 (Spin.Circuit.optimum Spin.balanced 2) ∈ Set.Ioo 7866953e-8 7866954e-8
```

### [Spin.unannounced](../Quantum/Spin/TwoCalls/Backup.lean#L71)

```lean
Quantum.Spin.unannounced {S : Set ℝ} {p e : ℝ} (best : IsLeast S e) (hp : p ∈ Set.Icc 0 (1 / 2)) :
  IsLeast ((fun a => (1 - p) * a + p * (1 - a)) '' S) (p + (1 - 2 * p) * e)
```

### [Spin.calibrated](../Quantum/Spin/TwoCalls/Optimum.lean#L90)

[B.6, p. 20](../paper/Quantum_Discrimination_and_Memory.pdf#page=20) · [Trial, p. 20](../paper/Quantum_Discrimination_and_Memory.pdf#page=20)

```lean
Quantum.Spin.calibrated {p q a b : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
  (intact : Spin.Circuit.optimum Spin.balanced 2 ≤ a) (erased : 0.4837 ≤ b) (bad : (8 * a + b) / 9 - 5e-3 ≤ p)
  (good : q ≤ 522767514485e-13 + 5e-3) : Trials.pass 14000 880 p < 16e-6 ∧ 0.9976 < Trials.pass 14000 880 q
```

### [Spin.trials](../Quantum/Spin/TwoCalls/Trials.lean#L36)

```lean
Quantum.Spin.trials {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (bad : 718e-4 ≤ p) (good : q ≤ 5728e-5) :
  Trials.pass 14000 880 p < 16e-6 ∧ 0.9976 < Trials.pass 14000 880 q
```

### [Spin.Record.measurement](../Quantum/Spin/TwoCalls/Benchmarks.lean#L55)

```lean
Quantum.Spin.Record.measurement {I H G : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] (M : Individual.Channel I H G) (x y : H) (u : I → ℝ)
  (hu : ∀ (i : I), 0 ≤ u i) (eq : ‖x‖ ^ 2 + ‖y‖ ^ 2 + ∑ i, u i = 1) (common : ‖y‖ ^ 2 ≤ ∑ i, u i)
  (orth : RCLike.re (inner ℂ x y) = 0) :
  Spin.Record.Law I (fun i => u i + ‖(M.A i) (x + y)‖ ^ 2) fun i => u i + ‖(M.A i) (x - y)‖ ^ 2
```

### [Spin.Record.abstain](../Quantum/Spin/TwoCalls/Benchmarks.lean#L97)

```lean
Quantum.Spin.Record.abstain {p q e : ℝ} {n : ℕ} (h : Spin.Record.Tree Spin.Record.root n p q e) :
  Spin.Record.root p q ≤ 3 ^ n * e
```

### [Spin.Record.classical_floor](../Quantum/Spin/TwoCalls/Benchmarks.lean#L127)

```lean
Quantum.Spin.Record.classical_floor {e : ℝ} {n : ℕ} (h : Spin.Record.Tree min n 1 1 e) : 1 / 9 ^ n / 4 ≤ e / 2
```

### [Spin.Record.two_classical](../Quantum/Spin/TwoCalls/Benchmarks.lean#L151)

```lean
Quantum.Spin.Record.two_classical {e : ℝ} (h : Spin.Record.Tree min 2 1 1 e) : 4289e-5 ≤ e / 2
```

### [Spin.ParallelTwo.floors](../Quantum/Spin/TwoCalls/Benchmarks.lean#L237)

```lean
Quantum.Spin.ParallelTwo.floors {G H : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (x : Height.Ref Spin.ParallelTwo.Word G) (hx : ‖x‖ = 1)
  (M : Spin.ParallelTwo.Out → Height.Ref Spin.ParallelTwo.Word G →ₗᵢ[ℂ] Double H) :
  4356e-5 ≤ Spin.ParallelTwo.error (1 / 2) x M ∧ 3945e-5 ≤ Spin.ParallelTwo.error 0.48 x M
```

### [Spin.erased_bias](../Quantum/Spin/TwoCalls/Erasure.lean#L40)

```lean
Quantum.Spin.erased_bias {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup G]
  [InnerProductSpace ℂ G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] (D : Spin.Optics) (T : Spin.Prep H G)
  (V : Bool → G →ₗᵢ[ℂ] Double K) (x y : H) :
  Spin.erased D T V x y =
    D.r * Spin.bias (V true) (T.c x) (T.c y) + D.t * Spin.bias (V false) (T.c x) (T.c y) +
        Spin.bias (V false) (T.b x) (T.b y) +
      Spin.bias (V true) (T.a x) (T.a y)
```

### [Spin.no_letter_needed](../Quantum/Spin/TwoCalls/Erasure.lean#L51)

```lean
Quantum.Spin.no_letter_needed {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup G]
  [InnerProductSpace ℂ G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] (D : Spin.Optics) (T : Spin.Prep H G)
  (M : G →ₗᵢ[ℂ] Double K) (x y : H) : Spin.erased D T (fun x => M) x y = Spin.outside T M x y
```

### [Spin.erasure_frontier](../Quantum/Spin/TwoCalls/Erasure.lean#L80)

```lean
Quantum.Spin.erasure_frontier (d p : ℝ) : Spin.Recoverable d p ↔ Spin.Feasible d p
```

### [Spin.announced_one_in_nine](../Quantum/Spin/TwoCalls/Erasure.lean#L94)

```lean
Quantum.Spin.announced_one_in_nine :
  (∀ (d p : ℝ), Spin.Recoverable d p → 5227675144838e-14 < Spin.average d p) ∧
    ∃ d p,
      Spin.Recoverable d p ∧
        Spin.average d p < 5227675144840e-14 ∧
          p ∈ Set.Ioo 371840356188e-13 371840356189e-13 ∧ (1 - d) / 2 ∈ Set.Ioo 0.1730184780848 0.1730184780850
```

### [Spin.Endpoint.forced](../Quantum/Spin/TwoCalls/Erasure.lean#L121)

```lean
Quantum.Spin.Endpoint.forced {P : Spin.Point} (ok : P.ok) (high : √(1 / 2) ≤ P.early) :
  P.c = 2 * P.u ∧ P.b = 2 * P.v ∧ P.a = 2 * P.w ∧ P.z = 1 / 2
```

### [Spin.Endpoint.witness](../Quantum/Spin/TwoCalls/Erasure.lean#L159)

```lean
Quantum.Spin.Endpoint.witness :
  Spin.Endpoint.point.ok ∧ Spin.Endpoint.point.early = √(1 / 2) ∧ Spin.Endpoint.point.good = √2 * (31 / 48)
```

### [Spin.Endpoint.best](../Quantum/Spin/TwoCalls/Erasure.lean#L174)

```lean
Quantum.Spin.Endpoint.best : IsLeast {p | Spin.Feasible (√(1 / 2)) p} ((1 - √2 * (31 / 48)) / 2)
```

### [Spin.Angles.laboratory](../Quantum/Spin/TwoCalls/Angles.lean#L161)

[Two calls, p. 4](../paper/Quantum_Discrimination_and_Memory.pdf#page=4)

```lean
Quantum.Spin.Angles.laboratory :
  Spin.Play Spin.balanced 2 1 0 (2 * Spin.Angles.err 56 37) ∧
    Spin.Angles.err 56 37 ∈ Set.Ioo 260169579e-10 260169580e-10 ∧ Spin.Angles.early 56 ∈ Set.Ioo 0.82780899 0.82780900
```

### [Spin.Angles.optimized](../Quantum/Spin/TwoCalls/Angles.lean#L181)

[Two calls, p. 4](../paper/Quantum_Discrimination_and_Memory.pdf#page=4)

```lean
Quantum.Spin.Angles.optimized :
  Spin.Play Spin.balanced 2 1 0 (2 * Spin.Angles.err 56.0111 36.7192) ∧ Spin.Angles.err 56.0111 36.7192 < 26003230e-9
```

### [Spin.Plot.sound](../Quantum/Spin/Figure/Certificates.lean#L65)

[Fig. 2, p. 18](../paper/Quantum_Discrimination_and_Memory.pdf#page=18)

```lean
Quantum.Spin.Plot.sound {T : Spin.Plot.Witness} (h : Spin.Plot.Valid T) : Spin.Plot.Checked T
```

### [Spin.Plot.feasible_mix](../Quantum/Spin/Figure/Interpolation.lean#L33)

```lean
Quantum.Spin.Plot.feasible_mix {t d e a b : ℝ} (ht : t ∈ Set.Icc 0 1) (A : Spin.Feasible d e) (B : Spin.Feasible a b) :
  Spin.Feasible (Spin.Plot.mix t d a) (Spin.Plot.mix t e b)
```

### [Spin.Plot.endpoint](../Quantum/Spin/Figure/Interpolation.lean#L79)

```lean
Quantum.Spin.Plot.endpoint :
  Spin.Feasible (↑Spin.Plot.w78.nextD) (↑Spin.Plot.w78.nextE + ↑Spin.Plot.eps) ∧
    ∀ (p : ℝ), Spin.Feasible (↑Spin.Plot.w78.nextD) p → ↑Spin.Plot.w78.nextE - 1 / 10000000 ≤ p
```

### [Spin.Plot.curve](../Quantum/Spin/Figure/Interpolation.lean#L124)

```lean
Quantum.Spin.Plot.curve :
  Spin.Plot.samples.length = 79 ∧ ∀ T ∈ Spin.Plot.samples, Spin.Plot.Checked T ∧ Spin.Plot.Segment T
```

### [Spin.Plot.interpolation](../Quantum/Spin/Figure/Interpolation.lean#L127)

[Fig. 2, p. 18](../paper/Quantum_Discrimination_and_Memory.pdf#page=18)

```lean
Quantum.Spin.Plot.interpolation {T : Spin.Plot.Witness} (h : T ∈ Spin.Plot.samples) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
  have d := Spin.Plot.mix t ↑T.d ↑T.nextD;
  have e := Spin.Plot.mix t ↑T.e ↑T.nextE;
  |100 * (sInf {p | Spin.Feasible d p} - e)| ≤ 11e-3
```


<a id="group-10"></a>

## Measurable classical records

### [Spin.Run.integrate](../Quantum/Spin/Records/Continuous.lean#L36)

```lean
Quantum.Spin.Run.integrate {D : Spin.Optics} {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
  {S : Set Ω} {x y c a : Ω → ℝ} (hx : MeasureTheory.Integrable x μ) (hy : MeasureTheory.Integrable y μ)
  (hc : MeasureTheory.Integrable c μ) (ha : MeasureTheory.Integrable a μ) (good : ∀ᵐ (i : Ω) ∂μ, i ∈ S)
  (ne : S.Nonempty) (step : ∀ i ∈ S, Spin.Run D n (x i) (y i) (c i) (a i)) :
  Spin.Run D n (∫ (i : Ω), x i ∂μ) (∫ (i : Ω), y i ∂μ) (∫ (i : Ω), c i ∂μ) (∫ (i : Ω), a i ∂μ)
```

### [Spin.Cone.integrate](../Quantum/Spin/Records/Continuous.lean#L60)

```lean
Quantum.Spin.Cone.integrate {Ω : Type} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {S : Set Ω} {x y c a : Ω → ℝ}
  (hx : MeasureTheory.Integrable x μ) (hy : MeasureTheory.Integrable y μ) (hc : MeasureTheory.Integrable c μ)
  (ha : MeasureTheory.Integrable a μ) (good : ∀ᵐ (i : Ω) ∂μ, i ∈ S) (ne : S.Nonempty)
  (step : ∀ i ∈ S, Spin.Cone (x i + y i - a i) (a i) (c i)) :
  Spin.Cone (∫ (i : Ω), x i ∂μ + ∫ (i : Ω), y i ∂μ - ∫ (i : Ω), a i ∂μ) (∫ (i : Ω), a i ∂μ) (∫ (i : Ω), c i ∂μ)
```

### [Spin.Raw.Measured.gram](../Quantum/Spin/Records/Continuous.lean#L109)

```lean
Quantum.Spin.Raw.Measured.gram {D : Spin.Optics} {a : Spin.Raw.Access} {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {x y : H} {e : ℝ} {n : ℕ} {u d : ℕ → ℝ} (h : Spin.Raw.Measured D a n x y e u d) :
  Spin.Run D n (‖x‖ ^ 2) (‖y‖ ^ 2) e (∑ i ∈ Finset.range n, u i)
```

### [Spin.Raw.Measured.cone](../Quantum/Spin/Records/Continuous.lean#L128)

```lean
Quantum.Spin.Raw.Measured.cone {D : Spin.Optics} {a : Spin.Raw.Access} {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {x y : H} {e : ℝ} {n : ℕ} {u d : ℕ → ℝ} (h : Spin.Raw.Measured D a n x y e u d) {i : ℕ}
  (hi : i < n) : Spin.Cone (‖x‖ ^ 2 + ‖y‖ ^ 2 - u i) (u i) (d i)
```

### [Spin.Raw.Measured.penalty](../Quantum/Spin/Records/Continuous.lean#L148)

[(B7), p. 17](../paper/Quantum_Discrimination_and_Memory.pdf#page=17)

```lean
Quantum.Spin.Raw.Measured.penalty {D : Spin.Optics} {a : Spin.Raw.Access} {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {x : H} {e : ℝ} {n : ℕ} {u d : ℕ → ℝ} (h : Spin.Raw.Measured D a n x 0 e u d) (hx : ‖x‖ = 1) :
  1 + D.t / D.r * ∑ i ∈ Finset.range n, (1 - √(1 - d i ^ 2)) ≤ e / 2 / Spin.Circuit.optimum D n
```

### [Spin.Raw.Measured.zero](../Quantum/Spin/Records/Continuous.lean#L162)

```lean
Quantum.Spin.Raw.Measured.zero {D : Spin.Optics} {a : Spin.Raw.Access} {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {x : H} {e : ℝ} {n : ℕ} {u d : ℕ → ℝ} (h : Spin.Raw.Measured D a n x 0 e u d) (hx : ‖x‖ = 1)
  (he : e / 2 = Spin.Circuit.optimum D n) {i : ℕ} (hi : i < n) : d i = 0
```

### [Spin.RecordSpace.Density.keep](../Quantum/Spin/Records/Continuous.lean#L212)

```lean
Quantum.Spin.RecordSpace.Density.keep {Ω H G : Type} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  (T : Spin.RecordSpace.Density μ H G) : H →ₗᵢ[ℂ] ↥(MeasureTheory.Lp G 2 μ)
```

### [Spin.RecordSpace.Density.recover](../Quantum/Spin/Records/Continuous.lean#L230)

```lean
Quantum.Spin.RecordSpace.Density.recover {Ω H G : Type} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  (T : Spin.RecordSpace.Density μ H G) (x : H) : ↑↑(T.keep x) =ᵐ[μ] fun z => (T.A z) x
```

### [Spin.RecordSpace.Density.event](../Quantum/Spin/Records/Continuous.lean#L232)

```lean
Quantum.Spin.RecordSpace.Density.event {Ω H G : Type} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  (T : Spin.RecordSpace.Density μ H G) (x : H) {S : Set Ω} (hS : MeasurableSet S) :
  ∫ (z : Ω) in S, ‖↑↑(T.keep x) z‖ ^ 2 ∂μ = ∫ (z : Ω) in S, ‖(T.A z) x‖ ^ 2 ∂μ
```

### [Spin.RecordSpace.Density.overlap](../Quantum/Spin/Records/Continuous.lean#L239)

```lean
Quantum.Spin.RecordSpace.Density.overlap {Ω H G : Type} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  (T : Spin.RecordSpace.Density μ H G) (x y : H) : ∫ (z : Ω), inner ℂ ((T.A z) x) ((T.A z) y) ∂μ = inner ℂ x y
```


<a id="group-11"></a>

## Dephasing and capacity

### [Spin.Record.dephasing_branch](../Quantum/Spin/TwoCalls/Benchmarks.lean#L157)

```lean
Quantum.Spin.Record.dephasing_branch {e : ℝ} {n : ℕ} {r E : ℝ} (hr : 0 ≤ r) (h : Spin.Record.Tree min n 1 1 e)
  (branch : (2 * r) ^ (n - 1) * (e / 2) ≤ E) : (2 * r) ^ (n - 1) * (1 / 9 ^ n / 4) ≤ E
```

### [Spin.Record.symmetric_pair](../Quantum/Spin/TwoCalls/Benchmarks.lean#L162)

```lean
Quantum.Spin.Record.symmetric_pair :
  Capacity.quantumCapacity (Individual.Examples.kernel (Individual.Examples.symmetricMemory 1)) = 0 ∧
    ∃ f L,
      (∀ (n : ℕ), f n ∈ FixedSymmetric.risks QutritDevice.plus QutritDevice.minus 1 n) ∧
        0 < L ∧ Rate f 2 L ∧ Rate (Physical.optimum QutritDevice.plus QutritDevice.minus 2) 2 L
```

### [Spin.Phase.decomposition](../Quantum/Spin/Memory/Dephasing.lean#L37)

```lean
Quantum.Spin.Phase.decomposition {f : Spin.Bit → ℝ} (h : Spin.Phase.Quadratic f) (r : ℝ) (x : Spin.Bit) :
  Spin.Phase.noise r f x = (1 - 2 * r) * f x + 2 * r * Spin.Phase.classical f x
```

### [Spin.Phase.law](../Quantum/Spin/Memory/Dephasing.lean#L56)

```lean
Quantum.Spin.Phase.law {I G : Type} [Fintype I] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  (T : Spin.Prep Spin.Bit G) (A B : Individual.Channel I (Double G) Spin.Bit) (x : Spin.Bit) (hx : ‖x‖ = 1) :
  Spin.Record.Law (I × Bool) (Spin.Phase.prob T A B true x) (Spin.Phase.prob T A B false x)
```

### [Spin.Phase.Test.branch](../Quantum/Spin/Memory/Dephasing.lean#L167)

```lean
Quantum.Spin.Phase.Test.branch {r : ℝ} {n : ℕ} {f : Bool → Spin.Bit → ℝ} (t : Spin.Phase.Test r n f)
  (hr : r ∈ Set.Icc 0 (1 / 2)) (x : Spin.Bit) (hx : ‖x‖ = 1) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
  ∃ e, Spin.Record.Tree min n a b e ∧ (2 * r) ^ (n - 1) * e ≤ a * f true x + b * f false x
```

### [Spin.Phase.Test.floor](../Quantum/Spin/Memory/Dephasing.lean#L198)

```lean
Quantum.Spin.Phase.Test.floor {r : ℝ} {n : ℕ} {f : Bool → Spin.Bit → ℝ} (t : Spin.Phase.Test r n f)
  (hr : r ∈ Set.Icc 0 (1 / 2)) (x : Spin.Bit) (hx : ‖x‖ = 1) :
  (2 * r) ^ (n - 1) * (1 / 9 ^ n / 4) ≤ (f true x + f false x) / 2
```

### [Spin.Phase.reset_simulation](../Quantum/Spin/Memory/RepeatedTest.lean#L34)

```lean
Quantum.Spin.Phase.reset_simulation (p : ℝ) (f : Spin.Bit → ℝ) (h : f 0 = 0) (x : Spin.Bit) :
  (Spin.Phase.reset.A true) (Spin.Phase.embed x) = x ∧
    (Spin.Phase.reset.A false) (Spin.Phase.embed x) = 0 ∧
      Spin.Phase.padded p f (Spin.Phase.embed x) = Spin.Phase.noise p f x
```

### [Spin.Phase.almost_one](../Quantum/Spin/Memory/RepeatedTest.lean#L56)

```lean
Quantum.Spin.Phase.almost_one {ε : ℝ} (he : 0 < ε) : ∃ p ∈ Set.Ioo 0 (1 / 2), 1 - ε < Spin.Phase.rate p
```

### [Spin.Phase.repeatTest](../Quantum/Spin/Memory/RepeatedTest.lean#L135)

```lean
Quantum.Spin.Phase.repeatTest (r : ℝ) (n : ℕ) (seen : Bool) :
  Spin.Phase.Test r (n + 1) fun p x => Spin.Phase.cost seen (n + 1) p * ‖x‖ ^ 2
```

### [Spin.Phase.exponential](../Quantum/Spin/Memory/RepeatedTest.lean#L158)

```lean
Quantum.Spin.Phase.exponential {r : ℝ} (hr : r ∈ Set.Icc 0 (1 / 2)) (n : ℕ) :
  (2 * r) ^ n * (1 / 9 ^ (n + 1) / 4) ≤ sInf (Spin.Phase.risks r (n + 1)) ∧
    sInf (Spin.Phase.risks r (n + 1)) ≤ (1 / 3) ^ (n + 1) / 2
```

### [Spin.Coding.classical_bound](../Quantum/Spin/Capacity/Converse.lean#L257)

```lean
Quantum.Spin.Coding.classical_bound {A B : Type} [Fintype A] [Fintype B] {P : Capacity.Kernel A B}
  {Q : Capacity.Kernel B A} (hp : Capacity.channel P) (hq : Capacity.channel Q) (ha : 0 < Fintype.card A) :
  Capacity.fidelity (Capacity.compose (Capacity.compose P (Spin.Coding.erase B)) Q) ≤ 1 / ↑(Fintype.card A)
```

### [Spin.Coding.total_score](../Quantum/Spin/Capacity/TypicalWords.lean#L85)

```lean
Quantum.Spin.Coding.total_score {n d : ℕ} {P : Capacity.Kernel (Fin d) (Spin.Coding.W n)}
  {Q : Capacity.Kernel (Spin.Coding.W n) (Fin d)} (a : Capacity.channel P) (b : Capacity.channel Q) (hd : 1 ≤ d) :
  ∑ e, Spin.Coding.score P Q e ≤ 2 ^ n / ↑d
```

### [Spin.Coding.concentration](../Quantum/Spin/Capacity/TypicalWords.lean#L160)

```lean
Quantum.Spin.Coding.concentration {p δ : ℝ} (hp : p ∈ Set.Ioo 0 1) (hd : 0 < δ) {n : ℕ} (hn : 0 < n) :
  1 - Spin.Coding.tail p δ n ≤ ∑ e ∈ Spin.Coding.typical p δ n, Spin.Coding.mass p n e
```

### [Spin.Coding.code_upper](../Quantum/Spin/Capacity/TypicalWords.lean#L219)

```lean
Quantum.Spin.Coding.code_upper {p δ : ℝ} (hp : p ∈ Set.Ioo 0 1) (hd : 0 < δ) {n d : ℕ} (hn : 0 < n) {f : ℝ}
  (c : Capacity.Code (Spin.Coding.shifted p) n d f) (r : (Spin.Coding.limit p + 2 * δ) * ↑n ≤ Real.log ↑d) :
  f ≤ Spin.Coding.tail p δ n + Real.exp (-↑n * δ)
```

### [Spin.Coding.upper](../Quantum/Spin/Capacity/TypicalWords.lean#L244)

```lean
Quantum.Spin.Coding.upper {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {r : ℝ} (h : Capacity.Achievable (Spin.Coding.shifted p) r) :
  r ≤ Spin.Coding.limit p
```

### [Spin.Coding.performance](../Quantum/Spin/Capacity/RandomCodes.lean#L96)

```lean
Quantum.Spin.Coding.performance {n d : ℕ} (hd : 0 < d) (C : Spin.Coding.Book n d) (S : Finset (Spin.Coding.W n))
  {e : Spin.Coding.W n} (he : e ∈ S) :
  1 - 2 * Spin.Coding.loss S C e ≤ Spin.Coding.score (Spin.Coding.enc C) (Spin.Coding.dec hd C S) e
```

### [Spin.Coding.good_book](../Quantum/Spin/Capacity/RandomCodes.lean#L167)

```lean
Quantum.Spin.Coding.good_book {n d : ℕ} {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hd : 0 < d) (S : Finset (Spin.Coding.W n)) :
  ∃ C, Spin.Coding.weightLoss p S C ≤ ↑d * ↑S.card / 2 ^ n
```

### [Spin.Coding.finite_code](../Quantum/Spin/Capacity/RandomCodes.lean#L182)

```lean
Quantum.Spin.Coding.finite_code {n d : ℕ} {p δ : ℝ} (hp : p ∈ Set.Ioo 0 1) (hd : 0 < d) (hδ : 0 < δ) (hn : 0 < n) :
  ∃ f,
    Capacity.Code (Spin.Coding.shifted p) n d f ∧
      1 - Spin.Coding.tail p δ n - 2 * (↑d * ↑(Spin.Coding.typical p δ n).card / 2 ^ n) ≤ f ∧ f ≤ 1
```

### [Spin.Coding.achieve](../Quantum/Spin/Capacity/Formula.lean#L25)

```lean
Quantum.Spin.Coding.achieve {p r : ℝ} (hp : p ∈ Set.Ioo 0 1) (hr : 0 < r) (hl : r < Spin.Coding.limit p) :
  Capacity.Achievable (Spin.Coding.shifted p) r
```

### [Spin.Coding.phase_capacity](../Quantum/Spin/Capacity/Formula.lean#L70)

```lean
Quantum.Spin.Coding.phase_capacity {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
  Capacity.quantumCapacity (Spin.Coding.phase p) / Real.log 2 = Spin.Phase.rate p
```

### [Spin.Coding.phase_channel](../Quantum/Spin/Capacity/Formula.lean#L90)

```lean
Quantum.Spin.Coding.phase_channel {p : ℝ} (hp : p ∈ Set.Ioo 0 1) : Capacity.channel (Spin.Coding.phase p)
```

### [Spin.Coding.reset_matrix](../Quantum/Spin/Capacity/Formula.lean#L124)

```lean
Quantum.Spin.Coding.reset_matrix :
  Spin.Coding.discard =
    Capacity.kraus fun i x j => (Spin.Phase.coeff x) ((Spin.Phase.reset.A j) (Spin.Coding.threeKet i))
```

### [Spin.Coding.simulate](../Quantum/Spin/Capacity/Formula.lean#L133)

```lean
Quantum.Spin.Coding.simulate (p : ℝ) :
  Spin.Coding.Sim (Spin.Coding.padded p) (Spin.Coding.phase p) ∧
    Spin.Coding.Sim (Spin.Coding.phase p) (Spin.Coding.padded p)
```

### [Spin.Coding.padded_capacity](../Quantum/Spin/Capacity/Formula.lean#L139)

```lean
Quantum.Spin.Coding.padded_capacity {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
  Capacity.quantumCapacity (Spin.Coding.padded p) / Real.log 2 = Spin.Phase.rate p
```

### [Spin.Coding.near_perfect](../Quantum/Spin/Capacity/Formula.lean#L143)

```lean
Quantum.Spin.Coding.near_perfect {ε : ℝ} (he : 0 < ε) :
  ∃ p ∈ Set.Ioo 0 (1 / 2),
    Capacity.channel (Spin.Coding.phase p) ∧
      Capacity.channel (Spin.Coding.padded p) ∧
        1 - ε < Capacity.quantumCapacity (Spin.Coding.phase p) / Real.log 2 ∧
          1 - ε < Capacity.quantumCapacity (Spin.Coding.padded p) / Real.log 2 ∧
            ∀ (n : ℕ),
              (2 * p) ^ n * (1 / 9 ^ (n + 1) / 4) ≤ sInf (Spin.Phase.risks p (n + 1)) ∧
                sInf (Spin.Phase.risks p (n + 1)) ≤ (1 / 3) ^ (n + 1) / 2
```

### [Spin.Phase.Measured.Tree.quadratic](../Quantum/Spin/Memory/MeasuredFeedback.lean#L55)

```lean
Quantum.Spin.Phase.Measured.Tree.quadratic {r : ℝ} {n : ℕ} {f : Bool → Spin.Bit → ℝ}
  (t : Spin.Phase.Measured.Tree r n f) (hr : r ∈ Set.Icc 0 (1 / 2)) (p : Bool) : Spin.Phase.Quadratic (f p)
```

### [Spin.Phase.Measured.Tree.floor](../Quantum/Spin/Memory/MeasuredFeedback.lean#L224)

```lean
Quantum.Spin.Phase.Measured.Tree.floor {r : ℝ} {n : ℕ} {f : Bool → Spin.Bit → ℝ} (h : Spin.Phase.Measured.Tree r n f)
  (hr : r ∈ Set.Icc 0 (1 / 2)) (x : Spin.Bit) (hx : ‖x‖ = 1) :
  (2 * r) ^ (n - 1) * (1 / 9 ^ n / 4) ≤ (f true x + f false x) / 2
```

### [Spin.Phase.Measured.include_finite](../Quantum/Spin/Memory/Comparison.lean#L33)

```lean
Quantum.Spin.Phase.Measured.include_finite {r : ℝ} {n : ℕ} {f : Bool → Spin.Bit → ℝ} (h : Spin.Phase.Test r n f) :
  Spin.Phase.Measured.Tree r n f
```

### [Spin.Phase.Measured.exponential](../Quantum/Spin/Memory/Comparison.lean#L40)

```lean
Quantum.Spin.Phase.Measured.exponential {r : ℝ} (hr : r ∈ Set.Icc 0 (1 / 2)) (n : ℕ) :
  (2 * r) ^ n * (1 / 9 ^ (n + 1) / 4) ≤ sInf (Spin.Phase.Measured.risks r (n + 1)) ∧
    sInf (Spin.Phase.Measured.risks r (n + 1)) ≤ (1 / 3) ^ (n + 1) / 2
```

### [Spin.Phase.Measured.capacity_reversal](../Quantum/Spin/Memory/Comparison.lean#L50)

[C.4, p. 26](../paper/Quantum_Discrimination_and_Memory.pdf#page=26)

```lean
Quantum.Spin.Phase.Measured.capacity_reversal {ε : ℝ} (he : 0 < ε) :
  Capacity.quantumCapacity (Individual.Examples.kernel (Individual.Examples.symmetricMemory 1)) = 0 ∧
    (∃ v L,
        (∀ (n : ℕ), v n ∈ FixedSymmetric.risks QutritDevice.plus QutritDevice.minus 1 n) ∧
          0 < L ∧ Rate v 2 L ∧ Rate (Physical.optimum QutritDevice.plus QutritDevice.minus 2) 2 L) ∧
      ∃ p ∈ Set.Ioo 0 (1 / 2),
        Capacity.channel (Spin.Coding.phase p) ∧
          Capacity.channel (Spin.Coding.padded p) ∧
            1 - ε < Capacity.quantumCapacity (Spin.Coding.phase p) / Real.log 2 ∧
              1 - ε < Capacity.quantumCapacity (Spin.Coding.padded p) / Real.log 2 ∧
                ∀ (n : ℕ),
                  (2 * p) ^ n * (1 / 9 ^ (n + 1) / 4) ≤ sInf (Spin.Phase.Measured.risks p (n + 1)) ∧
                    sInf (Spin.Phase.Measured.risks p (n + 1)) ≤ (1 / 3) ^ (n + 1) / 2
```

### [Spin.Phase.Measured.Tree.classical](../Quantum/Spin/Memory/Comparison.lean#L123)

```lean
Quantum.Spin.Phase.Measured.Tree.classical {n : ℕ} {f : Bool → Spin.Bit → ℝ}
  (h : Spin.Phase.Measured.Tree (1 / 2) n f) : Spin.Phase.Measured.ClassicalBound n f
```

### [Spin.Phase.Measured.two_classical](../Quantum/Spin/Memory/Comparison.lean#L145)

```lean
Quantum.Spin.Phase.Measured.two_classical {e : ℝ} (h : e ∈ Spin.Phase.Measured.risks (1 / 2) 2) : 4289e-5 ≤ e
```


<a id="group-12"></a>

## Batch schedules and error bounds

### [Spin.Batch.word_lower](../Quantum/Spin/Batches/Moments.lean#L163)

```lean
Quantum.Spin.Batch.word_lower (D : Spin.Batch.Law) (c a : ℕ) :
  1 ≤ (D.W + 1) / 2 * D.E (Spin.Batch.val c a) - (D.W - 1) / 2 * D.E (Spin.Batch.total c a)
```

### [Spin.Batch.word_upper](../Quantum/Spin/Batches/Moments.lean#L190)

```lean
Quantum.Spin.Batch.word_upper (D : Spin.Batch.Law) {c a b : ℕ} (h : c + a ≤ b) :
  (D.W + 1) / 2 * D.E (Spin.Batch.val c a) + (D.W - 1) / 2 * D.E (Spin.Batch.total c a) ≤ D.W * D.M b
```

### [Spin.Batch.Block.propagate](../Quantum/Spin/Batches/Recurrence.lean#L64)

```lean
Quantum.Spin.Batch.Block.propagate {I J : Type} [Fintype I] [Fintype J] {b : ℕ} {c a : I → ℕ} {k : J → ℕ} {x y : I → ℝ}
  {p m : J → ℝ} (h : Spin.Batch.Block b c a k x y p m) (P : Spin.Batch.Price) (e : J → ℝ) (pos : ∀ (j : J), 0 ≤ e j)
  (child : ∀ (j : J), p j - P.w * m j ≤ P.w * e j) : ∑ i, x i - (P.add b).w * ∑ i, y i ≤ (P.add b).w * ∑ j, e j
```

### [Spin.Batch.Test.fixed](../Quantum/Spin/Batches/Recurrence.lean#L117)

```lean
Quantum.Spin.Batch.Test.fixed {allowed : List ℕ → Prop} {P : Spin.Batch.Price} {p m e : ℝ}
  (h : Spin.Batch.Test P allowed p m e) :
  0 ≤ m ∧ 0 ≤ e ∧ ∃ s, allowed s ∧ p - (Spin.Batch.back P s).w * m ≤ (Spin.Batch.back P s).w * e
```

### [Spin.Batch.Test.abstention](../Quantum/Spin/Batches/Recurrence.lean#L136)

```lean
Quantum.Spin.Batch.Test.abstention {allowed : List ℕ → Prop} {e : ℝ}
  (h : Spin.Batch.Test Spin.Batch.base allowed 1 0 e) : ∃ s, allowed s ∧ 1 / (Spin.Batch.schedule s).w ≤ e
```

### [Spin.Batch.construction](../Quantum/Spin/Batches/Construction.lean#L148)

```lean
Quantum.Spin.Batch.construction (D : Spin.Batch.Law) (b : ℕ) {z m : ℝ} (hz : 0 ≤ z) (hm : 0 ≤ m) :
  Spin.Batch.Block b (Spin.Batch.ccol b) (Spin.Batch.acol b) (Spin.Batch.letters b) (Spin.Batch.frontIn D b z)
    (Spin.Batch.backIn b m) (Spin.Batch.frontOut D b z) (Spin.Batch.backOut D b z m)
```

### [Spin.Batch.exact_schedule](../Quantum/Spin/Batches/Construction.lean#L203)

```lean
Quantum.Spin.Batch.exact_schedule (s : List ℕ) :
  IsLeast {e | Spin.Batch.Test Spin.Batch.base (fun x => x = s) 1 0 e} (1 / (Spin.Batch.schedule s).w)
```

### [Spin.Batch.abstention_schedule](../Quantum/Spin/Batches/Moments.lean#L135)

```lean
Quantum.Spin.Batch.abstention_schedule (n : ℕ) : 1 / (Spin.Batch.schedule (List.replicate n 1)).w = Spin.Z n
```

### [Spin.Batch.parallel](../Quantum/Spin/Batches/Moments.lean#L123)

```lean
Quantum.Spin.Batch.parallel (n : ℕ) : (Spin.Batch.schedule [n]).w = 3 ^ n
```

### [Spin.Batch.recurrence](../Quantum/Spin/Batches/Construction.lean#L217)

```lean
Quantum.Spin.Batch.recurrence (D : Spin.Batch.Law) (b : ℕ) :
  D.M b = (1 - D.r) * 3 ^ b + D.r * ∑ i, 2 ^ (b - ↑i) * (↑(b.choose ↑i) * D.M ↑i)
```

### [Spin.Batch.four_values](../Quantum/Spin/Batches/Construction.lean#L241)

```lean
Quantum.Spin.Batch.four_values :
  (Spin.Batch.schedule [4]).w = 81 ∧
    (Spin.Batch.schedule [1, 3]).w = 783 ∧
      (Spin.Batch.schedule [2, 2]).w = 1809 ∧
        (Spin.Batch.schedule [3, 1]).w = 879 ∧ (Spin.Batch.schedule (List.replicate 4 1)).w = 65535
```

### [Spin.Batch.one_feedback](../Quantum/Spin/Batches/Construction.lean#L254)

```lean
Quantum.Spin.Batch.one_feedback : IsLeast {e | Spin.Batch.Test Spin.Batch.base Spin.Batch.at_most_two 1 0 e} (1 / 1809)
```

### [Spin.Batch.triangular](../Quantum/Spin/Batches/Error.lean#L15)

```lean
Quantum.Spin.Batch.triangular (P : Spin.Batch.Price) (b : ℕ) :
  P.dist.M b = 3 ^ b + (P.w - 1) / 2 * Spin.Batch.lowerTerms P b
```

### [Spin.Batch.perturb_schedule](../Quantum/Spin/Batches/Error.lean#L117)

```lean
Quantum.Spin.Batch.perturb_schedule {e : ℝ} (he : 0 ≤ e) (s : List ℕ) (good : ∀ i ∈ s, 1 ≤ i) (hs : s ≠ [])
  (h : e * 2 ^ s.sum ≤ 1 / 8) :
  (Spin.Batch.back (Spin.Batch.tilted e he) s).w - 1 ≤ Spin.Batch.shiftFactor e s.sum * ((Spin.Batch.schedule s).w - 1)
```

### [Spin.Batch.less_than_twice](../Quantum/Spin/Batches/Error.lean#L140)

```lean
Quantum.Spin.Batch.less_than_twice {e : ℝ} (he : 0 ≤ e) (s : List ℕ) (good : ∀ i ∈ s, 1 ≤ i)
  (h : e * 2 ^ s.sum ≤ 1 / 8) : (Spin.Batch.back (Spin.Batch.tilted e he) s).w ≤ 2 * (Spin.Batch.schedule s).w
```

### [Spin.Batch.Errors.comparison](../Quantum/Spin/Batches/Error.lean#L196)

```lean
Quantum.Spin.Batch.Errors.comparison {allowed : List ℕ → Prop} {E : ℝ} {n : ℕ} (h : Spin.Batch.Errors allowed 1 0 E)
  (budget : ∀ (s : List ℕ), allowed s → Spin.Batch.valid n s) :
  ∃ s, allowed s ∧ 1 / (Spin.Batch.schedule s).w / 2 ^ (n + 4) ≤ E / 2
```

### [Spin.Batch.guess_on_abstention](../Quantum/Spin/Batches/Error.lean#L218)

```lean
Quantum.Spin.Batch.guess_on_abstention {allowed : List ℕ → Prop} {p m : ℝ} (s : List ℕ) (ok : allowed s) (hm : 0 ≤ m)
  (h : (Spin.Batch.schedule s).w * m ≤ p) : Spin.Batch.Errors allowed p m (p / (Spin.Batch.schedule s).w - m)
```

### [Spin.Batch.error_interval](../Quantum/Spin/Batches/Error.lean#L255)

```lean
Quantum.Spin.Batch.error_interval {allowed : List ℕ → Prop} {n : ℕ}
  (budget : ∀ (s : List ℕ), allowed s → Spin.Batch.valid n s) {s : List ℕ} (ok : allowed s)
  (best : ∀ (t : List ℕ), allowed t → (Spin.Batch.schedule t).w ≤ (Spin.Batch.schedule s).w) :
  Spin.Batch.optimalError allowed ∈
    Set.Icc (1 / (Spin.Batch.schedule s).w / 2 ^ (n + 4)) (1 / (Spin.Batch.schedule s).w / 2)
```

### [Spin.Batch.uniform](../Quantum/Spin/Batches/Error.lean#L270)

[(C3), p. 23](../paper/Quantum_Discrimination_and_Memory.pdf#page=23)

```lean
Quantum.Spin.Batch.uniform (s : List ℕ) (good : ∀ i ∈ s, 1 ≤ i) :
  (Spin.Batch.optimalError fun x => x = s) ∈
    Set.Icc (1 / (Spin.Batch.schedule s).w / 2 ^ (s.sum + 4)) (1 / (Spin.Batch.schedule s).w / 2)
```

### [Spin.Batch.moment_upper](../Quantum/Spin/Batches/Schedules.lean#L11)

```lean
Quantum.Spin.Batch.moment_upper (P : Spin.Batch.Price) (b : ℕ) : P.dist.M b ≤ ↑b.factorial * (3 * ((P.w + 1) / 2)) ^ b
```

### [Spin.Batch.moment_lower](../Quantum/Spin/Batches/Schedules.lean#L35)

```lean
Quantum.Spin.Batch.moment_lower (P : Spin.Batch.Price) (b : ℕ) : P.w ^ b ≤ P.dist.M b
```

### [Spin.Batch.telescope](../Quantum/Spin/Batches/Schedules.lean#L98)

```lean
Quantum.Spin.Batch.telescope (s : List ℕ) {n : ℕ} (h : s.sum ≤ n) (good : ∀ i ∈ s, 1 ≤ i) (ne : s ≠ []) :
  Real.log 3 * ↑s.prod ≤ Real.log (Spin.Batch.schedule s).w ∧
    Real.log (Spin.Batch.schedule s).w ≤ Real.log 3 * ↑s.prod + Spin.Batch.rem n s.length
```

### [Spin.Batch.best_schedule](../Quantum/Spin/Batches/Schedules.lean#L234)

```lean
Quantum.Spin.Batch.best_schedule {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
  ∃ s,
    Spin.Batch.budget n k s ∧
      ∀ (t : List ℕ), Spin.Batch.budget n k t → (Spin.Batch.schedule t).w ≤ (Spin.Batch.schedule s).w
```

### [Spin.Batch.best_abstention](../Quantum/Spin/Batches/Schedules.lean#L245)

```lean
Quantum.Spin.Batch.best_abstention {allowed : List ℕ → Prop} {s : List ℕ} (ok : allowed s)
  (best : ∀ (t : List ℕ), allowed t → (Spin.Batch.schedule t).w ≤ (Spin.Batch.schedule s).w) :
  Spin.Batch.optimalAbstention allowed = 1 / (Spin.Batch.schedule s).w
```

### [Spin.Batch.batch_law](../Quantum/Spin/Batches/Schedules.lean#L345)

```lean
Quantum.Spin.Batch.batch_law {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) (R : ℝ) :
  R ∈ {Spin.Batch.optimalAbstention (Spin.Batch.budget n k), Spin.Batch.optimalError (Spin.Batch.budget n k)} →
    0 < R ∧ |-Real.log R - Spin.Batch.lead n k| ≤ Spin.Batch.constant k * Spin.Batch.scale n k
```


<a id="group-13"></a>

## Tensor inputs and the operational batch model

### [Spin.Batch.Tensor.signed_column](../Quantum/Spin/Tensor/Words.lean#L68)

```lean
Quantum.Spin.Batch.Tensor.signed_column {b : ℕ} (w : Spin.Batch.Tensor.Word b) (n : ℕ) :
  ∑ j, Spin.Batch.t n ^ Spin.Batch.Tensor.agreements j * (Spin.Batch.Tensor.mass w j * Spin.Batch.Tensor.phase w j) =
    Spin.Batch.val (Spin.Batch.Tensor.count Spin.Batch.Tensor.Letter.c w)
      (Spin.Batch.Tensor.count Spin.Batch.Tensor.Letter.a w) n
```

### [Spin.Batch.Tensor.mass_column](../Quantum/Spin/Tensor/Words.lean#L61)

```lean
Quantum.Spin.Batch.Tensor.mass_column {b : ℕ} (w : Spin.Batch.Tensor.Word b) (n : ℕ) :
  ∑ j, Spin.Batch.t n ^ Spin.Batch.Tensor.agreements j * Spin.Batch.Tensor.mass w j =
    Spin.Batch.total (Spin.Batch.Tensor.count Spin.Batch.Tensor.Letter.c w)
      (Spin.Batch.Tensor.count Spin.Batch.Tensor.Letter.a w) n
```

### [Spin.Batch.Tensor.block](../Quantum/Spin/Tensor/Words.lean#L114)

```lean
Quantum.Spin.Batch.Tensor.block {b : ℕ} {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  (x y : Spin.Batch.Tensor.Word b → G) :
  Spin.Batch.Block b (Spin.Batch.Tensor.count Spin.Batch.Tensor.Letter.c)
    (Spin.Batch.Tensor.count Spin.Batch.Tensor.Letter.a) Spin.Batch.Tensor.agreements (fun w => ‖x w‖ ^ 2)
    (fun w => ‖y w‖ ^ 2) (Spin.Batch.Tensor.P x y) (Spin.Batch.Tensor.M x y)
```

### [Spin.Batch.Tensor.lower](../Quantum/Spin/Tensor/Words.lean#L131)

```lean
Quantum.Spin.Batch.Tensor.lower {b : ℕ} {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  (x y : Spin.Batch.Tensor.Word b → G) (D : Spin.Batch.Price) (e : Spin.Batch.Tensor.Result b → ℝ)
  (pos : ∀ (j : Spin.Batch.Tensor.Result b), 0 ≤ e j)
  (child :
    ∀ (j : Spin.Batch.Tensor.Result b), Spin.Batch.Tensor.P x y j - D.w * Spin.Batch.Tensor.M x y j ≤ D.w * e j) :
  ∑ w, ‖x w‖ ^ 2 - (D.add b).w * ∑ w, ‖y w‖ ^ 2 ≤ (D.add b).w * ∑ j, e j
```

### [Spin.Batch.Tensor.normalized_input](../Quantum/Spin/Tensor/Realization.lean#L90)

```lean
Quantum.Spin.Batch.Tensor.normalized_input (D : Spin.Batch.Law) {z m : ℝ} (hz : 0 ≤ z) (hm : 0 ≤ m) (b : ℕ) :
  ∑ w, ‖Spin.Batch.Tensor.X D z w‖ ^ 2 = z * D.M b ∧ ∑ w, ‖Spin.Batch.Tensor.Y m w‖ ^ 2 = m
```

### [Spin.Batch.Tensor.output](../Quantum/Spin/Tensor/Realization.lean#L103)

```lean
Quantum.Spin.Batch.Tensor.output {b : ℕ} (D : Spin.Batch.Law) {z m : ℝ} (hz : 0 ≤ z) (hm : 0 ≤ m)
  (j : Spin.Batch.Tensor.Result b) :
  (Spin.Batch.Tensor.P (Spin.Batch.Tensor.X D z) (Spin.Batch.Tensor.Y m) j +
        Spin.Batch.Tensor.M (Spin.Batch.Tensor.X D z) (Spin.Batch.Tensor.Y m) j =
      z * Spin.Batch.moment D 2 (Spin.Batch.Tensor.hits j) + if j = Spin.Batch.Tensor.allA b then m else 0) ∧
    Spin.Batch.Tensor.P (Spin.Batch.Tensor.X D z) (Spin.Batch.Tensor.Y m) j -
        Spin.Batch.Tensor.M (Spin.Batch.Tensor.X D z) (Spin.Batch.Tensor.Y m) j =
      z * Spin.Batch.moment D 0 (Spin.Batch.Tensor.hits j) - if j = Spin.Batch.Tensor.allA b then m else 0
```

### [Spin.Batch.Tensor.balance](../Quantum/Spin/Tensor/Realization.lean#L125)

```lean
Quantum.Spin.Batch.Tensor.balance {b : ℕ} (D : Spin.Batch.Price) {z m : ℝ} (hz : 0 ≤ z) (hm : 0 ≤ m)
  (j : Spin.Batch.Tensor.Result b) :
  Spin.Batch.Tensor.P (Spin.Batch.Tensor.X D.dist z) (Spin.Batch.Tensor.Y m) j =
    D.w * Spin.Batch.Tensor.M (Spin.Batch.Tensor.X D.dist z) (Spin.Batch.Tensor.Y m) j +
      if j = Spin.Batch.Tensor.allA b then z - D.w * m else 0
```

### [Spin.Batch.Tensor.build](../Quantum/Spin/Tensor/Realization.lean#L171)

```lean
Quantum.Spin.Batch.Tensor.build (s : List ℕ) (good : ∀ i ∈ s, 1 ≤ i) {p m : ℝ} (hm : 0 ≤ m)
  (h : (Spin.Batch.schedule s).w * m ≤ p) : Spin.Batch.Tensor.Plan s p m (p / (Spin.Batch.schedule s).w - m)
```

### [Spin.Batch.Tensor.optimum](../Quantum/Spin/Tensor/Realization.lean#L204)

```lean
Quantum.Spin.Batch.Tensor.optimum (s : List ℕ) (good : ∀ i ∈ s, 1 ≤ i) :
  IsLeast {e | Spin.Batch.Tensor.Plan s 1 0 e} (1 / (Spin.Batch.schedule s).w)
```

### [Spin.Batch.Tensor.qubit](../Quantum/Spin/Tensor/Overlap.lean#L35)

```lean
Quantum.Spin.Batch.Tensor.qubit {b : ℕ} {x y : Spin.Batch.Tensor.Word b → ℂ} (h : Spin.Batch.Tensor.DisjointPair x y)
  {p m : ℝ} (a : ∑ w, ‖x w‖ ^ 2 = p) (d : ∑ w, ‖y w‖ ^ 2 = m) :
  (∃ U,
      U (Spin.Batch.Tensor.memory b (Spin.front p)) = Spin.Batch.Tensor.register x ∧
        U (Spin.Batch.Tensor.memory b (Spin.back m)) = Spin.Batch.Tensor.register y) ∧
    ∃ V,
      V (Spin.Batch.Tensor.register x) = Spin.Batch.Tensor.memory b (Spin.front p) ∧
        V (Spin.Batch.Tensor.register y) = Spin.Batch.Tensor.memory b (Spin.back m)
```

### [Spin.Batch.Tensor.compress](../Quantum/Spin/Tensor/Overlap.lean#L65)

```lean
Quantum.Spin.Batch.Tensor.compress {b : ℕ} {x y : Spin.Batch.Tensor.Word b → ℂ} (h : Spin.Batch.Tensor.DisjointPair x y)
  (j : Spin.Batch.Tensor.Result b) :
  ∃ V,
    V (Spin.Batch.Tensor.register (Spin.Batch.Tensor.left x y j)) =
        Spin.Batch.Tensor.memory b (Spin.front (Spin.Batch.Tensor.P x y j)) ∧
      V (Spin.Batch.Tensor.register (Spin.Batch.Tensor.right x y j)) =
        Spin.Batch.Tensor.memory b (Spin.back (Spin.Batch.Tensor.M x y j))
```

### [Spin.Batch.Tensor.increase](../Quantum/Spin/Tensor/Overlap.lean#L110)

```lean
Quantum.Spin.Batch.Tensor.increase {v t : ℝ} (hv : v ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc v 1) :
  Spin.Batch.Tensor.Transfer v t
```

### [Spin.Batch.Tensor.printed_value](../Quantum/Spin/Tensor/Overlap.lean#L125)

```lean
Quantum.Spin.Batch.Tensor.printed_value (s : List ℕ) (v : ℝ) :
  Spin.Batch.Tensor.value s v =
    max 0 (((1 + 1 / (Spin.Batch.schedule s).w) * v - (1 - 1 / (Spin.Batch.schedule s).w)) / 2)
```

### [Spin.Batch.Tensor.all_inputs](../Quantum/Spin/Tensor/Overlap.lean#L129)

```lean
Quantum.Spin.Batch.Tensor.all_inputs (s : List ℕ) (good : ∀ i ∈ s, 1 ≤ i) {v : ℝ} (hv : v ∈ Set.Icc 0 1) :
  ∃ t ∈ Set.Icc v 1,
    Spin.Batch.Tensor.Transfer v t ∧
      Spin.Batch.Tensor.Plan s (Spin.Batch.Tensor.posMass t) (Spin.Batch.Tensor.negMass t) (Spin.Batch.Tensor.value s v)
```

### [Spin.Batch.Tensor.all_overlaps](../Quantum/Spin/Tensor/Overlap.lean#L157)

[(C2), p. 22](../paper/Quantum_Discrimination_and_Memory.pdf#page=22)

```lean
Quantum.Spin.Batch.Tensor.all_overlaps (s : List ℕ) (good : ∀ i ∈ s, 1 ≤ i) {v : ℝ} (hv : v ∈ Set.Icc 0 1) :
  IsLeast (Spin.Batch.Tensor.costs s v) (Spin.Batch.Tensor.value s v)
```

### [Spin.Batch.Parallel.translate](../Quantum/Spin/Tensor/Parallel.lean#L71)

[(C1), p. 21](../paper/Quantum_Discrimination_and_Memory.pdf#page=21)

```lean
Quantum.Spin.Batch.Parallel.translate (D : Spin.Optics) (s : ℝ) (g : ℕ → ℝ) (i : ℕ) :
  Spin.Batch.Parallel.price D s g i = Spin.Batch.Parallel.raise (Spin.Batch.Parallel.lam D) (fun k => s + g k) i
```

### [Spin.Batch.Parallel.returned_gap](../Quantum/Spin/Tensor/Parallel.lean#L145)

```lean
Quantum.Spin.Batch.Parallel.returned_gap {D : Spin.Optics} {Y : Spin.Batch.Parallel.Excess} {b : ℕ} {s : ℝ} {g : ℕ → ℝ}
  (v : Spin.Batch.Parallel.Valid D Y b s g) : 0 ≤ Spin.Batch.Parallel.returned D s g b - s
```

### [Spin.Batch.Parallel.returned_mono](../Quantum/Spin/Tensor/Parallel.lean#L148)

```lean
Quantum.Spin.Batch.Parallel.returned_mono {D : Spin.Optics} {Y : Spin.Batch.Parallel.Excess} {b : ℕ} {s t : ℝ}
  {g h : ℕ → ℝ} (v : Spin.Batch.Parallel.Valid D Y b s g) (u : Spin.Batch.Parallel.Valid D Y b t h) (le : s ≤ t) :
  Spin.Batch.Parallel.returned D s g b - s ≤ Spin.Batch.Parallel.returned D t h b - t
```

### [Spin.Batch.Parallel.columns](../Quantum/Spin/Tensor/Parallel.lean#L257)

[(C1), p. 21](../paper/Quantum_Discrimination_and_Memory.pdf#page=21)

```lean
Quantum.Spin.Batch.Parallel.columns {D : Spin.Optics} {g : ℕ → ℝ} {s : ℝ} {Y : Spin.Batch.Parallel.Excess} {b : ℕ}
  (v : Spin.Batch.Parallel.Valid D Y b s g) (w : List Spin.Batch.Tensor.Letter) (hw : w.length = b) :
  s ≤ Spin.Batch.Parallel.tensor D true w (Spin.Batch.Parallel.price D s g) - Spin.Batch.Parallel.tensor D false w g ∧
    Spin.Batch.Parallel.tensor D true w (Spin.Batch.Parallel.price D s g) + Spin.Batch.Parallel.tensor D false w g ≤
        2 * Spin.Batch.Parallel.price D s g b - Spin.Batch.Parallel.argument D s g b ∧
      (Spin.Batch.Tensor.Letter.a ∉ w →
        Spin.Batch.Parallel.tensor D true w (Spin.Batch.Parallel.price D s g) - Spin.Batch.Parallel.tensor D false w g =
          s)
```

### [Spin.Batch.Parallel.word_bound](../Quantum/Spin/Tensor/Parallel.lean#L274)

```lean
Quantum.Spin.Batch.Parallel.word_bound {D : Spin.Optics} {g : ℕ → ℝ} {s : ℝ} {Y : Spin.Batch.Parallel.Excess} {b : ℕ}
  (v : Spin.Batch.Parallel.Valid D Y b s g) (w : List Spin.Batch.Tensor.Letter) (hw : w.length = b) {p m : ℝ}
  (hp : 0 ≤ p) (hm : 0 ≤ m) :
  Spin.Batch.Parallel.returned D s g b * (p - m) - (Spin.Batch.Parallel.returned D s g b - s) * (p + m) ≤
    Spin.Batch.Parallel.tensor D true w (Spin.Batch.Parallel.price D s g) * (p - m) -
      Spin.Batch.Parallel.tensor D false w g * (p + m)
```

### [Spin.Batch.Parallel.support](../Quantum/Spin/Tensor/Parallel.lean#L282)

[(C1), p. 21](../paper/Quantum_Discrimination_and_Memory.pdf#page=21)

```lean
Quantum.Spin.Batch.Parallel.support {D : Spin.Optics} {g : ℕ → ℝ} {s : ℝ} {Y : Spin.Batch.Parallel.Excess} {b : ℕ}
  {I : Type} [Fintype I] (v : Spin.Batch.Parallel.Valid D Y b s g) (w : I → List Spin.Batch.Tensor.Letter)
  (hw : ∀ (i : I), (w i).length = b) (p m : I → ℝ) (hp : ∀ (i : I), 0 ≤ p i) (hm : ∀ (i : I), 0 ≤ m i) {E : ℝ}
  (child :
    ∑ i,
        (Spin.Batch.Parallel.tensor D true (w i) (Spin.Batch.Parallel.price D s g) * (p i - m i) -
          Spin.Batch.Parallel.tensor D false (w i) g * (p i + m i)) ≤
      E) :
  Spin.Batch.Parallel.returned D s g b * ∑ i, (p i - m i) -
      (Spin.Batch.Parallel.returned D s g b - s) * ∑ i, (p i + m i) ≤
    E
```

### [Spin.Batch.Lab.Reading.average](../Quantum/Spin/Batches/Experiment.lean#L25)

```lean
Quantum.Spin.Batch.Lab.Reading.average {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] (R : Spin.Batch.Lab.Reading H G) (x y : H) :
  R.cost x y = (‖R.unknown (x + y)‖ ^ 2 + ‖R.unknown (x - y)‖ ^ 2) / 2
```

### [Spin.Batch.Lab.Reading.bound](../Quantum/Spin/Batches/Experiment.lean#L29)

```lean
Quantum.Spin.Batch.Lab.Reading.bound {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup G]
  [InnerProductSpace ℂ G] {R : Spin.Batch.Lab.Reading H G} {x y : H} (h : R.certain x y) :
  |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ R.cost x y
```

### [Spin.Batch.Lab.optimal_read](../Quantum/Spin/Batches/Experiment.lean#L62)

```lean
Quantum.Spin.Batch.Lab.optimal_read {p m : ℝ} (hm : 0 ≤ m) (hp : m ≤ p) :
  ∃ R, R.certain (Spin.front p) (Spin.back m) ∧ R.cost (Spin.front p) (Spin.back m) = p - m
```

### [Spin.Batch.integrate](../Quantum/Spin/Batches/Instruments.lean#L40)

```lean
Quantum.Spin.Batch.integrate {Ω : Type} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} (P : ℝ → ℝ → ℝ → Prop)
  (plus : ∀ {a b c d e f : ℝ}, P a b c → P d e f → P (a + d) (b + e) (c + f))
  (mult : ∀ {a b c r : ℝ}, P a b c → 0 ≤ r → P (r * a) (r * b) (r * c)) {x y z : Ω → ℝ}
  (hx : MeasureTheory.Integrable x μ) (hy : MeasureTheory.Integrable y μ) (hz : MeasureTheory.Integrable z μ)
  {S : Set Ω} (good : ∀ᵐ (i : Ω) ∂μ, i ∈ S) (ne : S.Nonempty) (step : ∀ i ∈ S, P (x i) (y i) (z i)) :
  P (∫ (i : Ω), x i ∂μ) (∫ (i : Ω), y i ∂μ) (∫ (i : Ω), z i ∂μ)
```

### [Spin.Batch.Lab.Experiment.reduce](../Quantum/Spin/Batches/Experiment.lean#L131)

```lean
Quantum.Spin.Batch.Lab.Experiment.reduce {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {sure : Bool}
  {allowed : List ℕ → Prop} {x y : H} {e : ℝ} (h : Spin.Batch.Lab.Experiment sure allowed x y e) :
  (sure = true → Spin.Batch.Test Spin.Batch.base allowed (‖x‖ ^ 2) (‖y‖ ^ 2) e) ∧
    (sure = false → Spin.Batch.Errors allowed (‖x‖ ^ 2) (‖y‖ ^ 2) e)
```

### [Spin.Batch.Lab.realize](../Quantum/Spin/Batches/Experiment.lean#L171)

```lean
Quantum.Spin.Batch.Lab.realize {s : List ℕ} {p m e : ℝ} {allowed : List ℕ → Prop} (sure : Bool)
  (h : Spin.Batch.Tensor.Plan s p m e) (ok : allowed s) :
  Spin.Batch.Lab.Experiment sure allowed (Spin.front p) (Spin.back m) e
```

### [Spin.Batch.Lab.exact](../Quantum/Spin/Batches/Experiment.lean#L202)

[(C2), p. 22](../paper/Quantum_Discrimination_and_Memory.pdf#page=22)

```lean
Quantum.Spin.Batch.Lab.exact {s : List ℕ} {allowed : List ℕ → Prop} {n : ℕ}
  (budget : ∀ (t : List ℕ), allowed t → Spin.Batch.valid n t) (ok : allowed s)
  (best : ∀ (t : List ℕ), allowed t → (Spin.Batch.schedule t).w ≤ (Spin.Batch.schedule s).w) :
  IsLeast (Spin.Batch.Lab.costs true allowed) (1 / (Spin.Batch.schedule s).w)
```

### [Spin.Batch.Lab.interval](../Quantum/Spin/Batches/Experiment.lean#L212)

[(C3), p. 23](../paper/Quantum_Discrimination_and_Memory.pdf#page=23)

```lean
Quantum.Spin.Batch.Lab.interval {s : List ℕ} {allowed : List ℕ → Prop} {n : ℕ}
  (budget : ∀ (t : List ℕ), allowed t → Spin.Batch.valid n t) (ok : allowed s)
  (best : ∀ (t : List ℕ), allowed t → (Spin.Batch.schedule t).w ≤ (Spin.Batch.schedule s).w) :
  sInf (Spin.Batch.Lab.costs false allowed) ∈
    Set.Icc (1 / (Spin.Batch.schedule s).w / 2 ^ (n + 4)) (1 / (Spin.Batch.schedule s).w / 2)
```

### [Spin.Batch.Lab.fixed](../Quantum/Spin/Batches/Experiment.lean#L225)

```lean
Quantum.Spin.Batch.Lab.fixed (s : List ℕ) (good : ∀ i ∈ s, 1 ≤ i) :
  IsLeast (Spin.Batch.Lab.costs true fun x => x = s) (1 / (Spin.Batch.schedule s).w) ∧
    sInf (Spin.Batch.Lab.costs false fun x => x = s) ∈
      Set.Icc (1 / (Spin.Batch.schedule s).w / 2 ^ (s.sum + 4)) (1 / (Spin.Batch.schedule s).w / 2)
```

### [Spin.Batch.Lab.batch_law](../Quantum/Spin/Batches/Experiment.lean#L232)

[Batches, p. 2](../paper/Quantum_Discrimination_and_Memory.pdf#page=2)

```lean
Quantum.Spin.Batch.Lab.batch_law {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) (sure : Bool) :
  have R := sInf (Spin.Batch.Lab.costs sure (Spin.Batch.budget n k));
  0 < R ∧ |-Real.log R - Spin.Batch.lead n k| ≤ Spin.Batch.constant k * Spin.Batch.scale n k
```

### [Spin.Batch.Tensor.product_entry](../Quantum/Spin/Tensor/Detector.lean#L38)

```lean
Quantum.Spin.Batch.Tensor.product_entry {b : ℕ} (p : Bool) (j t : Spin.Batch.Tensor.Result b)
  (w : Spin.Batch.Tensor.Word b) :
  Spin.Batch.Tensor.productEntry p j t w =
    if w = Spin.Batch.Tensor.origin j t then Spin.Batch.Tensor.amplitude p j w else 0
```

### [Spin.Batch.Tensor.unique_tag](../Quantum/Spin/Tensor/Detector.lean#L53)

```lean
Quantum.Spin.Batch.Tensor.unique_tag {b : ℕ} (j : Spin.Batch.Tensor.Result b) :
  Function.Injective (Spin.Batch.Tensor.origin j)
```

### [Spin.Batch.Tensor.surviving](../Quantum/Spin/Tensor/Detector.lean#L64)

```lean
Quantum.Spin.Batch.Tensor.surviving {b : ℕ} (j : Spin.Batch.Tensor.Result b) (w : Spin.Batch.Tensor.Word b)
  (h : Spin.Batch.Tensor.mass w j ≠ 0) : ∃ t, Spin.Batch.Tensor.origin j t = w
```

### [Spin.Batch.Tensor.unsupported](../Quantum/Spin/Tensor/Detector.lean#L73)

```lean
Quantum.Spin.Batch.Tensor.unsupported {b : ℕ} {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  (j : Spin.Batch.Tensor.Result b) (w : Spin.Batch.Tensor.Word b) (h : ¬∃ t, Spin.Batch.Tensor.origin j t = w)
  (x y : Spin.Batch.Tensor.Word b → G) : (Spin.Batch.Lab.lout x y j).ofLp w = 0 ∧ (Spin.Batch.Lab.rout x y j).ofLp w = 0
```

### [Spin.Batch.Tensor.laboratory](../Quantum/Spin/Tensor/Detector.lean#L78)

```lean
Quantum.Spin.Batch.Tensor.laboratory {b : ℕ} {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  (j t : Spin.Batch.Tensor.Result b) (x y : Spin.Batch.Tensor.Word b → G) :
  (1 / 2) • (Spin.Batch.Tensor.physical true j t (x + y) + Spin.Batch.Tensor.physical false j t (x - y)) =
      (Spin.Batch.Lab.lout x y j).ofLp (Spin.Batch.Tensor.origin j t) ∧
    (1 / 2) • (Spin.Batch.Tensor.physical true j t (x + y) - Spin.Batch.Tensor.physical false j t (x - y)) =
      (Spin.Batch.Lab.rout x y j).ofLp (Spin.Batch.Tensor.origin j t)
```
