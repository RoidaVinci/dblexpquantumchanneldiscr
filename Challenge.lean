import Quantum

/-!
# Doubly Exponential Quantum Channel Discrimination with One Qubit of Memory

## 1. Channels and tests

`Channel I E F` is a Kraus family indexed by I with input E and output F.
Distinctness refers to the channel actions. The spaces `space A` and
`crossSpan U V` denote the Kraus span and the span of X†Y for X ∈ U, Y ∈ V.
All logarithms are natural.
-/

noncomputable section
open Real Set Filter Topology Quantum.Height Quantum.Individual
open scoped InnerProductSpace
namespace Quantum.Paper

variable {I J E F : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {A : Channel I E F} {B : Channel J E F}

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
/-- Eq. (5). At level j + 1 retain the common kernel on level j. -/
theorem height_recursion (U V : Space E F) (j : ℕ) (x : E) :
    level U V 0 = ⊤ ∧
    (x ∈ level U V (j + 1) ↔ x ∈ level U V j ∧
      ∀ X ∈ U, ∀ Y ∈ V, (∀ z ∈ level U V j, X z = Y z) → X x = 0) := by
  refine ⟨rfl, ?_⟩
  constructor
  · intro hx
    exact ⟨hx.1, fun X hX Y hY agree => hx.2 ⟨(X, Y), hX, hY, agree⟩⟩
  · rintro ⟨hx, vanish⟩
    exact ⟨hx, fun p => vanish _ p.property.1 _ p.property.2.1 p.property.2.2⟩

/-- Conditional errors f x and g x for a common initial unit vector x.
The storage flag is set after each call and cleared by an m-shareable
memory channel. Storage is unrestricted at m = 1. -/
abbrev errors (A : Channel I E F) (B : Channel J E F) (m n : ℕ) : Set ℝ :=
  {r | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : FiniteDimensional ℂ H) (f g : H → ℝ) (x : H),
    Physical.Tree A B m H n false f g ∧ ‖x‖ = 1 ∧ r = (f x + g x) / 2}

/-- Infimum of the equal-prior error. -/
abbrev P (A : Channel I E F) (B : Channel J E F) (m n : ℕ) : ℝ :=
  sInf (errors A B m n)

/-- A single remainder constant for all budgets n ≥ 0. -/
abbrev heightLaw (p : ℕ → ℝ) (h : ℕ) (L : ℝ) : Prop :=
  (∀ n, 0 < p n) ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, |-log (p n) - L * (h : ℝ)^n| ≤ C * (n + 1 : ℝ)

/-! ## 2. Theorem 1. Classification and parallel bounds -/

/-- The height is the first index with zero subspace. A nonzero stable
subspace gives infinite height. -/
theorem theorem1 (distinct : General.channelAction A ≠ General.channelAction B) :
    ((LinearMap.id ∈ crossSpan (space A) (space B) ∨
        IsLeast {j | level (space A) (space B) j = ⊥} 1) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 0 < n →
        0 < P A B 1 n ∧ c * n ≤ -log (P A B 1 n) ∧ -log (P A B 1 n) ≤ C * n) ∨

    (LinearMap.id ∉ crossSpan (space A) (space B) ∧
      (∃ j, level (space A) (space B) j ≠ ⊥ ∧ ∀ k,
        level (space A) (space B) (j + k) = level (space A) (space B) j) ∧
      ∃ n, 0 ∈ errors A B 1 n) ∨

    (LinearMap.id ∉ crossSpan (space A) (space B) ∧
      ∃ h : ℕ, 2 ≤ h ∧ IsLeast {j | level (space A) (space B) j = ⊥} h ∧
        ∃ L : ℝ, 0 < L ∧ (∀ n, 0 < P A B 1 n) ∧
          ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
            |-log (P A B 1 n) - L * (h : ℝ) ^ n| ≤ C * (n + 1 : ℝ)) :=
  Physical.classification distinct

/-- Changing the Kraus lists within the same two spans preserves L. -/
theorem theorem1_spans {I' J' : Type} [Fintype I'] [Fintype J']
    {A' : Channel I' E F} {B' : Channel J' E F} {h : ℕ}
    (a : space A' = space A) (b : space B' = space B)
    (e : LinearMap.id ∉ crossSpan (space A) (space B))
    (height : HasHeight (space A) (space B) h) (hh : 1 < h) :
    ∃ L : ℝ, 0 < L ∧ heightLaw (P A B 1) h L ∧ heightLaw (P A' B' 1) h L := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
  have fast : ((1 : ℕ) : ℝ) < Cutoff.cutoff (General.curve A B) := by
    simpa using (finite_curve e height hh).one_lt_cutoff
  obtain ⟨L, positive, limit, rate, _⟩ := Physical.sharp_rate e height hh Nat.one_pos fast
  have same_curve : General.curve A' B' = General.curve A B := by
    rw [General.curve, General.curve, a, b]
  obtain ⟨K, _, other_limit, other_rate, _⟩ := Physical.sharp_rate (A := A') (B := B') (d := d)
    (by rwa [a, b]) (by rwa [a, b]) hh Nat.one_pos (by rwa [same_curve])
  simp only [General.step, same_curve] at limit other_limit
  exact ⟨L, positive, rate, tendsto_nhds_unique other_limit limit ▸ other_rate⟩

/-- Eq. (7). Parallel tests allow an arbitrary joint probe and finite reference. -/
theorem theorem1_parallel {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X]
    (a : I → FilterPower.Op X Y) (b : J → FilterPower.Op X Y) {d : ℕ}
    (height : level (FilterPower.spans a) (FilterPower.spans b) (d+1) = ⊥) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → 0 < FilterPower.optimum a b n ∧
      -log (FilterPower.optimum a b n) ≤ 2*d*n*log n + 2*n*log C + log 8 :=
  FilterPower.optimum_bound a b height

open Parallel.Measurement in
/-- Every height h = d+1 ≥ 2 has a single pair attaining both rates. -/
theorem theorem1_sharp (d : ℕ) (hd : 0 < d) :
    ∃ (k : ℕ) (D : Remainder d k) (L C : ℝ),
      HasHeight (space (first d)) (space (second D)) (d+1) ∧
      LinearMap.id ∉ crossSpan (space (first d)) (space (second D)) ∧
      0 < L ∧ heightLaw (P (first d) (second D) 1) (d+1) L ∧
      0 ≤ C ∧ ∀ n : ℕ, 0 < n → 0 < optimum D n ∧
        |-log (optimum D n) - 2*d*n*log n| ≤ C*n := by
  obtain ⟨k,D,L,C,h,e,l,r,_,c,u⟩ := family hd
  have eq : P (first d) (second D) 1 = Hidden.clean (first d) (second D) :=
    funext (Physical.optimum_one _ _)
  exact ⟨k,D,L,C,h,e,l,eq.symm ▸ r,c,u⟩

/-- Eq. (9). The first zero of the subspace chain determines the power of the deficit. -/
theorem one_call_power {d : ℕ} (U V : Space E F)
    (height : IsLeast {j | level U V j = ⊥} (d + 1)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ δ ∈ Icc (0 : ℝ) (1 / 2),
      a * δ ^ (d + 1) ≤ 1 - gain U V (1 - δ) ∧
      1 - gain U V (1 - δ) ≤ b * δ ^ (d + 1) :=
  Height.height_power height

/-- Eq. (10). Both bounds use the same n-step overlap. -/
theorem error_sandwich {d : ℕ} (e : LinearMap.id ∉ crossSpan (space A) (space B))
    (height : HasHeight (space A) (space B) (d+1)) (hd : 1 < d+1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      let c := (General.curve A B)^[n] 0
      exp (-C * (n+1 : ℝ)) * (1 - c) ≤ 2 * P A B 1 n ∧
      2 * P A B 1 n ≤ 1 - c :=
  Physical.sandwich e height hd

/-! ## 3. Theorem 2. Shareable memory

An m-shareable channel admits a joint extension with m identical marginals.
`FixedSymmetric.risks A B (m - 1) n` indexes the memory by the number of
additional receivers.
-/

/-- Eqs. (8) and (C5). The n-fold iteration gives the largest initial
overlap compatible with perfect discrimination. -/
theorem backward_rule [Nontrivial E] (A : Channel I E F) (B : Channel J E F)
    {m : ℕ} (hm : 0 < m) (n : ℕ) :
    IsGreatest (Physical.overlaps A B m n) ((fun t => General.curve A B (t^m))^[n] 0) :=
  Physical.exact_max_all A B hm n

/-- Perfect discrimination at budget n is equivalent to overlap one. -/
theorem perfect_at_budget [Nontrivial E] (A : Channel I E F) (B : Channel J E F)
    {m : ℕ} (hm : 0 < m) (n : ℕ) :
    0 ∈ errors A B m n ↔ (fun t => General.curve A B (t ^ m))^[n] 0 = 1 :=
  Physical.perfect_iff_all A B hm n

open Classical in
/-- Equations (11) and (C6). An empty domain gives an infinite cutoff. -/
theorem cutoff_formula (g : ℝ → ℝ) :
    let U := {u : ℝ | u ∈ Ioo (0 : ℝ) 1 ∧ g u < 1}
    Cutoff.cutoff g = if U.Nonempty then ↑(sInf ((fun u => log u / log (g u)) '' U)) else ⊤ :=
  rfl

/-- Below the cutoff, the fixed symmetric memory attains the optimal
leading coefficient among m-shareable memories. -/
theorem theorem2 {h m : ℕ} (hm : 0 < m) (hh : 1 < h)
    (e : LinearMap.id ∉ crossSpan (space A) (space B))
    (height : HasHeight (space A) (space B) h)
    (fast : (m : ℝ) < Cutoff.cutoff (General.curve A B)) :
    ∃ (p : ℕ → ℝ) (L : ℝ), (∀ n, p n ∈ FixedSymmetric.risks A B (m-1) n) ∧ 0 < L ∧
      Tendsto (fun n : ℕ => -log (1 - (fun t => General.curve A B (t ^ m))^[n] 0) /
        (h : ℝ) ^ n) atTop (𝓝 L) ∧
      heightLaw p h L ∧ heightLaw (P A B m) h L := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨p, L, attainable, positive, limit, fixed_rate, _⟩ :=
    FixedSymmetric.sharp_rate (m := j) e height hh fast
  obtain ⟨K, _, other_limit, best_rate, _⟩ := Physical.sharp_rate e height hh hm fast
  exact ⟨p, L, attainable, positive, limit, fixed_rate,
    tendsto_nhds_unique other_limit limit ▸ best_rate⟩

/-- At infinite height, a finite perfect test exists exactly below the cutoff. -/
theorem theorem2_infinite {j m : ℕ} (hm : 0 < m)
    (e : LinearMap.id ∉ crossSpan (space A) (space B))
    (nonzero : level (space A) (space B) j ≠ ⊥)
    (stable : level (space A) (space B) (j+1) = level (space A) (space B) j) :
    (∃ n, 0 ∈ FixedSymmetric.risks A B (m-1) n) ↔
      (m : ℝ) < Cutoff.cutoff (General.curve A B) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact ⟨fun ⟨n,r⟩ => (Physical.infinite_cutoff e nonzero stable hm).mp
    ⟨n,Physical.fixed_subset r⟩, FixedSymmetric.infinite_height e nonzero stable⟩

/-- The exponential regime includes equality at the cutoff. -/
theorem theorem2_exponential {m : ℕ} (hm : 0 < m)
    (distinct : General.channelAction A ≠ General.channelAction B)
    (slow : (LinearMap.id ∈ crossSpan (space A) (space B) ∨ HasHeight (space A) (space B) 1) ∨
      (LinearMap.id ∉ crossSpan (space A) (space B) ∧ level (space A) (space B) 1 ≠ ⊥ ∧
        Cutoff.cutoff (General.curve A B) ≤ (m : ℝ))) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 0 < n → 0 < P A B m n ∧
      c*n ≤ -log (P A B m n) ∧ -log (P A B m n) ≤ C*n := by
  rcases slow with h | ⟨e,h,l⟩
  · exact Physical.exponential distinct h hm
  · exact Physical.threshold_exponential distinct e h hm l


/-- For a common replacement channel W, average over the binomial count of intact calls. -/
theorem replacement {D : Type} [Fintype D] (A : Channel I E F) (B : Channel J E F)
    (W : Channel D E F) {η : ℝ} (he : η ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    Crossover.expectation η n (Hidden.clean A B) ≤ Hidden.noisy A B W n η ∧
    Hidden.noisy A B W n η ≤ Hidden.clean A B n + n*η :=
  Hidden.binomial A B W he n


open QutritDevice in
/-- The signed qutrit pair changes regimes between four and five receivers. -/
theorem qutrit_transition : ∃ L : ℝ, 0 < L ∧ heightLaw (P plus minus 4) 2 L ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 0 < n → 0 < P plus minus 5 n ∧
      c*n ≤ -log (P plus minus 5 n) ∧ -log (P plus minus 5 n) ≤ C*n :=
  QutritDevice.four_vs_five

/-! ## 4. Spin detector and memory capacity

`balanced` sets r = t = 1/2. The detector randomizes the ports on each
call and reports a letter and a sign. `front 1` is the initial state of the
qubit `Bit`.
-/

open Spin

/-- Eq. (2). The common positive form may have off-diagonal blocks between signs. -/
theorem common_mass_jump :
    IsGreatest (Jump.fullMasses 0) 1 ∧
    (∀ z ∈ Ioo (0 : ℝ) 1, IsGreatest (Jump.fullMasses z) (z / 2)) ∧
    ¬ ContinuousWithinAt (fun z => sSup (Jump.fullMasses z)) (Icc 0 1) 0 :=
  Jump.full_jump

/-- Eq. (3) and B.3. The optimal qubit circuit attains the minimum over
arbitrary auxiliary spaces and the equivalent qutrit model. -/
theorem one_qubit (n : ℕ) :
    let p := Circuit.optimum balanced n
    (∃ f, Ports.Experiment Bit n f ∧ (f true (front 1) + f false (front 1)) / 2 = p) ∧
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (f : Bool → H → ℝ),
      Ports.Experiment H n f → ∀ x, ‖x‖ = 1 → p ≤ (f true x + f false x) / 2) ∧
    IsLeast (errors QutritDevice.plus QutritDevice.minus 1 n) p :=
  ⟨(Ports.optimum n).1, (Ports.optimum n).2, physical_optimal n⟩

/-- Eq. (4). The all-agreement protocol gives the upper bound on the error. -/
theorem balanced_rate :
    (∀ n : ℕ, 0 < Circuit.optimum balanced n ∧
      Circuit.optimum balanced n ≤ 1 / (2 * ((2 : ℝ) ^ (2 ^ n : ℕ) - 1))) ∧
    heightLaw (P QutritDevice.plus QutritDevice.minus 1) 2 (log 2) := by
  refine ⟨square_bound, ?_⟩
  simp only [heightLaw, Nat.cast_ofNat]
  exact exact_coefficient

/-! Quantum capacity is the supremum of unassisted entanglement-transmission
rates. Division by log 2 converts nats per use to qubits per use. -/

/-- C.4. Resetting the additional input level preserves phase-flip capacity. -/
theorem phase_capacity {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    let q := 1 + (p * log p + (1 - p) * log (1 - p)) / log 2
    Capacity.quantumCapacity (Coding.phase p) / log 2 = q ∧
    Capacity.quantumCapacity (Coding.padded p) / log 2 = q :=
  ⟨Coding.phase_capacity hp, Coding.padded_capacity hp⟩

open Individual.Examples in
/-- C.4. One use of the memory between calls, with arbitrary classical records.
The symmetric memory has two receivers. The phase-flip probability p is fixed
across all budgets for each ε. -/
theorem capacity_reversal {ε : ℝ} (positive : 0 < ε) :
    Capacity.quantumCapacity (kernel (symmetricMemory 1)) = 0 ∧
    (∃ (v : ℕ → ℝ) (L : ℝ),
      (∀ n, v n ∈ FixedSymmetric.risks QutritDevice.plus QutritDevice.minus 1 n) ∧
      0 < L ∧ heightLaw v 2 L ∧ heightLaw (P QutritDevice.plus QutritDevice.minus 2) 2 L) ∧
    ∃ p ∈ Ioo (0 : ℝ) (1 / 2),
      Capacity.channel (Coding.phase p) ∧ Capacity.channel (Coding.padded p) ∧
      1 - ε < Capacity.quantumCapacity (Coding.phase p) / log 2 ∧
      1 - ε < Capacity.quantumCapacity (Coding.padded p) / log 2 ∧
      ∀ n : ℕ, let e := sInf (Phase.Measured.risks p (n + 1))
               (2 * p) ^ n * (1 / 9 ^ (n + 1) / 4) ≤ e ∧ e ≤ (1 / 3) ^ (n + 1) / 2 := by
  simp only [heightLaw, Nat.cast_ofNat]
  exact Phase.Measured.capacity_reversal positive

/-! ## 5. Intermediate records and sign loss

`g i` is the expected signed vote of an observer at depth i. The comparison
reverses the current sign under the second setting. Ignoring both detector
outputs gives the observer outside the probe.
-/

section Readings
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {n : ℕ} {f : Bool → H → ℝ} {g : ℕ → Bool → H → ℝ}

/-- Eqs. (B6) and (B7). The denominator is the unrestricted optimum at the same budget. -/
theorem record_penalty (test : Ports.Observed H n f g) (x : H) (unit : ‖x‖ = 1) :
    1 + ∑ i ∈ Finset.range n, (1 - √(1 - ((g i true x - g i false x) / 2) ^ 2)) ≤
      (f true x + f false x) / 2 / Circuit.optimum balanced n := by
  simpa only [Ports.signal, add_zero, sub_zero] using test.penalty x unit

/-- Equal expected votes at every depth of an optimal experiment. -/
theorem zero_evidence (test : Ports.Observed H n f g) (x : H) (unit : ‖x‖ = 1)
    (optimal : (f true x + f false x) / 2 = Circuit.optimum balanced n) :
    ∀ i < n, g i true x = g i false x :=
  fun _ hi => test.zero x unit optimal hi

/-- Eq. (B8). Index i denotes call i + 1. The sign is withheld before use. -/
theorem restart_after_loss (C : Ports.Plan H n) (x : H) (unit : ‖x‖ = 1)
    {i : ℕ} (hi : i < n) (optimal : C.error x = Circuit.optimum balanced n) :
    IsLeast (C.recoveries x i) (Circuit.optimum balanced (n - (i + 1))) :=
  C.restart x unit hi optimal

/-- An unannounced flip of the final sign with fixed controls and a reoptimized decoder. -/
theorem final_sign_flip (C : Ports.Plan H (n + 1)) (x : H) (unit : ‖x‖ = 1)
    (optimal : C.error x = Circuit.optimum balanced (n + 1)) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) (1 / 2)) :
    IsLeast (C.noisy x p) (p + (1 - 2 * p) * Circuit.optimum balanced (n + 1)) :=
  C.sign_noise x unit optimal hp

end Readings

/-! ## 6. Two calls and independent trials

Backup accuracy is (1 + d)/2 for bias d. `Feasible d p` bounds the intact
error by p with bias at least d. `Recoverable d p` uses the available bias
after announced erasure of the final sign.
-/

/-- The optimal error with coherent storage, and a lower bound for every
two-call tester with a fully dephased memory and measurable records. -/
theorem two_call_errors :
    (0.026003229 ≤ Circuit.optimum balanced 2 ∧ Circuit.optimum balanced 2 < 0.026003230) ∧
    (∀ e ∈ Phase.Measured.risks (1 / 2) 2, 0.04289 ≤ e) :=
  ⟨⟨two_lower, two_upper⟩, fun _ he => Phase.Measured.two_classical he⟩

/-- Two parallel calls with an arbitrary reference G and a conditional readout M. -/
theorem two_call_parallel {G H : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : Ref ParallelTwo.Word G) (unit : ‖x‖ = 1)
    (M : ParallelTwo.Out → Ref ParallelTwo.Word G →ₗᵢ[ℂ] Double H) :
    0.04356 ≤ ParallelTwo.error (1 / 2) x M ∧ 0.03945 ≤ ParallelTwo.error 0.48 x M :=
  ParallelTwo.floors x unit M

/-- Eq. (B9) and B.6. The six weights attain both constrained optima
for positive detector weights r + t = 1. -/
theorem two_call_frontier (D : Optics) {d : ℝ} (hd : d ∈ Icc (0 : ℝ) (√D.t)) :
    ∃ X : Point, Weighted.valid D X ∧ d ≤ X.early ∧
      (∀ Y : Point, Weighted.valid D Y → d ≤ Y.early →
        Weighted.score D Y ≤ Weighted.score D X) ∧
      IsLeast {p | Weighted.Accessible D d p} ((1 - Weighted.score D X) / 2) ∧
      IsLeast {p | Weighted.Erased D d p} ((1 - Weighted.score D X) / 2) :=
  Weighted.optimum D hd.2

/-- Fig. 2. An 80% backup corresponds to bias 0.6. -/
theorem backup_at_eighty_percent :
    (∀ p : ℝ, Feasible 0.6 p → 0.03448450429 ≤ p) ∧
    ∃ p : ℝ, Feasible 0.6 p ∧ p < 0.03448450440 :=
  eighty_percent

/-- Mean error with a 1/9 probability of announced sign loss. -/
theorem announced_loss :
    (∀ d p : ℝ, Recoverable d p → 0.05227675144838 < (8 * p + (1 - d) / 2) / 9) ∧
    ∃ d p : ℝ, Recoverable d p ∧ (8 * p + (1 - d) / 2) / 9 < 0.05227675144840 ∧
      p ∈ Ioo 0.0371840356188 0.0371840356189 ∧
      (1 - d) / 2 ∈ Ioo 0.1730184780848 0.1730184780850 :=
  announced_one_in_nine

/-- B.6. Binomial tail bounds at 880 errors in 14,000 independent trials
under the stated per-trial error bounds. -/
theorem trial_predictions {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (comparison : 0.0718 ≤ p) (protected_error : q ≤ 0.05728) :
    Trials.pass 14000 880 p < 0.000016 ∧ 0.9976 < Trials.pass 14000 880 q :=
  trials hp hq comparison protected_error

/-! ## 7. Batches of detector calls

A schedule lists the number of parallel calls in each batch. In
`Batch.Lab.costs`, `true` denotes abstention with zero mistakes and `false`
denotes equal-prior error. Future choices may depend on earlier outcomes.
-/

open Spin.Batch in
/-- Eqs. (C2) and (C3). The backward weight starts at 1 for the empty schedule. -/
theorem fixed_schedule (s : List ℕ) (positive : ∀ b ∈ s, 1 ≤ b) :
    let w := (schedule s).w
    IsLeast (Lab.costs true (· = s)) (1 / w) ∧
    sInf (Lab.costs false (· = s)) ∈ Icc ((1 / w) / 2 ^ (s.sum + 4)) ((1 / w) / 2) :=
  Lab.fixed s positive

open Spin.Batch in
/-- C.1. The remainder holds for 2 ≤ k ≤ n with n/k computed in ℝ. -/
theorem batch_law {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) (abstention : Bool) :
    let allowed := fun s : List ℕ => (s.sum = n ∧ ∀ b ∈ s, 1 ≤ b) ∧ s.length ≤ k
    let R := sInf (Lab.costs abstention allowed)
    0 < R ∧ |-log R - log 3 * ((n : ℝ) / k) ^ k| ≤
      (2 * (k : ℝ) * 2 ^ (k - 1) + k + 6) * ((n : ℝ) ^ (k - 1) * log (3 * n)) :=
  Lab.batch_law hk hn abstention

end Quantum.Paper
