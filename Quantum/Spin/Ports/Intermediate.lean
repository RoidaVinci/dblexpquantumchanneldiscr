import Quantum.Spin.Ports.Experiment
import Quantum.Spin.Records.TracePenalty

/-! # Intermediate readings and the zero-bias theorem -/

/-! ## Port Readings -/

noncomputable section
open Real Finset
namespace Quantum.Spin.Ports
variable {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {n i : ℕ}

def relabel (p j : Bool) := if p then j else !j

def here (T : Prep H G) (V : Bool → Bool → G →ₗᵢ[ℂ] Double K) (p : Bool) (x : H) :=
  ∑ l, ∑ j, vote (V l j) (row balanced T p l (relabel p j) x)

def later (T : Prep H G) (f : Bool → Bool → Bool → G → ℝ) (p : Bool) (x : H) :=
  ∑ l, ∑ j, f l j p (row balanced T p l j x)

/-- Each history may use its own binary measurement. The sign reversal is
only applied at the observation being compared, never in the control tree. -/
inductive Reading : {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] →
    {n : ℕ} → Raw balanced H n → ℕ → (Bool → H → ℝ) → Prop where
  | now {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      {n : ℕ} {T : Prep H G} {F : Bool → Bool → Raw balanced G n}
      (V : Bool → Bool → G →ₗᵢ[ℂ] Double K) : Reading (.call T F) 0 (here T V)
  | next {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] {n i : ℕ} {T : Prep H G}
      {F : Bool → Bool → Raw balanced G n} {f : Bool → Bool → Bool → G → ℝ}
      (child : ∀ l j, Reading (F l j) i (f l j)) : Reading (.call T F) (i+1) (later T f)

def doubled (g : Bool → H → ℝ) (p : Bool) (v : Double H) := g p v.fst + g p v.snd

lemma row_pairing (T : Prep H G) (p l j : Bool) (v : Double H) :
    row balanced (paired T) p l j v = both (row balanced T p l j v.fst) (row balanced T p l j v.snd) := by
  cases p <;> cases l <;> cases j <;> apply WithLp.ofLp_injective 2 <;>
    simp [row,paired,twiceMap,sgn,amp,both]

lemma vote_pair (M : H →ₗᵢ[ℂ] Double K) (x y : H) :
    vote (pairedRead M) (both x y) = vote M x + vote M y := by
  change ‖both (M x).fst (M y).fst‖^2 - ‖both (M x).snd (M y).snd‖^2 = _
  rw [both_norm,both_norm,vote,vote];ring

variable {C : Raw balanced H n} {g : Bool → H → ℝ}

lemma Reading.copy (r : Reading C i g) : Reading (inert C) i (doubled g) := by
  induction r with
  | @now H G K _ _ _ _ _ _ n T F V =>
    have e : doubled (here T V) = here (paired T) (fun l j => pairedRead (V l j)) := by
      funext p v;simp only [doubled,here,row_pairing,vote_pair,sum_add_distrib]
    rw [e,inert];exact .now _
  | @next H G _ _ _ _ n i T F f child ih =>
    have e : doubled (later T f) = later (paired T) (fun l j => doubled (f l j)) := by
      funext p v;simp only [doubled,later,row_pairing,sum_add_distrib];rfl
    rw [e,inert];exact .next ih

def Form (f : H → ℝ) := ∀ x y : H, f (x+y) + f (x-y) = 2*f x + 2*f y

omit [InnerProductSpace ℂ H] in
lemma Form.neg {f : H → ℝ} (h : Form f) (x : H) : f (-x) = f x := by
  have a := h 0 0
  have b := h 0 x
  simp only [zero_add,sub_zero,zero_sub] at a b
  linarith

omit [InnerProductSpace ℂ H] in
lemma Form.signed {f : H → ℝ} (h : Form f) (j : Bool) (x : H) : f (sgn j x) = f x := by
  cases j;exact h.neg x;rfl

lemma vote_form (M : H →ₗᵢ[ℂ] Double G) : Form (vote M) := by
  intro x y
  simp [vote,@norm_add_sq ℂ,@norm_sub_sq ℂ];ring

lemma viaRow (T : Prep H G) (p l j : Bool) {f : G → ℝ} (h : Form f) :
    Form (fun x => f (row balanced T p l j x)) := by
  intro x y
  rw [← h]
  congr 2 <;> cases p <;> cases l <;> cases j <;>
    simp [row,sgn,amp,smul_add,smul_sub] <;> abel_nf

lemma Reading.form (r : Reading C i g) (p : Bool) : Form (g p) := by
  induction r with
  | @now H G K _ _ _ _ _ _ n T F V =>
    intro x y;simp only [here,mul_sum,← sum_add_distrib]
    apply sum_congr rfl;intro l _;apply sum_congr rfl;intro j _
    exact viaRow T p l _ (vote_form (V l j)) x y
  | @next H G _ _ _ _ n i T F f child ih =>
    intro x y;simp only [later,mul_sum,← sum_add_distrib]
    apply sum_congr rfl;intro l _;apply sum_congr rfl;intro j _
    exact viaRow T p l j (ih l j) x y

def signal (g : Bool → H → ℝ) (x y : H) := (g true (x+y)-g false (x-y))/2

lemma Reading.cone (r : Reading C i g) (x y : H) :
    Cone (‖x‖^2+‖y‖^2-C.defect x y i) (C.defect x y i) (signal g x y) := by
  induction r with
  | @now H G K _ _ _ _ _ _ n T F V =>
    have a : signal (here T V) x y = flipped balanced T V x y := by
      simp only [signal,here,flipped,← sum_div,sum_sub_distrib];rfl
    rw [a];exact flipped_cone _ _ _ _ _
  | @next H G _ _ _ _ n i T F f child ih =>
    have a : signal (later T f) x y = ∑ l, ∑ j,
        signal (f l j) (Raw.part balanced T l j x y) (Raw.part balanced T l j y x) := by
      simp only [signal,later,← sum_div,← sum_sub_distrib]
      congr 1;apply sum_congr rfl;intro l _;apply sum_congr rfl;intro j _
      rw [(Raw.halves balanced T l j x y).1,(Raw.halves balanced T l j x y).2]
      cases l <;> simp only [if_true,Bool.false_eq_true,if_false,id_eq,
        ((child _ j).form true).signed,((child _ j).form false).signed]
    have b := Raw.cone_sum fun l j => ih l j (Raw.part balanced T l j x y) (Raw.part balanced T l j y x)
    simp only [sum_sub_distrib,Raw.conserve] at b
    rw [a];exact b

end Quantum.Spin.Ports

end

/-! ## Port Experiment -/

noncomputable section
open Real Finset
namespace Quantum.Spin.Ports
variable {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {n i : ℕ}

def avg (T : Probe H G) (p l j : Bool) (x : H) (f : G → ℝ) :=
  (f (output T p l j true x)+f (output T p l j false x))/2

lemma avg_eq (T : Probe H G) (p l j : Bool) (x : H) {f : G → ℝ} (h : Form f) :
    avg T p l j x f = f (row balanced (reduce T) p l j x).fst + f (row balanced (reduce T) p l j x).snd := by
  rw [avg,matrix,matrix,show ∀ u : G, sgn true u = u from fun _ => rfl,
    show ∀ u : G, sgn false u = -u from fun _ => rfl,← sub_eq_add_neg,h _ _,h.signed];ring

def inspect (T : Probe H G) (V : Bool → Bool → G →ₗᵢ[ℂ] Double K) (p : Bool) (x : H) :=
  ∑ l, ∑ j, avg T p l (relabel p j) x (vote (V l j))

def follow (T : Probe H G) (f : Bool → Bool → Bool → G → ℝ) (p : Bool) (x : H) :=
  ∑ l, ∑ j, avg T p l j x (f l j p)

lemma inspect_eq (T : Probe H G) (V : Bool → Bool → G →ₗᵢ[ℂ] Double K) :
    inspect T V = here (reduce T) (fun l j => pairedRead (V l j)) := by
  funext p x;unfold inspect here
  apply sum_congr rfl;intro l _;apply sum_congr rfl;intro j _
  rw [avg_eq _ _ _ _ _ (vote_form _),← vote_pair];rfl

/-- A measurement independent of both outputs reads just the outside reference.
The singlet is traced out alongside the three triplet coordinates. -/
theorem outside_eq (T : Probe H G) (M : G →ₗᵢ[ℂ] Double K) (x y : H) :
    signal (inspect T (fun _ _ => M)) x y =
      bias M (T.c x) (T.c y) + bias M (T.b x) (T.b y) +
      bias M (T.a x) (T.a y) + bias M (T.s x) (T.s y) := by
  rw [inspect_eq]
  have r : signal (here (reduce T) (fun _ _ => pairedRead M)) x y =
      flipped balanced (reduce T) (fun _ _ => pairedRead M) x y := by
    simp only [signal,here,flipped,← sum_div,sum_sub_distrib];rfl
  rw [r,ignore_sign,no_letter_needed,outside]
  have add (u v a b : G) : bias (pairedRead M) (both u v) (both a b) = bias M u a + bias M v b := by
    change (vote (pairedRead M) (both (u+a) (v+b)) - vote (pairedRead M) (both (u-a) (v-b)))/2 =
      (vote M (u+a)-vote M (u-a))/2 + (vote M (v+b)-vote M (v-b))/2
    rw [vote_pair,vote_pair];ring
  simp only [reduce,pair,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.zero_apply,add]
  rw [show bias M 0 0 = 0 by simp [bias]];ring

def stage (T : Probe H G) (V : Bool → Bool → G →ₗᵢ[ℂ] Double K)
    (g : Bool → Bool → ℕ → Bool → G → ℝ) : ℕ → Bool → H → ℝ
  | 0 => inspect T V
  | i+1 => follow T (fun l j => g l j i)

/-- The observer asks a counterfactual question at each depth. These readings
are never applied to the state that continues to the next detector call. -/
inductive Observed : (H : Type) → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] →
    ℕ → (Bool → H → ℝ) → (ℕ → Bool → H → ℝ) → Prop where
  | read {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] (M : H →ₗᵢ[ℂ] Double G) :
    Observed H 0 (Circuit.fail M) 0
  | call {n : ℕ} {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      (T : Probe H G) (V : Bool → Bool → G →ₗᵢ[ℂ] Double K)
      {f : Bool → Bool → Bool → G → ℝ} {g : Bool → Bool → ℕ → Bool → G → ℝ}
      (children : ∀ l j, Observed G n (f l j) (g l j)) :
    Observed H (n+1) (follow T f) (stage T V g)

variable {f : Bool → H → ℝ} {g : ℕ → Bool → H → ℝ}

theorem Observed.transfer (h : Observed H n f g) :
    ∃ C : Raw balanced H n, (∀ p x, f p x = C.wrong p x) ∧ ∀ i < n, Reading C i (g i) := by
  induction h with
  | read M => exact ⟨.read M,fun _ _ => rfl,by omega⟩
  | @call n H G K _ _ _ _ _ _ T V f g child ih =>
    choose C e r using ih
    refine ⟨.call (reduce T) (fun l j => inert (C l j)),?_,?_⟩
    · intro p x;simp only [follow,avg,e,average,Raw.wrong]
    · intro i hi
      cases i with
      | zero => rw [stage,inspect_eq];exact .now _
      | succ i =>
        have R := fun l j => r l j i (Nat.lt_of_succ_lt_succ hi)
        have a : follow T (fun l j => g l j i) = later (reduce T) (fun l j => doubled (g l j i)) := by
          funext p x;unfold follow later
          apply sum_congr rfl;intro l _;apply sum_congr rfl;intro j _
          exact avg_eq _ _ _ _ _ ((R l j).form p)
        rw [stage,a];exact .next (fun l j => (R l j).copy)

theorem Observed.penalty (h : Observed H n f g) (x : H) (hx : ‖x‖=1) :
    1 + ∑ i ∈ range n, (1-√(1-(signal (g i) x 0)^2)) ≤
      (f true x + f false x)/2 / Circuit.optimum balanced n := by
  obtain ⟨C,e,r⟩ := h.transfer
  have a (i : ℕ) (hi : i ∈ range n) : 1-√(1-(signal (g i) x 0)^2) ≤ 2*C.defect x 0 i := by
    apply Circuit.price (C.pos x 0 i)
    left;simpa [hx] using ((r i (mem_range.mp hi)).cone x 0).sq
  have b := sum_le_sum a
  rw [← mul_sum] at b
  have u := C.penalty x hx
  rw [show 2*balanced.t/balanced.r=2 by norm_num [balanced],Raw.error,add_zero,sub_zero] at u
  have hp : 0 < Circuit.optimum balanced n := half_pos (sheet balanced n).pos
  rw [e,e,le_div_iff₀ hp,mul_comm]
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl b) hp.le).trans u

theorem Observed.zero (h : Observed H n f g) (x : H) (hx : ‖x‖=1)
    (opt : (f true x + f false x)/2 = Circuit.optimum balanced n) (hi : i < n) :
    g i true x = g i false x := by
  obtain ⟨C,e,r⟩ := h.transfer
  have b := ((r i hi).cone x 0).sq
  have z := C.optimal_zero x hx (by simpa only [e,Raw.error,add_zero,sub_zero] using opt) hi
  rw [z,mul_zero,signal,add_zero,sub_zero] at b
  exact sub_eq_zero.mp (by linarith only [sq_eq_zero_iff.mp (le_antisymm b (sq_nonneg _))])

end Quantum.Spin.Ports

end
