import Quantum.Spin.Tensor.Words

/-! # Translation and the parallel column bound -/

/-! ## Translate -/

noncomputable section
open Real Set Finset
namespace Quantum.Spin.Batch.Parallel

def coeff (x : ℝ) (n i : ℕ) := (n.choose i : ℝ) * x^(n-i)
def raise (x : ℝ) (f : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range (n+1), coeff x n i * f i
def past (x : ℝ) (f : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, coeff x n i * f i
def shift (f : ℕ → ℝ) (i : ℕ) := f (i+1)

variable {x : ℝ} {f g : ℕ → ℝ} {n : ℕ}

lemma raise_split (x : ℝ) (f : ℕ → ℝ) (n : ℕ) : raise x f n = past x f n + f n := by
  simp [raise,past,sum_range_succ,coeff]

lemma raise_succ (x : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    raise x f (n+1) = raise x (shift f) n + x*raise x f n := by
  have a (i : ℕ) (h : i ≤ n) : coeff x (n+1) (i+1) = coeff x n i + x*coeff x n (i+1) := by
    rcases h.eq_or_lt with e|e
    · subst i;simp [coeff]
    · unfold coeff
      rw [Nat.choose_succ_succ,Nat.add_sub_add_right,Nat.cast_add,
        show n-i = n-(i+1)+1 by omega,pow_succ];ring
  have d : (∑ i ∈ range (n+1), coeff x n (i+1)*f (i+1)) + coeff x n 0*f 0 = raise x f n := by
    rw [← sum_range_succ' (fun i => coeff x n i*f i),sum_range_succ]
    simp [raise,coeff]
  conv => rhs;rhs;rw [← d,mul_add]
  rw [raise,sum_range_succ',← add_assoc,raise,mul_sum,← sum_add_distrib]
  congr 1
  · apply sum_congr rfl;intro i hi
    rw [a i (by simpa using hi),shift];ring
  · simp [coeff,pow_succ];ring

lemma raise_add (x : ℝ) (f g : ℕ → ℝ) (n : ℕ) :
    raise x (fun i => f i+g i) n = raise x f n + raise x g n := by
  simp [raise,mul_add,sum_add_distrib]

lemma raise_const (x s : ℝ) (n : ℕ) : raise x (fun _ => s) n = (1+x)^n*s := by
  induction n with
  | zero => simp [raise,coeff]
  | succ n ih => rw [raise_succ,show shift (fun _ => s) = fun _ => s from rfl,ih,pow_succ];ring

lemma past_compare (hx : 0 ≤ x) (h : ∀ i < n, f i ≤ g i) : past x f n ≤ past x g n := by
  apply sum_le_sum;intro i hi
  exact mul_le_mul_of_nonneg_left (h i (mem_range.mp hi)) (by unfold coeff; positivity)

lemma past_nonneg (hx : 0 ≤ x) (h : ∀ i < n, 0 ≤ f i) : 0 ≤ past x f n := by
  exact sum_nonneg fun i hi => mul_nonneg (by unfold coeff;positivity) (h i (mem_range.mp hi))

lemma past_inc (hx : 0 ≤ x) (hp : ∀ i ≤ n, 0 ≤ f i) (hm : ∀ i < n, f i ≤ f (i+1)) :
    past x f n ≤ past x f (n+1) := by
  have a := past_compare (f:=f) (g:=shift f) hx hm
  have b : 0 ≤ raise x f n := by
    rw [raise_split];exact add_nonneg (past_nonneg hx (fun i h => hp _ h.le)) (hp _ le_rfl)
  have c := raise_succ x f n
  rw [raise_split,raise_split x (shift f),shift] at c
  linarith only [a,c,mul_nonneg hx b]

def lam (D : Optics) := 2*D.t/D.r
lemma lam_pos (D : Optics) : 0 < lam D := div_pos (by linarith [D.ht]) D.hr

def argument (D : Optics) (s : ℝ) (g : ℕ → ℝ) (i : ℕ) := (1+lam D)^i*s + past (lam D) g i
def price (D : Optics) (s : ℝ) (g : ℕ → ℝ) (i : ℕ) := argument D s g i + g i
def returned (D : Optics) (s : ℝ) (g : ℕ → ℝ) (i : ℕ) := price D s g i - (argument D s g i-s)/2

lemma translate (D : Optics) (s : ℝ) (g : ℕ → ℝ) (i : ℕ) :
    price D s g i = raise (lam D) (fun k => s+g k) i := by
  rw [raise_add _ (fun _ => s) g,raise_const,raise_split,price,argument];ring

lemma prior (D : Optics) (s : ℝ) (g : ℕ → ℝ) (i : ℕ) :
    argument D s g i = s + past (lam D) (fun k => s+g k) i := by
  have e := translate D s g i
  rw [price,raise_split] at e;linarith

end Quantum.Spin.Batch.Parallel

end

/-! ## Monotone Slope -/

noncomputable section
open Real Set Finset
namespace Quantum.Spin.Batch.Parallel

/-- The excess is `Y(u)-u`. Only arguments in the stated domain are used. -/
structure Excess where
  domain : Set ℝ
  gap : ℝ → ℝ
  pos : ∀ u ∈ domain, 0 ≤ gap u
  mono : MonotoneOn gap domain

structure Valid (D : Optics) (Y : Excess) (b : ℕ) (s : ℝ) (g : ℕ → ℝ) : Prop where
  start : 0 ≤ s
  inside : ∀ i ≤ b, argument D s g i ∈ Y.domain
  step : ∀ i ≤ b, g i = Y.gap (argument D s g i)

variable {D : Optics} {Y : Excess} {b : ℕ} {s t : ℝ} {g h : ℕ → ℝ}

lemma Valid.nonneg (v : Valid D Y b s g) (i : ℕ) (hi : i ≤ b) : 0 ≤ g i :=
  (Y.pos _ (v.inside i hi)).trans_eq (v.step i hi).symm

lemma Valid.above (v : Valid D Y b s g) (i : ℕ) (hi : i ≤ b) : s ≤ argument D s g i := by
  rw [prior]
  exact le_add_of_nonneg_right (past_nonneg (lam_pos D).le fun j hj =>
    add_nonneg v.start (v.nonneg j (by omega)))

lemma Valid.inc (v : Valid D Y b s g) (i : ℕ) (hi : i < b) :
    argument D s g i ≤ argument D s g (i+1) ∧ g i ≤ g (i+1) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have a : argument D s g i ≤ argument D s g (i+1) := by
      rw [prior,prior]
      exact add_le_add_right (past_inc (lam_pos D).le (fun j hj =>
        add_nonneg v.start (v.nonneg j (by omega))) (fun j hj =>
        add_le_add_right (ih j hj (by omega)).2 _)) _
    exact ⟨a,by rw [v.step i hi.le,v.step (i+1) hi];exact Y.mono (v.inside _ hi.le) (v.inside _ hi) a⟩

lemma Valid.largest (v : Valid D Y b s g) {i : ℕ} (hi : i ≤ b) :
    price D s g i + g i ≤ price D s g b + g b := by
  suffices z : ∀ k, i ≤ k → k ≤ b → price D s g i + g i ≤ price D s g k + g k from z b hi le_rfl
  intro k hk
  induction hk with
  | refl => exact fun _ => le_rfl
  | @step j _ ih =>
    intro hj
    obtain ⟨a,c⟩ := v.inc j hj
    exact (ih (by omega)).trans (add_le_add (add_le_add a c) c)

lemma Valid.compare (v : Valid D Y b s g) (u : Valid D Y b t h) (le : s ≤ t) (i : ℕ) (hi : i ≤ b) :
    argument D s g i-s ≤ argument D t h i-t ∧ g i ≤ h i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have a : argument D s g i-s ≤ argument D t h i-t := by
      rw [prior,prior,add_sub_cancel_left,add_sub_cancel_left]
      exact past_compare (lam_pos D).le fun j hj => add_le_add le (ih j hj (by omega)).2
    refine ⟨a,?_⟩
    rw [v.step i hi,u.step i hi]
    exact Y.mono (v.inside i hi) (u.inside i hi) (by linarith)

theorem returned_gap (v : Valid D Y b s g) : 0 ≤ returned D s g b-s := by
  unfold returned price;linarith only [v.above b le_rfl,v.nonneg b le_rfl]

theorem returned_mono (v : Valid D Y b s g) (u : Valid D Y b t h) (le : s ≤ t) :
    returned D s g b-s ≤ returned D t h b-t := by
  obtain ⟨a,c⟩ := v.compare u le b le_rfl
  unfold returned price;linarith only [a,c]

end Quantum.Spin.Batch.Parallel

end

/-! ## Columns -/

noncomputable section
open Real Set Finset Quantum.Spin.Batch.Tensor
namespace Quantum.Spin.Batch.Parallel

/-- Contract the first input column with the two output rows. The index
counts A outcomes in the other positions. -/
def column (D : Optics) (signed : Bool) : Letter → (ℕ → ℝ) → ℕ → ℝ
  | .a, f => shift f
  | .b, f => f
  | .c, f => fun i => D.r*f (i+1) + (if signed then -D.t else D.t)*f i

def tensor (D : Optics) (signed : Bool) : List Letter → (ℕ → ℝ) → ℝ
  | [], f => f 0
  | l::w, f => tensor D signed w (column D signed l f)

def adjusted (D : Optics) (l : Letter) (f : ℕ → ℝ) : ℕ → ℝ :=
  if l = .a then fun i => f (i+1)+lam D*f i else column D false l f

lemma raise_linear (x r t : ℝ) (f : ℕ → ℝ) (i : ℕ) :
    raise x (fun j => r*f (j+1)+t*f j) i = r*raise x (shift f) i + t*raise x f i := by
  rw [raise,raise,raise,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl;intro j _;rw [shift];ring

lemma move (D : Optics) (l : Letter) (f : ℕ → ℝ) :
    column D true l (raise (lam D) f) = raise (lam D) (adjusted D l f) := by
  funext i
  have u : D.r*lam D = 2*D.t := mul_div_cancel₀ _ D.hr.ne'
  cases l with
  | b => rfl
  | a =>
    change raise (lam D) f (i+1) = raise (lam D) (fun j => f (j+1)+lam D*f j) i
    simpa only [one_mul] using (raise_succ (lam D) f i).trans
      (by simpa only [one_mul] using (raise_linear (lam D) 1 (lam D) f i).symm)
  | c =>
    change D.r*raise (lam D) f (i+1) + -D.t*raise (lam D) f i =
      raise (lam D) (fun j => D.r*f (j+1)+D.t*f j) i
    rw [raise_succ,raise_linear];linear_combination raise (lam D) f i * u

variable {D : Optics} {f g : ℕ → ℝ} {s : ℝ}

lemma step_lower (l : Letter) {n : ℕ} (hp : ∀ i ≤ n+1, 0 ≤ f i)
    (lo : ∀ i ≤ n+1, s+g i ≤ f i) :
    (∀ i ≤ n, 0 ≤ adjusted D l f i) ∧ (∀ i ≤ n, s + column D false l g i ≤ adjusted D l f i) ∧
    (l ≠ .a → (∀ i ≤ n+1, f i = s+g i) → ∀ i ≤ n, adjusted D l f i = s + column D false l g i) := by
  have r := D.hr
  have t := D.ht
  cases l with
  | b => exact ⟨fun i hi => hp i (by omega),fun i hi => lo i (by omega),fun _ e i hi => e i (by omega)⟩
  | a =>
    exact ⟨fun i hi => add_nonneg (hp (i+1) (by omega)) (mul_nonneg (lam_pos D).le (hp i (by omega))),
      fun i hi => (lo (i+1) (by omega)).trans (le_add_of_nonneg_right
        (mul_nonneg (lam_pos D).le (hp i (by omega)))),by simp⟩
  | c =>
    simp only [adjusted,column,reduceCtorEq,if_false,Bool.false_eq_true]
    refine ⟨fun i hi => add_nonneg (mul_nonneg r.le (hp (i+1) (by omega)))
      (mul_nonneg t.le (hp i (by omega))),fun i hi => ?_,?_⟩
    · linarith only [mul_le_mul_of_nonneg_left (lo (i+1) (by omega)) r.le,
        mul_le_mul_of_nonneg_left (lo i (by omega)) t.le,congrArg (fun a => a*s) D.total]
    · intro _ eq i hi
      rw [eq (i+1) (by omega),eq i (by omega)]
      linear_combination s * D.total

lemma tensor_lower (D : Optics) (w : List Letter) (hp : ∀ i ≤ w.length, 0 ≤ f i)
    (lo : ∀ i ≤ w.length, s+g i ≤ f i) :
    s + tensor D false w g ≤ tensor D true w (raise (lam D) f) ∧
    (.a ∉ w → (∀ i ≤ w.length, f i = s+g i) → tensor D true w (raise (lam D) f) = s + tensor D false w g) := by
  induction w generalizing f g with
  | nil => simp [tensor,raise,coeff,lo 0 (by simp)]
  | cons l w ih =>
    rw [tensor,tensor,move]
    obtain ⟨h0,h1,q⟩ := step_lower (D:=D) (n:=w.length) l hp lo
    obtain ⟨low,equal⟩ := ih h0 h1
    refine ⟨low,fun h e => equal (fun m => h (List.mem_cons_of_mem l m)) ?_⟩
    exact q (fun z => h (by simp [z])) e

lemma tensor_upper (D : Optics) (w : List Letter) {K : ℝ}
    (hi : ∀ i ≤ w.length, |f i|+g i ≤ K) :
    |tensor D true w f| + tensor D false w g ≤ K := by
  induction w generalizing f g with
  | nil => exact hi 0 le_rfl
  | cons l w ih =>
    rw [tensor,tensor]
    apply ih
    intro i h
    rw [List.length_cons] at hi
    cases l with
    | a => exact hi (i+1) (by omega)
    | b => exact hi i (by omega)
    | c =>
      change |D.r*f (i+1) + -D.t*f i| + (D.r*g (i+1)+D.t*g i) ≤ K
      have u := abs_add_le (D.r*f (i+1)) (-D.t*f i)
      rw [abs_mul,abs_mul,abs_neg,abs_of_pos D.hr,abs_of_pos D.ht] at u
      linarith only [u,mul_le_mul_of_nonneg_left (hi (i+1) (by omega)) D.hr.le,
        mul_le_mul_of_nonneg_left (hi i (by omega)) D.ht.le,congrArg (fun a => a*K) D.total]

variable {Y : Excess} {b : ℕ}

/-- Both componentwise tensor bounds and equality for every c,b word. -/
theorem columns (v : Valid D Y b s g) (w : List Letter) (hw : w.length = b) :
    s ≤ tensor D true w (price D s g) - tensor D false w g ∧
    tensor D true w (price D s g) + tensor D false w g ≤ 2*price D s g b-argument D s g b ∧
    (.a ∉ w → tensor D true w (price D s g) - tensor D false w g = s) := by
  have eq : price D s g = raise (lam D) (fun i => s+g i) := funext (translate D s g)
  obtain ⟨l,e⟩ := tensor_lower (f:=fun i => s+g i) (g:=g) (s:=s) D w
    (fun i h => add_nonneg v.start (v.nonneg i (h.trans_eq hw))) (fun _ _ => le_rfl)
  rw [← eq] at l e
  refine ⟨by linarith only [l],?_,fun a => by linarith only [e a (fun _ _ => rfl)]⟩
  have z := tensor_upper (f:=price D s g) (g:=g) (K:=price D s g b + g b) D w (by
    intro i hi
    have a := hi.trans_eq hw
    rw [abs_of_nonneg (show 0 ≤ price D s g i from add_nonneg (v.start.trans (v.above i a)) (v.nonneg i a))]
    exact v.largest a)
  have r : price D s g b = argument D s g b + g b := rfl
  linarith only [z,r,le_abs_self (tensor D true w (price D s g))]

theorem word_bound (v : Valid D Y b s g) (w : List Letter) (hw : w.length = b)
    {p m : ℝ} (hp : 0 ≤ p) (hm : 0 ≤ m) :
    returned D s g b * (p-m) - (returned D s g b-s)*(p+m) ≤
    tensor D true w (price D s g)*(p-m) - tensor D false w g*(p+m) := by
  obtain ⟨a,c,_⟩ := columns v w hw
  unfold returned
  linarith only [mul_le_mul_of_nonneg_right a hp,mul_le_mul_of_nonneg_right c hm]

theorem support {I : Type} [Fintype I] (v : Valid D Y b s g)
    (w : I → List Letter) (hw : ∀ i, (w i).length = b) (p m : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hm : ∀ i, 0 ≤ m i) {E : ℝ}
    (child : (∑ i, (tensor D true (w i) (price D s g)*(p i-m i) -
      tensor D false (w i) g*(p i+m i))) ≤ E) :
    returned D s g b * (∑ i, (p i-m i)) - (returned D s g b-s)*(∑ i, (p i+m i)) ≤ E := by
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  exact (sum_le_sum (fun i _ => word_bound v (w i) (hw i) (hp i) (hm i))).trans child

end Quantum.Spin.Batch.Parallel

end
