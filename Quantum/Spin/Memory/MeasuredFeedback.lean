import Quantum.Spin.Capacity.Formula
import Quantum.Spin.Records.Continuous

/-! # Feedback through a single noisy qubit with measurable records -/

/-! ## Phase Measured -/

noncomputable section
open Real Set Finset MeasureTheory Quantum.Individual Quantum.Spin.RecordSpace
open scoped InnerProductSpace
namespace Quantum.Spin.Phase.Measured
variable {Ω G : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

def left (T : Prep Bit G) : Bit →ₗ[ℂ] Double G where
  toFun := T.A balanced
  map_add' := by intros; apply WithLp.ofLp_injective 2;simp [Prep.A,both,amp,smul_add]
  map_smul' := by intro z x; apply WithLp.ofLp_injective 2
                  simp [Prep.A,both,amp,smul_comm (↑(√balanced.r):ℂ) z]

def right (T : Prep Bit G) (p : Bool) : Bit →ₗ[ℂ] Double G where
  toFun := input T p
  map_add' := by intros; apply WithLp.ofLp_injective 2; cases p <;> simp [input,both,amp,sgn,smul_add,add_comm]
  map_smul' := by intro z x; apply WithLp.ofLp_injective 2; cases p <;>
                   simp [input,both,amp,sgn,smul_comm (↑(√balanced.t):ℂ) z]

-- There is no memory use after the last call.
def pass (r : ℝ) (n : ℕ) (f : Bit → ℝ) := if n = 0 then f else noise r f
def term (r : ℝ) (n : ℕ) (T : Prep Bit G) (A B : Density μ (Double G) Bit)
    (f : Ω → Bool → Bit → ℝ) (p : Bool) (x : Bit) (w : Ω) :=
  pass r n (f w p) (A.A w (left T x)) + pass r n (f w p) (B.A w (right T p x))

inductive Tree (r : ℝ) : ℕ → (Bool → Bit → ℝ) → Prop
  | guess (g : Bool) : Tree r 0 (loss g)
  | step {Ω G : Type} [MeasurableSpace Ω] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
      {n : ℕ} (μ : Measure Ω) (T : Prep Bit G) (A B : Density μ (Double G) Bit)
      {f : Ω → Bool → Bit → ℝ} (S : Set Ω) (good : ∀ᵐ w ∂μ, w ∈ S)
      (child : ∀ w ∈ S, Tree r n (f w))
      (finite : ∀ p x, Integrable (term r n T A B f p x) μ) :
      Tree r (n+1) (fun p x => ∫ w, term r n T A B f p x w ∂μ)

variable {r : ℝ} {n : ℕ} {f : Bool → Bit → ℝ}

lemma quad_step (hr : r ∈ Icc (0:ℝ) (1/2)) (T : Prep Bit G) (A B : Density μ (Double G) Bit)
    {h : Ω → Bool → Bit → ℝ} (p : Bool) (w : Ω) (q : Quadratic (h w p)) :
    Quadratic (fun x => term r n T A B h p x w) := by
  have a : Quadratic (pass r n (h w p)) := by unfold pass;split;exact q;exact q.mix hr
  unfold term
  refine ⟨fun x => add_nonneg (a.1 _) (a.1 _),?_,?_⟩
  · intro z x;simp only [map_smul,a.2.1,mul_add]
  · intro x y;simp only [map_add,map_sub]
    linear_combination a.2.2 (A.A w (left T x)) (A.A w (left T y)) +
      a.2.2 (B.A w (right T p x)) (B.A w (right T p y))

theorem Tree.quadratic (t : Tree r n f) (hr : r ∈ Icc (0:ℝ) (1/2)) (p : Bool) : Quadratic (f p) := by
  induction t with
  | guess g => exact loss_quad g p
  | @step Ω G _ _ _ n μ T A B h S good child finite ih =>
    have q : ∀ᵐ w ∂μ, Quadratic (fun x => term r n T A B h p x w) := by
      filter_upwards [good] with w hw using quad_step hr T A B p w (ih w hw)
    constructor
    · intro x; apply integral_nonneg_of_ae;filter_upwards [q] with w hw using hw.1 x
    constructor
    · intro c x;rw [← integral_const_mul]
      apply integral_congr_ae;filter_upwards [q] with w hw using hw.2.1 c x
    · intro x y
      rw [← integral_add (finite p _) (finite p _),← integral_const_mul,← integral_const_mul,
        ← integral_add ((finite p x).const_mul _) ((finite p y).const_mul _)]
      apply integral_congr_ae;filter_upwards [q] with w hw using hw.2.2 x y

def factor (r : ℝ) (n : ℕ) := if n = 0 then 1 else 2*r

lemma factor_pos (hr : 0 ≤ r) (n : ℕ) : 0 ≤ factor r n := by unfold factor;split <;> positivity

lemma pass_lower (t : Tree r n f) (hr : r ∈ Icc (0:ℝ) (1/2)) (p : Bool) (x : Bit) :
    factor r n * classical (f p) x ≤ pass r n (f p) x := by
  cases t with
  | guess g =>
    have a : ∑ j, ‖coeff j x‖^2 = ‖x‖^2 := by rw [Fintype.sum_bool,WithLp.prod_norm_sq_eq_of_L2];rfl
    by_cases eq : g=p <;> simp [factor,pass,classical,loss,eq,ket_norm]
    rw [Fintype.sum_bool] at a;exact a.le
  | step μ T A B S good child finite =>
    have q := (Tree.step (r:=r) μ T A B S good child finite).quadratic hr p
    simp only [factor,pass,Nat.succ_ne_zero,if_false]
    rw [decomposition q]
    exact le_add_of_nonneg_left (mul_nonneg (by linarith [hr.2]) (q.1 x))

def budget (r : ℝ) (n : ℕ) := (2*r)^(n-1)

lemma advance (r : ℝ) (n : ℕ) : factor r n * budget r n = budget r (n+1) := by
  cases n <;> simp [factor,budget,pow_succ']

def support (n : ℕ) (t a b : ℝ) := 2*t/3^n * Record.root a b - t^2*(a+b)

lemma stop (g : Bool) (x : Bit) (hx : ‖x‖=1) (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    support 0 t a b ≤ a * loss g true x + b * loss g false x := by
  have h := Real.sqrt_mul ha b
  have s := Real.sq_sqrt ha
  have v := Real.sq_sqrt hb
  cases g <;> simp [support,Record.root,h,loss,hx] <;>
    nlinarith only [sq_nonneg (t*√a-√b),sq_nonneg (t*√b-√a),sq_nonneg (t*√a),
      sq_nonneg (t*√b),congrArg (fun z => t^2*z) s,congrArg (fun z => t^2*z) v,s,v]

def line (n : ℕ) (t a b : ℝ) (u v w c d : ℝ) :=
  2*t/3^n * Record.root a b * (u+(v-w)/3) - t^2*(a*(u+c)+b*(u+d))

lemma lower (n : ℕ) (a b t u : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (x y : ℂ) : line n t a b u (‖x‖^2) (‖y‖^2) (‖x+y‖^2) (‖x-y‖^2) ≤
      support n t (a*(u+‖x+y‖^2)) (b*(u+‖x-y‖^2)) := by
  let c := u+‖x+y‖^2
  let d := u+‖x-y‖^2
  have z : Record.root (a*c) (b*d) = Record.root a b * Record.root c d := by
    unfold Record.root;rw [show a*c*(b*d) = a*b*(c*d) by ring,Real.sqrt_mul (mul_nonneg ha hb)]
  have h := Record.lower_product (x:=x) (y:=y) hu
  have k : u+(‖x‖^2-‖y‖^2)/3 ≤ Record.root c d := by
    unfold c d;linarith only [h,le_abs_self (‖x‖^2-‖y‖^2),abs_nonneg (‖x‖^2-‖y‖^2)]
  unfold line support
  rw [z,← mul_assoc]
  exact sub_le_sub (mul_le_mul_of_nonneg_left k (by unfold Record.root;positivity)) le_rfl

def Bound (r : ℝ) (n : ℕ) (f : Bool → Bit → ℝ) :=
  ∀ x : Bit, ‖x‖=1 → ∀ a b t : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ t →
    budget r n * support n t a b ≤ a*f true x + b*f false x

lemma masses (x : Bit) : ∑ j, ‖coeff j x‖^2 = ‖x‖^2 := by
  rw [Fintype.sum_bool,WithLp.prod_norm_sq_eq_of_L2];rfl

lemma local_bound (h : Tree r n f) (hr : r ∈ Icc (0:ℝ) (1/2)) (ih : Bound r n f)
    (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (u v w : Bit) :
    budget r (n+1) * line n t a b (‖u‖^2) (‖v‖^2) (‖w‖^2) (‖v+w‖^2) (‖v-w‖^2) ≤
      a*(pass r n (f true) u + pass r n (f true) (v+w)) +
      b*(pass r n (f false) u + pass r n (f false) (v-w)) := by
  have branch (j : Bool) :=
    (mul_le_mul_of_nonneg_left (lower n a b t (‖coeff j u‖^2) ha hb ht (sq_nonneg _) (coeff j v) (coeff j w))
      (show 0 ≤ budget r n from pow_nonneg (by linarith [hr.1]) _)).trans
        (ih (ket j) (ket_norm j) _ _ t (by positivity) (by positivity) ht)
  have H := sum_le_sum (s:=univ) fun j _ => branch j
  simp only [← map_add,← map_sub,line,add_mul,mul_assoc,sum_sub_distrib,sum_add_distrib,
    ← mul_sum,← sum_div,masses] at H
  have q := mul_le_mul_of_nonneg_left H (factor_pos hr.1 n)
  rw [← advance]
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (pass_lower h hr true u) (pass_lower h hr true (v+w))) ha)
    (mul_le_mul_of_nonneg_left (add_le_add (pass_lower h hr false u) (pass_lower h hr false (v-w))) hb))
  unfold classical line
  linarith only [q]

end Quantum.Spin.Phase.Measured

end

/-! ## Phase Integral -/

noncomputable section
open Real Set Finset MeasureTheory Quantum.Individual Quantum.Spin.RecordSpace
open scoped InnerProductSpace
namespace Quantum.Spin.Phase.Measured
variable {Ω G : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

lemma integrate_line (n : ℕ) (t a b k : ℝ) {u v w c d e g : Ω → ℝ}
    (hu : Integrable u μ) (hv : Integrable v μ) (hw : Integrable w μ)
    (hc : Integrable c μ) (hd : Integrable d μ) (he : Integrable e μ) (hg : Integrable g μ)
    (h : ∀ᵐ i ∂μ, k * line n t a b (u i) (v i) (w i) (c i) (d i) ≤ a*e i + b*g i) :
    k * line n t a b (∫ i, u i ∂μ) (∫ i, v i ∂μ) (∫ i, w i ∂μ) (∫ i, c i ∂μ) (∫ i, d i ∂μ) ≤
      a*(∫ i, e i ∂μ) + b*(∫ i, g i ∂μ) := by
  have y := hu.add ((hv.sub hw).div_const 3)
  have z := ((hu.add hc).const_mul a).add ((hu.add hd).const_mul b)
  have H := integral_mono_ae (((y.const_mul (2*t/3^n * Record.root a b)).sub
    (z.const_mul (t^2))).const_mul k) ((he.const_mul a).add (hg.const_mul b)) h
  simp only [Pi.add_apply,Pi.sub_apply] at H
  erw [integral_const_mul,integral_sub (y.const_mul _) (z.const_mul _),integral_const_mul,
    integral_add hu ((hv.sub hw).div_const _),integral_div,integral_sub hv hw,
    integral_const_mul,integral_add ((hu.add hc).const_mul _) ((hu.add hd).const_mul _),
    integral_const_mul,integral_const_mul,integral_add hu hc,integral_add hu hd,
    integral_add (he.const_mul _) (hg.const_mul _),integral_const_mul,integral_const_mul] at H
  exact H

def first (T : Prep Bit G) (x : Bit) := both (T.b x) 0
def second (T : Prep Bit G) (x : Bit) := both 0 (amp balanced.t (T.c x))

lemma plus (T : Prep Bit G) (x : Bit) : right T true x = first T x + second T x := by
  change input T true x = _;apply WithLp.ofLp_injective 2;simp [input,first,second,both,sgn]
lemma minus (T : Prep Bit G) (x : Bit) : right T false x = first T x - second T x := by
  change input T false x = _;apply WithLp.ofLp_injective 2;simp [input,first,second,both,sgn]

lemma detector (T : Prep Bit G) (x : Bit) (hx : ‖x‖=1) (n : ℕ) (a b t : ℝ) (ht : 0 ≤ t) :
    support (n+1) t a b ≤ line n t a b (‖left T x‖^2) (‖first T x‖^2) (‖second T x‖^2)
      (‖right T true x‖^2) (‖right T false x‖^2) := by
  have s := T.mass x
  rw [hx,one_pow] at s
  change _ ≤ line n t a b (‖T.A balanced x‖^2) _ _ (‖input T true x‖^2) (‖input T false x‖^2)
  rw [Prep.A_sq]
  simp only [first,second,input,sgn,if_true,Bool.false_eq_true,if_false,both_norm,norm_neg,
    norm_zero,zero_pow (by decide : 2 ≠ 0),balanced,amp_sq (by norm_num : 0 ≤ (1:ℝ)/2)]
  have u : ‖T.a x‖^2 + 1/2*‖T.c x‖^2 + (‖T.b x‖^2+1/2*‖T.c x‖^2) = 1 := by linarith
  have v : 1/3 ≤ ‖T.a x‖^2+1/2*‖T.c x‖^2+((‖T.b x‖^2+0)-(0+1/2*‖T.c x‖^2))/3 := by
    linarith [sq_nonneg ‖T.a x‖]
  unfold support line
  have m := mul_le_mul_of_nonneg_left v (show 0 ≤ 2*t/3^n * Record.root a b by unfold Record.root;positivity)
  rw [pow_succ]
  field_simp at m ⊢
  nlinarith only [m,congrArg (fun z => t^2*(a+b)*3^n*z) u]

theorem Tree.lower {r : ℝ} {n : ℕ} {f : Bool → Bit → ℝ} (h : Tree r n f)
    (hr : r ∈ Icc (0:ℝ) (1/2)) : Bound r n f := by
  induction h with
  | guess g =>
    intro x hx a b t ha hb _
    simpa only [budget,Nat.zero_sub,pow_zero,one_mul] using stop g x hx a b t ha hb
  | @step Ω G _ _ _ n μ T A B f S good child finite ih =>
    intro x hx a b t ha hb ht
    have g := integrate_line n t a b (budget r (n+1)) (A.mass (left T x))
      (B.mass (first T x)) (B.mass (second T x)) (B.mass (right T true x))
      (B.mass (right T false x)) (finite true x) (finite false x)
    simp only [A.total,B.total] at g
    apply le_trans (mul_le_mul_of_nonneg_left (detector T x hx n a b t ht)
      (show 0 ≤ budget r (n+1) from pow_nonneg (by linarith [hr.1]) _))
    apply g
    filter_upwards [good] with w hw
    simp only [term,plus,minus,map_add,map_sub]
    exact local_bound (child w hw) hr (ih w hw) a b t ha hb ht _ _ _

theorem Tree.floor {r : ℝ} {n : ℕ} {f : Bool → Bit → ℝ} (h : Tree r n f)
    (hr : r ∈ Icc (0:ℝ) (1/2)) (x : Bit) (hx : ‖x‖=1) :
    (2*r)^(n-1)*((1:ℝ)/9^n/4) ≤ (f true x + f false x)/2 := by
  have y := h.lower hr x hx 1 1 (1/(2*3^n)) zero_le_one zero_le_one (by positivity)
  have v : support n (1/(2*3^n)) 1 1 = 1/9^n/2 := by
    simp only [support,Record.root,Real.sqrt_one,mul_one]
    rw [show (9:ℝ)^n = (3^n:ℝ)^2 by rw [← pow_mul,mul_comm,pow_mul];norm_num]
    field_simp;ring
  rw [v,budget] at y;linarith only [y]

end Quantum.Spin.Phase.Measured

end
