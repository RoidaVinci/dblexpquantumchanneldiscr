import Quantum.Spin.TwoCalls.Benchmarks
import Quantum.Spin.TwoCalls.Preparation

/-! # The fully dephased branch and the exponential floor -/

noncomputable section
open Real Set Finset Quantum.Individual
open scoped InnerProductSpace
namespace Quantum.Spin.Phase
variable {I G : Type} [Fintype I] [NormedAddCommGroup G] [InnerProductSpace ℂ G]

def ket (j : Bool) : Bit := if j then both 1 0 else both 0 1
def coeff (j : Bool) : Bit →ₗ[ℂ] ℂ where
  toFun x := if j then x.fst else x.snd
  map_add' := by cases j <;> intros <;> rfl
  map_smul' := by cases j <;> intros <;> rfl

lemma ket_norm (j : Bool) : ‖ket j‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  cases j <;> simp [ket]

def refine (M : Channel I G Bit) : Channel (I × Bool) G ℂ where
  A k := (coeff k.2).comp (M.A k.1)
  total x := by
    rw [Fintype.sum_prod_type,← M.total x]
    apply sum_congr rfl
    intro i _
    rw [Fintype.sum_bool,WithLp.prod_norm_sq_eq_of_L2];rfl

def flip (x : Bit) := both x.fst (-x.snd)
def noise (r : ℝ) (f : Bit → ℝ) (x : Bit) := (1-r)*f x + r*f (flip x)
def classical (f : Bit → ℝ) (x : Bit) := ∑ j, ‖coeff j x‖^2*f (ket j)

def Quadratic (f : Bit → ℝ) := (∀ x, 0 ≤ f x) ∧ (∀ c : ℂ, ∀ x, f (c • x) = ‖c‖^2 * f x) ∧
  ∀ x y, f (x+y) + f (x-y) = 2*f x + 2*f y

lemma decomposition {f : Bit → ℝ} (h : Quadratic f) (r : ℝ) (x : Bit) :
    noise r f x = (1-2*r)*f x + 2*r*classical f x := by
  have a : x.fst • ket true + x.snd • ket false = x := by
    apply WithLp.ofLp_injective 2; simp [ket,both];rfl
  have b : x.fst • ket true - x.snd • ket false = flip x := by
    apply WithLp.ofLp_injective 2; simp [ket,both,flip]
  have q := h.2.2 (x.fst • ket true) (x.snd • ket false)
  rw [a,b,h.2.1,h.2.1] at q
  rw [noise,classical,Fintype.sum_bool]
  change _ = (1-2*r)*f x + 2*r*(‖x.fst‖^2*f (ket true) + ‖x.snd‖^2*f (ket false))
  linear_combination r*q

def input (T : Prep Bit G) (p : Bool) (x : Bit) := both (T.b x) (sgn p (amp balanced.t (T.c x)))
def run (T : Prep Bit G) (A B : Channel I (Double G) Bit) (p : Bool) (f : I → Bit → ℝ) (x : Bit) :=
  ∑ i, (f i (A.A i (T.A balanced x)) + f i (B.A i (input T p x)))

def prob (T : Prep Bit G) (A B : Channel I (Double G) Bit) (p : Bool) (x : Bit) (k : I × Bool) :=
  ‖(refine A).A k (T.A balanced x)‖^2 + ‖(refine B).A k (input T p x)‖^2

theorem law (T : Prep Bit G) (A B : Channel I (Double G) Bit) (x : Bit) (hx : ‖x‖=1) :
    Record.Law _ (prob T A B true x) (prob T A B false x) := by
  let u := both (T.b x) 0
  let v := both 0 (amp balanced.t (T.c x))
  have a : input T true x = u+v := by apply WithLp.ofLp_injective 2;simp [input,u,v,both,sgn]
  have b : input T false x = u-v := by apply WithLp.ofLp_injective 2;simp [input,u,v,both,sgn]
  unfold prob
  rw [a,b]
  apply Record.measurement (refine B) u v _ (fun k => sq_nonneg _)
  · rw [(refine A).total,Prep.A_sq]
    have g := T.mass x
    rw [hx,one_pow] at g
    simp only [u,v,both_norm,norm_zero,zero_pow (by decide : 2 ≠ 0),balanced,amp_sq (by norm_num : 0 ≤ (1:ℝ)/2)]
    linarith only [g]
  · rw [(refine A).total,Prep.A_sq]
    simp only [v,both_norm,norm_zero,zero_pow (by decide : 2 ≠ 0),balanced,amp_sq (by norm_num : 0 ≤ (1:ℝ)/2)]
    linarith only [sq_nonneg ‖T.a x‖]
  · simp [u,v,both]

lemma Quadratic.mix {f : Bit → ℝ} {r : ℝ} (q : Quadratic f) (hr : r ∈ Set.Icc (0:ℝ) (1/2)) :
    Quadratic (noise r f) := by
  have a (x y : Bit) : flip (x+y) = flip x + flip y := by
    apply WithLp.ofLp_injective 2;simp [flip,both,add_comm]
  have b (x y : Bit) : flip (x-y) = flip x - flip y := by
    apply WithLp.ofLp_injective 2;simp [flip,both,sub_eq_add_neg,add_comm]
  have c (z : ℂ) (x : Bit) : flip (z • x) = z • flip x := by
    apply WithLp.ofLp_injective 2;simp [flip,both]
  refine ⟨fun x => add_nonneg (mul_nonneg (by linarith [hr.2]) (q.1 _)) (mul_nonneg hr.1 (q.1 _)),?_,?_⟩
  · intro z x;rw [noise,noise,c,q.2.1,q.2.1];ring
  · intro x y
    simp only [noise,a,b]
    linear_combination (1-r)*q.2.2 x y + r*q.2.2 (flip x) (flip y)

lemma run_quad (T : Prep Bit G) (A B : Channel I (Double G) Bit) (p : Bool) (f : I → Bit → ℝ)
    (q : ∀ i, Quadratic (f i)) : Quadratic (run T A B p f) := by
  let L : Bit →ₗ[ℂ] Double G := {
    toFun := T.A balanced
    map_add' := by intros; apply WithLp.ofLp_injective 2;simp [Prep.A,both,amp,smul_add]
    map_smul' := by intro z x; apply WithLp.ofLp_injective 2;simp [Prep.A,both,amp,smul_comm (↑(√balanced.r):ℂ) z] }
  let R : Bit →ₗ[ℂ] Double G := {
    toFun := input T p
    map_add' := by intros; apply WithLp.ofLp_injective 2; cases p <;> simp [input,both,amp,sgn,smul_add,add_comm]
    map_smul' := by intro z x; apply WithLp.ofLp_injective 2; cases p <;> simp [input,both,amp,sgn,smul_comm (↑(√balanced.t):ℂ) z] }
  change Quadratic (fun x => ∑ i, (f i (A.A i (L x))+f i (B.A i (R x))))
  refine ⟨fun x => sum_nonneg (fun i _ => add_nonneg ((q i).1 _) ((q i).1 _)),?_,?_⟩
  · intro z x
    simp only [map_smul,mul_sum]
    apply sum_congr rfl; intro i _;rw [(q i).2.1,(q i).2.1,mul_add]
  · intro x y
    simp only [map_add,map_sub,mul_sum,← sum_add_distrib]
    apply sum_congr rfl; intro i _
    linear_combination (q i).2.2 (A.A i (L x)) (A.A i (L y)) + (q i).2.2 (B.A i (R x)) (B.A i (R y))

def loss (guess p : Bool) (x : Bit) := if guess=p then (0:ℝ) else ‖x‖^2
lemma loss_quad (g p : Bool) : Quadratic (loss g p) := by
  by_cases h : g=p
  · simp [Quadratic,loss,h]
  · refine ⟨fun x => by simp [loss,h],fun c x => by simp [loss,h,norm_smul,mul_pow],?_⟩
    intro x y;simp only [loss,if_neg h,@norm_add_sq ℂ,@norm_sub_sq ℂ];ring

/-- One call per node. An arbitrary instrument transfers a single qubit
and a classical outcome i. Zero Kraus maps allow disjoint letter records. -/
inductive Test (r : ℝ) : ℕ → (Bool → Bit → ℝ) → Prop
  | last {I G : Type} [Fintype I] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
      (T : Prep Bit G) (A B : Channel I (Double G) Bit) (g : I → Bool) :
      Test r 1 (fun p => run T A B p (fun i => loss (g i) p))
  | step {I G : Type} [Fintype I] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
      {n : ℕ} (T : Prep Bit G) (A B : Channel I (Double G) Bit) {f : I → Bool → Bit → ℝ}
      (child : ∀ i, Test r (n+1) (f i)) :
      Test r (n+2) (fun p => run T A B p (fun i => noise r (f i p)))

variable {r : ℝ} {n : ℕ} {f : Bool → Bit → ℝ}
lemma Test.quad (t : Test r n f) (hr : r ∈ Set.Icc (0:ℝ) (1/2)) (p : Bool) : Quadratic (f p) := by
  induction t with
  | last T A B g => exact run_quad T A B p _ (fun i => loss_quad _ _)
  | step T A B _ ih => exact run_quad T A B p _ (fun i => (ih i).mix hr)

lemma classical_sum (T : Prep Bit G) (A B : Channel I (Double G) Bit) (p : Bool)
    (f : I → Bit → ℝ) (x : Bit) :
    run T A B p (fun i => classical (f i)) x =
      ∑ k : I × Bool, prob T A B p x k * f k.1 (ket k.2) := by
  rw [run,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp only [classical,prob,refine,LinearMap.comp_apply,add_mul,sum_add_distrib]

lemma noise_bound (T : Prep Bit G) (A B : Channel I (Double G) Bit) (p : Bool)
    (f : I → Bit → ℝ) (x : Bit) (hr : r ∈ Set.Icc (0:ℝ) (1/2)) (q : ∀ i, Quadratic (f i)) :
    2*r * (∑ k : I × Bool, prob T A B p x k * f k.1 (ket k.2)) ≤
      run T A B p (fun i => noise r (f i)) x := by
  rw [← classical_sum,run,run,mul_sum]
  apply sum_le_sum
  intro i _
  rw [decomposition (q i),decomposition (q i),mul_add]
  have h : 0 ≤ 1-2*r := by linarith [hr.2]
  exact add_le_add (le_add_of_nonneg_left (mul_nonneg h ((q i).1 _)))
    (le_add_of_nonneg_left (mul_nonneg h ((q i).1 _)))

lemma last_sum (T : Prep Bit G) (A B : Channel I (Double G) Bit) (p : Bool)
    (g : I → Bool) (x : Bit) : run T A B p (fun i => loss (g i) p) x =
    ∑ k : I × Bool, (if g k.1 = p then 0 else prob T A B p x k) := by
  rw [run,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  by_cases h : g i = p
  · simp [loss,h]
  · simp only [loss,if_neg h,Fintype.sum_bool,prob,refine,LinearMap.comp_apply]
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2 (B.A i _)]
    simp only [coeff,LinearMap.coe_mk,AddHom.coe_mk,if_true,Bool.false_eq_true,if_false]
    ring

theorem Test.branch (t : Test r n f) (hr : r ∈ Set.Icc (0:ℝ) (1/2))
    (x : Bit) (hx : ‖x‖=1) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ e, Record.Tree min n a b e ∧ (2*r)^(n-1)*e ≤ a*f true x + b*f false x := by
  induction t generalizing x a b with
  | @last I G _ _ _ T A B g =>
    let u := prob T A B true x
    let v := prob T A B false x
    let e (k : I × Bool) := a*(if g k.1 = true then 0 else u k)+b*(if g k.1 = false then 0 else v k)
    have h := law T A B x hx
    refine ⟨∑ k, e k,.ask ha hb h (fun k => .done (mul_nonneg ha (h.hu k)) (mul_nonneg hb (h.hv k)) ?_),?_⟩
    · unfold e u v
      cases g k.1 <;> simp
    · dsimp only
      rw [last_sum,last_sum,show (1:ℕ)-1=0 by rfl,pow_zero,one_mul,mul_sum,mul_sum,← sum_add_distrib]
  | @step I G _ _ _ n T A B f child ih =>
    let u := prob T A B true x
    let v := prob T A B false x
    have h := law T A B x hx
    choose e tr low using fun k : I × Bool => ih k.1 (ket k.2) (ket_norm k.2) (a*u k) (b*v k)
      (mul_nonneg ha (h.hu k)) (mul_nonneg hb (h.hv k))
    refine ⟨∑ k, e k,.ask ha hb h tr,?_⟩
    have pa := noise_bound T A B true (fun i => f i true) x hr (fun i => (child i).quad hr true)
    have pb := noise_bound T A B false (fun i => f i false) x hr (fun i => (child i).quad hr false)
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left pa ha) (mul_le_mul_of_nonneg_left pb hb))
    simp only [show n+2-1=n+1 by omega,pow_succ',mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro k _
    have z := mul_le_mul_of_nonneg_left (low k) (show 0 ≤ 2*r by linarith [hr.1])
    simp only [u,v,Nat.add_sub_cancel] at z
    linarith only [z]

theorem Test.floor (t : Test r n f) (hr : r ∈ Set.Icc (0:ℝ) (1/2))
    (x : Bit) (hx : ‖x‖=1) : (2*r)^(n-1)*((1:ℝ)/9^n/4) ≤ (f true x+f false x)/2 := by
  obtain ⟨e,tr,h⟩ := t.branch hr x hx 1 1 zero_le_one zero_le_one
  exact Record.dephasing_branch hr.1 tr (by linarith only [h])

end Quantum.Spin.Phase
