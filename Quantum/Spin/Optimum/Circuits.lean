import Quantum.Spin.Optimum.Recursion
import Quantum.Foundations.Gram

/-! # From a circuit to a lower bound on its error -/

/-! ## Bound -/

noncomputable section
open Real Set
namespace Quantum.Spin
variable {D : Optics} {n : ℕ} {s k a b : ℝ}

lemma Line.ordered {x y : ℝ} (h : Line D n s k) (g : Line D n x y) (le : s ≤ x) :
    x-s ≤ y-k := by
  induction h generalizing x y with
  | @leaf s hs =>
    cases g with
    | leaf hx => exact (Quantum.Spin.leaf D).inc _ _ hs.1 le hx.2
  | @step n s a b k A B eq ih jh =>
    cases g with
    | @step _ _ u v _ U V ee =>
      have h := jh V le
      have i : x-s ≤ u-a := by
        apply le_of_mul_le_mul_left _ D.hr
        rw [mul_sub D.r u,ee,eq]
        nlinarith only [mul_le_mul_of_nonneg_left h D.ht.le,
          mul_nonneg D.ht.le (sub_nonneg.mpr le),congrArg (fun z => z*(x-s)) D.total]
      exact i.trans (ih U (sub_nonneg.mp ((sub_nonneg.mpr le).trans i)))

lemma Line.excess (A : Line D n a k) (B : Line D n s b) (eq : D.r*a = s+D.t*b) :
    2*D.t/D.r*s ≤ a-s ∧ 2*D.t/D.r*s ≤ k-b ∧ 2*D.t/D.r*s ≤ D.t*(k+s) := by
  obtain ⟨hs,hb⟩ := B.nonneg
  have ht := D.ht
  have hr := D.hr
  have low : 2*D.t/D.r*s ≤ a-s := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hr]
    nlinarith only [eq,mul_le_mul_of_nonneg_left hb ht.le,congrArg (fun u => u*s) D.total]
  have sa := sub_nonneg.mp (le_trans (by positivity) low)
  refine ⟨low,low.trans (B.ordered A sa),?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hr]
  have l : 2*s ≤ (k+s)*D.r := by
    nlinarith only [eq,mul_le_mul_of_nonneg_left hb ht.le,congrArg (fun u => u*s) D.total,
      mul_le_mul_of_nonneg_left A.nonneg.2 hr.le]
  nlinarith only [mul_le_mul_of_nonneg_left l ht.le]

/-- Relaxed Gram tree. The last index accumulates the squared component in
the wrong sign sector, with the half-sum/half-difference normalization. -/
inductive Run (D : Optics) : ℕ → ℝ → ℝ → ℝ → ℝ → Prop
  | leaf {p m e : ℝ} (hp : 0 ≤ p) (hm : 0 ≤ m) (h : (√p-√m)^2 ≤ e) : Run D 0 p m e 0
  | step {n : ℕ} {c b a u v w x y i j : ℝ}
      (hc : 0 ≤ c) (hb : 0 ≤ b) (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
      (A : Run D n (D.r*c+a) (D.r*u+w) x i)
      (B : Run D n (b+D.t*u) (v+D.t*c) y j) :
      Run D (n+1) (c+b+a) (u+v+w) (x+y) (a+v+u+i+j)
  | add {n : ℕ} {p m x i q l y j : ℝ} (A : Run D n p m x i) (B : Run D n q l y j) :
      Run D n (p+q) (m+l) (x+y) (i+j)

variable {p m e u : ℝ}

lemma Run.nonneg (h : Run D n p m e u) : 0 ≤ u := by
  induction h with
  | leaf => exact le_rfl
  | step => positivity
  | add => positivity

lemma tangent {p m s : ℝ} (hp : 0 ≤ p) (hm : 0 ≤ m) (hs : s ∈ Ico (0:ℝ) 1) :
    s*p - s/(1-s)*m ≤ (√p-√m)^2 := by
  have hd := sub_pos.mpr hs.2
  rw [div_mul_eq_mul_div,sub_le_iff_le_add',← sub_le_iff_le_add,le_div_iff₀ hd]
  nlinarith only [sq_nonneg ((1-s)*√p-√m),
    congrArg (fun z => (1-s)*z) (Real.sq_sqrt hp),
    congrArg (fun z => (1-s)*z) (Real.sq_sqrt hm),
    congrArg (fun z => (1-s)*s*z) (Real.sq_sqrt hp),Real.sq_sqrt hm]

theorem Run.bound (h : Run D n p m e u) (L : Line D n s k) :
    s*p-k*m + (2*D.t/D.r*s)*u ≤ e := by
  induction h generalizing s k with
  | leaf hp hm he =>
    cases L with
    | leaf hs => simpa using (tangent hp hm hs).trans he
  | @step n c b a u v w x y i j hc hb ha hu hv hw A B ih jh =>
    cases L with
    | @step _ _ z d _ U V eq =>
      obtain ⟨l,r,t⟩ := Line.excess U V eq
      have sz := sub_nonneg.mp ((show 0 ≤ 2*D.t/D.r*s from
        mul_nonneg (div_nonneg (by linarith [D.ht]) D.hr.le) V.nonneg.1).trans l)
      have mon := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sz
        (div_nonneg (by linarith [D.ht]) D.hr.le : 0 ≤ 2*D.t/D.r)) A.nonneg
      linarith only [ih U,jh V,mul_le_mul_of_nonneg_right l ha,
        mul_le_mul_of_nonneg_right r hv,mul_le_mul_of_nonneg_right t hu,mon,
        congrArg (fun t => t*c) eq,congrArg (fun t => t*k*u) D.total]
  | add _ _ ih jh => linarith only [ih L,jh L]

lemma Play.run (h : Play D n p m e) : Run D n p m e 0 := by
  induction h with
  | read hp hm => exact .leaf hp hm le_rfl
  | @step n p m c b x y hc hb hm eq A B ih jh =>
    subst p
    simpa only [mul_zero,zero_add,add_zero] using
      (Run.step (D:=D) hc hb le_rfl le_rfl le_rfl hm
        (by simpa using ih : Run D n (D.r*c+0) (D.r*0+m) x 0)
        (by simpa using jh : Run D n (b+D.t*0) (0+D.t*c) y 0))

/-- Taking the limit of the supporting lines requires no limit of strategies. -/
theorem Run.penalty (h : Run D n 1 0 e u) :
    (sheet D n).q * (1+2*D.t/D.r*u) ≤ e := by
  let F := sheet D n
  let f := fun s : ℝ => s * (1+2*D.t/D.r*u)
  have hf : Continuous f := by unfold f; fun_prop
  have sub : Ico 0 F.q ⊆ {s | f s ≤ e} := by
    intro x hx
    change x * (1+2*D.t/D.r*u) ≤ e
    linarith only [h.bound (F.cert _ hx)]
  have hc := closure_minimal sub (isClosed_le hf continuous_const)
  rw [closure_Ico F.pos.ne] at hc
  exact hc (right_mem_Icc.mpr F.pos.le)

theorem exact_optimum (D : Optics) (n : ℕ) :
    IsLeast {e | ∃ u, Run D n 1 0 e u} (sheet D n).q ∧ Play D n 1 0 (sheet D n).q := by
  have p := optimalPolicy D n
  refine ⟨⟨⟨0,p.run⟩,?_⟩,p⟩
  rintro e ⟨u,h⟩
  exact (le_mul_of_one_le_right (sheet D n).pos.le
    (le_add_of_nonneg_right (mul_nonneg (div_nonneg (by linarith [D.ht]) D.hr.le) h.nonneg))).trans h.penalty

end Quantum.Spin

end

/-! ## Circuit -/

noncomputable section
open Real Set Finset
open scoped InnerProductSpace
namespace Quantum.Spin

variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] {D : Optics} {n : ℕ}

/-- The three reference amplitudes after preparing the next probe.
The reference may retain the entire past, including a purification. -/
structure Prep (H G : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] where
  c : H →ₗ[ℂ] G
  b : H →ₗ[ℂ] G
  a : H →ₗ[ℂ] G
  mass : ∀ x, ‖c x‖^2 + ‖b x‖^2 + ‖a x‖^2 = ‖x‖^2

def amp (r : ℝ) (x : H) := (↑(√r):ℂ) • x

lemma amp_sq {r : ℝ} (hr : 0 ≤ r) (x : H) : ‖amp r x‖^2 = r*‖x‖^2 := by
  simp [amp,norm_smul,mul_pow,sq_abs,Real.sq_sqrt hr]

namespace Prep
variable (T : Prep H G) (D : Optics)
def A (x : H) := both (amp D.r (T.c x)) (T.a x)
def B (x y : H) := both (T.b x) (amp D.t (T.c y))
def loss (x y : H) := ‖T.a x‖^2+‖T.b y‖^2+‖T.c y‖^2
lemma A_sq (x : H) : ‖T.A D x‖^2 = D.r*‖T.c x‖^2+‖T.a x‖^2 := by
  rw [A,both_norm,amp_sq D.hr.le]
lemma B_sq (x y : H) : ‖T.B D x y‖^2 = ‖T.b x‖^2+D.t*‖T.c y‖^2 := by
  rw [B,both_norm,amp_sq D.ht.le]
lemma conserve (x y : H) :
    (‖T.A D x‖^2+‖T.A D y‖^2)+(‖T.B D x y‖^2+‖T.B D y x‖^2) = ‖x‖^2+‖y‖^2 := by
  rw [A_sq,A_sq,B_sq,B_sq]
  linarith only [T.mass x,T.mass y,congrArg (fun u => u*(‖T.c x‖^2+‖T.c y‖^2)) D.total]
end Prep

/-- A purified tester. At a letter, controls are arbitrary linear isometries
on the joint state. Distinct letters have independent continuations. -/
inductive Circuit (D : Optics) : (H : Type) → [NormedAddCommGroup H] →
    [InnerProductSpace ℂ H] → ℕ → Type 1 where
  | read {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] (M : H →ₗᵢ[ℂ] Double G) : Circuit D H 0
  | call {n : ℕ} {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] (T : Prep H G)
      (L R : Circuit D (Double G) n) : Circuit D H (n+1)

def readError (M : H →ₗᵢ[ℂ] Double G) (x y : H) :=
  ‖(M (x+y)).snd‖^2+‖(M (x-y)).fst‖^2

lemma read_lower (M : H →ₗᵢ[ℂ] Double G) (x y : H) :
    (√(‖x‖^2)-√(‖y‖^2))^2 ≤ readError M x y := by
  let w := both (M y).fst (-(M y).snd)
  have hw : ‖w‖ = ‖y‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [show w = _ from rfl,both_norm,norm_neg,← WithLp.prod_norm_sq_eq_of_L2 (M y),M.norm_map]
  have he : readError M x y = ‖M x - w‖^2 := by
    rw [readError,map_add,map_sub,WithLp.prod_norm_sq_eq_of_L2 (M x - w)]
    change ‖(M x).snd+(M y).snd‖^2+‖(M x).fst-(M y).fst‖^2 =
      ‖(M x).fst-(M y).fst‖^2+‖(M x).snd- -(M y).snd‖^2
    rw [sub_neg_eq_add,add_comm]
  rw [he,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _),← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  simpa only [M.norm_map,hw] using abs_norm_sub_norm_le (M x) w

namespace Circuit

def error : {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] →
    {n : ℕ} → Circuit D H n → H → H → ℝ
  | _,_,_,_,@Circuit.read _ _ _ _ _ _ _ M,x,y => readError M x y
  | _,_,_,_,@Circuit.call _ _ _ _ _ _ _ _ T L R,x,y => L.error (T.A D x) (T.A D y) + R.error (T.B D x y) (T.B D y x)

def defect : {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] →
    {n : ℕ} → Circuit D H n → H → H → ℕ → ℝ
  | _,_,_,_,@Circuit.read _ _ _ _ _ _ _ _,_,_,_ => 0
  | _,_,_,_,@Circuit.call _ _ _ _ _ _ _ _ T _ _,x,y,0 => T.loss x y
  | _,_,_,_,@Circuit.call _ _ _ _ _ _ _ _ T L R,x,y,i+1 => L.defect (T.A D x) (T.A D y) i + R.defect (T.B D x y) (T.B D y x) i

lemma pos (C : Circuit D H n) (x y : H) (i : ℕ) : 0 ≤ C.defect x y i := by
  induction C generalizing i with
  | read M => exact le_rfl
  | call T L R ih jh =>
    cases i with
    | zero => simp only [defect,Prep.loss]; positivity
    | succ j => exact add_nonneg (ih _ _ _) (jh _ _ _)

theorem gram (C : Circuit D H n) (x y : H) :
    Run D n (‖x‖^2) (‖y‖^2) (C.error x y) (∑ i ∈ range n, C.defect x y i) := by
  induction C with
  | read M =>
    rw [sum_range_zero]
    exact .leaf (sq_nonneg _) (sq_nonneg _) (read_lower M _ _)
  | call T L R ih jh =>
    have a := ih (T.A D x) (T.A D y)
    have b := jh (T.B D x y) (T.B D y x)
    rw [T.A_sq,T.A_sq] at a
    rw [T.B_sq,T.B_sq] at b
    have h := Run.step (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
      (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) a b
    rw [T.mass x,T.mass y] at h
    rw [sum_range_succ']
    simp only [error,defect,sum_add_distrib,Prep.loss]
    convert h using 1
    ring

def optimum (D : Optics) (n : ℕ) := (sheet D n).q/2

theorem defect_bound (C : Circuit D H n) (x : H) (hx : ‖x‖ = 1) :
    optimum D n * (1 + 2*D.t/D.r*(∑ i ∈ range n, C.defect x 0 i)) ≤ C.error x 0 / 2 := by
  have h := C.gram x 0
  rw [hx,one_pow,norm_zero,zero_pow (by decide : 2 ≠ 0)] at h
  unfold optimum
  linarith only [h.penalty]

theorem optimal_zero (C : Circuit D H n) (x : H) (hx : ‖x‖ = 1)
    (he : C.error x 0 / 2 = optimum D n) {i : ℕ} (hi : i < n) : C.defect x 0 i = 0 := by
  have h := C.defect_bound x hx
  rw [he] at h
  have ht := D.ht
  have hr := D.hr
  have hq : 0 < optimum D n := half_pos (sheet D n).pos
  have h1 := le_of_mul_le_mul_left (h.trans_eq (mul_one _).symm) hq
  have h2 := nonpos_of_mul_nonpos_right (by linarith only [h1] :
    2*D.t/D.r*(∑ i ∈ range n, C.defect x 0 i) ≤ 0) (by positivity : 0 < 2*D.t/D.r)
  exact le_antisymm ((single_le_sum (f:=C.defect x 0) (fun i _ => C.pos _ _ i)
    (mem_range.mpr hi)).trans h2) (C.pos _ _ _)

end Circuit
end Quantum.Spin

end
