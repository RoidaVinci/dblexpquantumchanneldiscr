import Quantum.Spin.Batches.Schedules

/-! # The word basis and the tensor constraints -/

/-! ## Words -/

noncomputable section
open Real Finset
namespace Quantum.Spin.Batch.Tensor

inductive Letter | c | b | a deriving DecidableEq
instance : Fintype Letter := ⟨{.c,.b,.a}, by intro x;cases x <;> simp⟩
abbrev Word (b : ℕ) := Fin b → Letter
abbrev Result (b : ℕ) := Fin b → Bool
variable {b : ℕ}

def weight : Letter → Bool → ℝ
  | .c, _ => 1/2
  | .b, l => if l then 0 else 1
  | .a, l => if l then 1 else 0
def sign : Letter → Bool → ℝ
  | .c, false => -1
  | _, _ => 1
def mass (w : Word b) (j : Result b) := ∏ i, weight (w i) (j i)
def phase (w : Word b) (j : Result b) := ∏ i, sign (w i) (j i)
def count (u : Letter) (w : Word b) := #{i | w i = u}
def agreements (j : Result b) := #{i | j i = true}

lemma pos (w : Word b) (j : Result b) : 0 ≤ mass w j := by
  apply prod_nonneg;intro i _;cases w i <;> cases j i <;> norm_num [weight]
lemma two_signs (w : Word b) (j : Result b) : phase w j = 1 ∨ phase w j = -1 := by
  apply sq_eq_one_iff.mp
  rw [phase,← prod_pow]
  exact prod_eq_one (fun i _ => by cases w i <;> cases j i <;> norm_num [sign])

lemma count_bound (w : Word b) : count .c w + count .a w ≤ b := by
  have h : Disjoint (univ.filter fun i => w i = .c) (univ.filter fun i => w i = .a) := by
    rw [disjoint_left];simp;intros;grind
  rw [count,count,← card_union_of_disjoint h]
  simpa using card_le_univ ((univ.filter fun i => w i = .c) ∪ (univ.filter fun i => w i = .a))

lemma prod_form (f : Letter → ℝ) (hf : f .b = 1) (w : Word b) :
    (∏ i, f (w i)) = (f .c)^count .c w * (f .a)^count .a w := by
  have g (i : Fin b) : f (w i) = (if w i = .c then f .c else 1) * (if w i = .a then f .a else 1) := by
    cases w i <;> simp [hf]
  simp_rw [g]
  rw [prod_mul_distrib]
  simp [prod_ite,count]

lemma generate (f : Letter → Bool → ℝ) (w : Word b) (n : ℕ) :
    (∑ j : Result b, t n ^ agreements j * (∏ i, f (w i) (j i))) =
      ∏ i, (t n*f (w i) true + f (w i) false) := by
  let g := fun (i : Fin b) (l : Bool) => (if l then t n else 1)*f (w i) l
  have a := Fintype.prod_sum g
  simp only [g,Fintype.sum_bool,if_true,Bool.false_eq_true,if_false,one_mul] at a
  rw [a]
  apply sum_congr rfl;intro j _
  rw [prod_mul_distrib]
  simp [prod_ite,agreements]

theorem mass_column (w : Word b) (n : ℕ) :
    (∑ j : Result b, t n ^ agreements j * mass w j) = total (count .c w) (count .a w) n := by
  unfold mass
  rw [generate,prod_form (fun l => t n*weight l true + weight l false) (by simp [weight])]
  simp only [weight,total,if_true,Bool.false_eq_true,if_false,mul_one,add_zero]
  rw [show t n * (1/2) + 1/2 = 2+(n:ℝ) by unfold t;ring]

theorem signed_column (w : Word b) (n : ℕ) :
    (∑ j : Result b, t n ^ agreements j * (mass w j*phase w j)) = val (count .c w) (count .a w) n := by
  let f := fun l j => weight l j * sign l j
  have h (j : Result b) : mass w j * phase w j = ∏ i, f (w i) (j i) := by
    simp [mass,phase,f,prod_mul_distrib]
  simp_rw [h]
  rw [generate,prod_form (fun l => t n*f l true + f l false) (by simp [f,weight,sign])]
  simp only [f,weight,sign,val,if_true,Bool.false_eq_true,if_false,mul_one,add_zero]
  rw [show t n * (1/2) + 1/2*(-1) = 1+(n:ℝ) by unfold t;ring]

end Quantum.Spin.Batch.Tensor

end

/-! ## Tensor -/

noncomputable section
open Real Finset
namespace Quantum.Spin.Batch.Tensor
variable {b : ℕ} {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- At a fixed string of letters the surviving input words have orthogonal
output tags. The minus setting changes only a word-dependent sign. -/
def plus (w : Word b) (j : Result b) (x y : G) := amp (mass w j) (x+y)
def minus (w : Word b) (j : Result b) (x y : G) := (phase w j : ℂ) • amp (mass w j) (x-y)
def even (w : Word b) (j : Result b) (x y : G) :=
  ‖(1/2:ℂ) • (plus w j x y + minus w j x y)‖^2
def odd (w : Word b) (j : Result b) (x y : G) :=
  ‖(1/2:ℂ) • (plus w j x y - minus w j x y)‖^2

lemma split (w : Word b) (j : Result b) (x y : G) :
    even w j x y + odd w j x y = mass w j*(‖x‖^2+‖y‖^2) ∧
    even w j x y - odd w j x y = mass w j*phase w j*(‖x‖^2-‖y‖^2) := by
  have a : (1/2:ℂ) • (amp (mass w j) (x+y) + amp (mass w j) (x-y)) = amp (mass w j) x := by
    rw [amp,amp,← smul_add,show x+y+(x-y)=x+x by abel,← two_smul ℂ,smul_comm _ (2:ℂ),smul_smul]
    norm_num [amp]
  have d : (1/2:ℂ) • (amp (mass w j) (x+y) - amp (mass w j) (x-y)) = amp (mass w j) y := by
    rw [amp,amp,← smul_sub,show x+y-(x-y)=y+y by abel,← two_smul ℂ,smul_comm _ (2:ℂ),smul_smul]
    norm_num [amp]
  rcases two_signs w j with h|h <;>
    simp only [even,odd,plus,minus,h,Complex.ofReal_one,Complex.ofReal_neg,neg_smul,one_smul,
      ← sub_eq_add_neg,sub_neg_eq_add,a,d,amp_sq (pos w j)] <;> constructor <;> ring

def P (x y : Word b → G) (j : Result b) := ∑ w, even w j (x w) (y w)
def M (x y : Word b → G) (j : Result b) := ∑ w, odd w j (x w) (y w)

theorem block (x y : Word b → G) :
    Block b (count .c) (count .a) agreements (fun w => ‖x w‖^2) (fun w => ‖y w‖^2) (P x y) (M x y) := by
  refine ⟨count_bound,fun j => by simpa [agreements] using card_le_univ (univ.filter fun i => j i = true),
    fun _ => sq_nonneg _,fun _ => sq_nonneg _,?_,?_⟩
  · intro n
    simp only [P,M,← sum_sub_distrib,(split _ _ _ _).2,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl;intro w _
    rw [← signed_column,Finset.sum_mul]
    apply sum_congr rfl;intros;ring
  · intro n
    simp only [P,M,← sum_add_distrib,(split _ _ _ _).1,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl;intro w _
    rw [← mass_column,Finset.sum_mul]
    apply sum_congr rfl;intros;ring

theorem lower (x y : Word b → G) (D : Price) (e : Result b → ℝ) (pos : ∀ j, 0 ≤ e j)
    (child : ∀ j, P x y j - D.w*M x y j ≤ D.w*e j) :
    (∑ w, ‖x w‖^2) - (D.add b).w*(∑ w, ‖y w‖^2) ≤ (D.add b).w*∑ j, e j :=
  (block x y).propagate D e pos child

end Quantum.Spin.Batch.Tensor

end
