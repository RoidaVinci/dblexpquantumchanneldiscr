import Quantum.Foundations.Common

noncomputable section
open Finset
namespace Quantum.Parallel

/-- Even Taylor coefficients of the reciprocal hyperbolic cosine. -/
def coeff : ℕ → ℝ
  | 0 => 1
  | n+1 => -∑ i ∈ range (n+1), coeff (n-i) / ((2*(i+1)).factorial:ℝ)
termination_by n => n
decreasing_by omega

def C (k : ℕ) := if k % 2 = 0 then (k.factorial:ℝ)*coeff (k/2) else 0

@[simp] lemma C_zero : C 0 = 1 := by simp [C,coeff]
@[simp] lemma C_even (k : ℕ) : C (2*k) = ((2*k).factorial:ℝ)*coeff k := by simp [C]
@[simp] lemma C_odd (k : ℕ) : C (2*k+1) = 0 := by simp [C]

lemma tail_bound (f : ℕ → ℝ) (n : ℕ) (h : ∀ i < n, 4*|f (i+1)| ≤ |f i|) :
    3*|∑ i ∈ range n, f (i+1)| ≤ |f 0|-|f n| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    linarith [ih (fun i hi => h i (by omega)),h n (by omega),
      abs_add_le (∑ i ∈ range n, f (i+1)) (f (n+1))]

lemma term_ratio {x y : ℝ} (h : |x| ≤ 3*|y|) (j : ℕ) (hj : 2 ≤ j) :
    4*|x/((j+2).factorial:ℝ)| ≤ |y/(j.factorial:ℝ)| := by
  have q : (12:ℝ) ≤ ((j:ℝ)+2)*(j+1) := by
    have : (2:ℝ) ≤ j := by exact_mod_cast hj
    nlinarith
  rw [abs_div,abs_div,Nat.abs_cast,Nat.abs_cast]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have d : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  field_simp
  linarith [mul_le_mul_of_nonneg_left q (abs_nonneg y)]

theorem coeff_step (n : ℕ) : |coeff n| ≤ 3*|coeff (n+1)| := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let f (i : ℕ) := coeff (n-i)/((2*(i+1)).factorial:ℝ)
    have ratio : ∀ i < n, 4*|f (i+1)| ≤ |f i| := by
      intro i hi
      have e := ih (n-(i+1)) (by omega)
      rw [show n-(i+1)+1 = n-i by omega] at e
      unfold f
      rw [show 2*(i+1+1) = 2*(i+1)+2 by omega]
      exact term_ratio e _ (by omega)
    have r := tail_bound f n ratio
    have u : coeff (n+1) = -((∑ i ∈ range n, f (i+1))+f 0) := by
      rw [coeff,sum_range_succ']
    have t : |f 0| = |coeff n|/2 := by norm_num [f,Nat.factorial,abs_div]
    have a := abs_add_le (-(∑ i ∈ range n, f (i+1))) ((∑ i ∈ range n, f (i+1))+f 0)
    rw [neg_add_cancel_left,abs_neg] at a
    rw [u,abs_neg]
    linarith only [a,r,t,abs_nonneg (f n)]

theorem coeff_growth (n : ℕ) : (1/3:ℝ)^n ≤ |coeff n| := by
  induction n with
  | zero => simp [coeff]
  | succ n h => rw [pow_succ];linarith [coeff_step n]

theorem C_growth {k : ℕ} (h : k % 2 = 0) : (k.factorial:ℝ)/3^k ≤ |C k| := by
  rw [C,if_pos h,abs_mul,Nat.abs_cast,div_eq_mul_one_div,← one_div_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.div_le_self k 2)).trans (coeff_growth _)

def binomial (n : ℕ) (f : ℕ → ℝ) := ∑ i ∈ range (n+1), (n.choose i:ℝ)*f i

lemma sum_even (n : ℕ) (f : ℕ → ℝ) (h : ∀ i, f (2*i+1) = 0) :
    ∑ i ∈ range (2*n), f i = ∑ i ∈ range n, f (2*i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,h,ih,add_zero,sum_range_succ]

lemma choose_fact {a b : ℕ} (h : a ≤ b) :
    (b.choose a:ℝ)*(a.factorial:ℝ) = (b.factorial:ℝ)/((b-a).factorial:ℝ) := by
  rw [eq_div_iff (by exact_mod_cast (Nat.factorial_pos (b-a)).ne')]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

theorem cancellation (n : ℕ) : binomial (2*(n+1)) C = 0 := by
  let k := 2*(n+1)
  let f (i : ℕ) := (k.choose i:ℝ)*C i
  have h : ∀ i, f (2*i+1) = 0 := by simp [f]
  have e : ∑ i ∈ range k, f i = (k.factorial:ℝ)*
      (∑ i ∈ range (n+1), coeff (n-i) / ((2*(i+1)).factorial:ℝ)) := by
    rw [sum_even (n+1) f h,← sum_range_reflect, mul_sum]
    apply sum_congr rfl
    intro i hi
    have r := mem_range.mp hi
    have p : 2*(n-i) ≤ k := by unfold k;omega
    have j : k-2*(n-i) = 2*(i+1) := by unfold k;omega
    unfold f
    rw [Nat.add_sub_cancel,C_even,← mul_assoc,choose_fact p,j]
    ring
  change ∑ i ∈ range (k+1), f i = 0
  rw [sum_range_succ,e]
  unfold f k
  rw [Nat.choose_self,Nat.cast_one,one_mul,C_even,coeff]
  ring

theorem binomial_even {k : ℕ} (he : k%2 = 0) (hp : 0 < k) : binomial k C = 0 := by
  rw [show k = 2*(k/2-1+1) by omega]
  exact cancellation _

@[simp] lemma binomial_zero (f : ℕ → ℝ) : binomial 0 f = f 0 := by simp [binomial]

lemma pascal (n : ℕ) (f : ℕ → ℝ) :
    binomial (n+1) f = binomial n f + binomial n (fun i => f (i+1)) := by
  unfold binomial
  rw [sum_range_succ']
  simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,sum_add_distrib,Nat.choose_zero_right,
    Nat.cast_one,one_mul]
  have e : ∑ i ∈ range (n+1), (n.choose (i+1):ℝ)*f (i+1) + f 0 =
      ∑ i ∈ range (n+1), (n.choose i:ℝ)*f i := by
    rw [sum_range_succ _ n, sum_range_succ' _ n]
    simp
  linarith

theorem binomial_add (a b : ℕ) (f : ℕ → ℝ) :
    binomial (a+b) f = binomial a (fun j => binomial b (fun i => f (j+i))) := by
  induction a generalizing f with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add,pascal,pascal a,ih,ih]
    simp only [Nat.add_right_comm _ 1 _]

end Quantum.Parallel
