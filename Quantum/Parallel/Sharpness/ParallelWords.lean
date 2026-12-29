import Quantum.Parallel.Sharpness.ParallelCoeff

noncomputable section
open Finset Real
namespace Quantum.Parallel

/-- Alphabet size h+1, so h is the largest digit. -/
abbrev Word (h n : ℕ) := Fin n → Fin (h+1)

variable {h n : ℕ}

def weight (s : Word h n) := ∑ i, (s i).val
def denom (s : Word h n) := ∏ i, ((s i).val.factorial:ℝ)
def choose (s t : Word h n) := ∏ i, ((s i).val.choose (t i).val:ℝ)

lemma denom_pos (s : Word h n) : 0 < denom s := by
  exact prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos (s i).val

lemma binomial_finite (j : Fin (h+1)) (f : ℕ → ℝ) :
    ∑ i : Fin (h+1), (j.val.choose i.val:ℝ)*f i.val = binomial j.val f := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (j.val.choose i:ℝ)*f i)]
  symm
  apply sum_subset (range_mono j.isLt)
  intro x _ hx
  have h' := le_of_not_gt (mt mem_range.mpr hx)
  simp [Nat.choose_eq_zero_of_lt (show j.val < x by omega)]

theorem group_words (s : Word h n) (f : ℕ → ℝ) :
    ∑ t : Word h n, choose s t*f (weight t) = binomial (weight s) f := by
  induction n generalizing f with
  | zero => simp [weight,choose]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Fin (h+1))
    rw [← e.sum_comp (fun t => choose s t*f (weight t)),Fintype.sum_prod_type]
    let tail : Word h n := fun i => s i.succ
    have w : weight s = (s 0).val + weight tail := Fin.sum_univ_succ _
    rw [w,binomial_add,← binomial_finite]
    refine sum_congr rfl fun j _ => ?_
    rw [← ih tail,mul_sum]
    refine sum_congr rfl fun v _ => ?_
    change choose s (Fin.cons j v)*f (weight (Fin.cons j v)) = _
    have u : weight (h := h) (n := n+1) (Fin.cons j v) = j.val+weight v := by
      rw [weight,Fin.sum_univ_succ];simp [weight]
    have y : choose s (Fin.cons j v) = ((s 0).val.choose j.val:ℝ)*choose tail v := by
      rw [choose,Fin.prod_univ_succ]; simp [choose,tail]
    rw [u,y,mul_assoc]

def row (r : Fin (h+1) → ℝ) (j i : Fin (h+1)) : ℝ :=
  if i.val ≤ j.val then r j/((j.val-i.val).factorial:ℝ) else 0

def kernel (r : Fin (h+1) → ℝ) (s t : Word h n) := ∏ i, row r (s i) (t i)
def scale (r : Fin (h+1) → ℝ) (s : Word h n) := ∏ i, r (s i)
def amplitude (s : Word h n) := C (weight s) / denom s
def applyRows (r : Fin (h+1) → ℝ) (x : Word h n → ℝ) (s : Word h n) :=
  ∑ t, kernel r s t * x t

lemma row_identity (r : Fin (h+1) → ℝ) (j i : Fin (h+1)) :
    row r j i / (i.val.factorial:ℝ) = r j / (j.val.factorial:ℝ) * (j.val.choose i.val:ℝ) := by
  by_cases hi : i.val ≤ j.val
  · rw [row,if_pos hi]
    have f : (0:ℝ) < i.val.factorial := by exact_mod_cast Nat.factorial_pos _
    have g : (0:ℝ) < j.val.factorial := by exact_mod_cast Nat.factorial_pos _
    have p : (0:ℝ) < (j.val-i.val).factorial := by exact_mod_cast Nat.factorial_pos _
    have e := choose_fact hi
    field_simp at e ⊢
    linear_combination -r j * e
  · simp [row,hi,Nat.choose_eq_zero_of_lt (lt_of_not_ge hi)]

lemma kernel_identity (r : Fin (h+1) → ℝ) (s t : Word h n) :
    kernel r s t / denom t = scale r s / denom s * choose s t := by
  unfold kernel denom scale choose
  rw [← prod_div_distrib,← prod_div_distrib,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => row_identity _ _ _

theorem transform (r : Fin (h+1) → ℝ) (s : Word h n) :
    applyRows r amplitude s = scale r s / denom s * binomial (weight s) C := by
  rw [applyRows,← group_words s,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_assoc,← kernel_identity,amplitude]
  ring

end Quantum.Parallel
