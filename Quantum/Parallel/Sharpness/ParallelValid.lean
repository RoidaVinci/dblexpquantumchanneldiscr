import Quantum.Parallel.Sharpness.ParallelRate

noncomputable section
open Finset Real
namespace Quantum.Parallel

variable {h n : ℕ}

lemma inverse_sum (n : ℕ) :
    ∑ k ∈ range n, (1:ℝ)/k.factorial + 2/(n.factorial:ℝ) ≤ 3 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ]
    by_cases a : n = 0
    · subst n;norm_num
    have m : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr a
    have v : (2:ℝ)/(n+1).factorial ≤ 1/n.factorial := by
      rw [div_le_div_iff₀ (fact_pos _) (fact_pos _),Nat.factorial_succ]
      push_cast
      linarith [mul_le_mul_of_nonneg_right m (fact_pos n).le]
    simp only [div_eq_mul_inv] at ih v ⊢
    linarith

lemma scaled_sum (n : ℕ) : ∑ k ∈ range n, ((1:ℝ)/3)/k.factorial ≤ 1 := by
  have e : ∑ k ∈ range n, ((1:ℝ)/3)/k.factorial =
      (1/3:ℝ)*(∑ k ∈ range n, (1:ℝ)/k.factorial) := by
    rw [mul_sum]
    exact sum_congr rfl (by intro i _;ring)
  rw [e]
  linarith [inverse_sum n,show (0:ℝ) ≤ 2/n.factorial from div_nonneg (by norm_num) (fact_pos n).le]

def standard (h : ℕ) (_ : Fin (h+1)) : ℝ := 1/3

lemma entry_nonneg (j i : Fin (h+1)) : 0 ≤ row (standard h) j i := by
  rw [row,standard]
  split <;> positivity

lemma row_sum (j : Fin (h+1)) : ∑ i, row (standard h) j i ≤ 1 := by
  let f (i : ℕ) := if i ≤ j.val then ((1:ℝ)/3)/(j.val-i).factorial else 0
  change ∑ i : Fin (h+1), f i.val ≤ 1
  rw [Fin.sum_univ_eq_sum_range f]
  have e : ∑ i ∈ range (j.val+1), f i = ∑ i ∈ range (h+1), f i := by
    apply sum_subset (range_mono j.isLt)
    intro x _ hx
    rw [mem_range] at hx
    simp [f,show ¬x ≤ j.val by omega]
  rw [← e,← sum_range_reflect]
  refine le_trans ?_ (scaled_sum (j.val+1))
  apply le_of_eq
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  unfold f
  rw [if_pos (by omega),show j.val - (j.val+1-1-i) = i by omega]

lemma col_sum (i : Fin (h+1)) : ∑ j, row (standard h) j i ≤ 1 := by
  let f (j : ℕ) := if i.val ≤ j then ((1:ℝ)/3)/(j-i.val).factorial else 0
  change ∑ j : Fin (h+1), f j.val ≤ 1
  rw [Fin.sum_univ_eq_sum_range f,show h+1 = i.val+(h+1-i.val) by omega,sum_range_add]
  have z : ∑ j ∈ range i.val, f j = 0 := by
    apply sum_eq_zero
    intro j hj
    exact if_neg (not_le.mpr (mem_range.mp hj))
  rw [z,zero_add]
  simpa [f] using scaled_sum (h+1-i.val)

lemma kernel_nonneg (s t : Word h n) : 0 ≤ kernel (standard h) s t :=
  prod_nonneg (fun _ _ => entry_nonneg _ _)

lemma kernel_row (s : Word h n) : ∑ t, kernel (standard h) s t ≤ 1 := by
  unfold kernel
  rw [← Fintype.prod_sum (fun i j => row (standard h) (s i) j)]
  exact prod_le_one (fun _ _ => sum_nonneg (fun _ _ => entry_nonneg _ _)) (fun _ _ => row_sum _)

lemma kernel_col (t : Word h n) : ∑ s, kernel (standard h) s t ≤ 1 := by
  unfold kernel
  rw [← Fintype.prod_sum (fun i j => row (standard h) j (t i))]
  exact prod_le_one (fun _ _ => sum_nonneg (fun _ _ => entry_nonneg _ _)) (fun _ _ => col_sum _)

lemma weighted {I : Type} [Fintype I] (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hu : ∑ i, w i ≤ 1) :
    (∑ i, w i*x i)^2 ≤ ∑ i, w i*(x i)^2 := by
  let a := ∑ i, w i*x i
  have q : 0 ≤ ∑ i, (w i*(x i)^2-2*a*(w i*x i)+a^2*w i) := by
    apply sum_nonneg
    intro i _
    linarith [mul_nonneg (hw i) (sq_nonneg (x i-a))]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum] at q
  change 0 ≤ (∑ i, w i*x i^2) - 2*a*a + a^2*(∑ i, w i) at q
  change a^2 ≤ _
  linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg a)]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- On any reference space the shared rows leave nonnegative residual mass.
For n = 1 this gives positivity of the extra outcome of the local measurement. -/
theorem contraction (x : Word h n → E) :
    ∑ s, ‖∑ t, (kernel (standard h) s t:ℂ) • x t‖^2 ≤ ∑ t, ‖x t‖^2 := by
  calc
    _ ≤ ∑ s, ∑ t, kernel (standard h) s t * ‖x t‖^2 := by
      refine sum_le_sum fun s _ => ?_
      refine le_trans ?_ (weighted (kernel (standard h) s) (fun t => ‖x t‖)
        (kernel_nonneg s) (kernel_row s))
      apply pow_le_pow_left₀ (norm_nonneg _)
      refine (norm_sum_le _ _).trans ?_
      exact sum_le_sum (fun i _ => by
        rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg s i)])
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun t _ => ?_
      rw [← sum_mul]
      exact mul_le_of_le_one_left (sq_nonneg _) (kernel_col t)

end Quantum.Parallel
