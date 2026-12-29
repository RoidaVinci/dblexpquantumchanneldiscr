import Quantum.Parallel.Sharpness.ParallelWords

noncomputable section
open Finset Real
namespace Quantum.Parallel

variable {h n : ℕ}

@[simp] lemma weight_zero : weight (0 : Word h n) = 0 := by simp [weight]
@[simp] lemma denom_zero : denom (0 : Word h n) = 1 := by simp [denom]
@[simp] lemma amplitude_zero : amplitude (0 : Word h n) = 1 := by simp [amplitude]

lemma weight_pos {s : Word h n} (hs : s ≠ 0) : 0 < weight s := by
  by_contra! q
  apply hs
  ext i
  have p : (s i).val ≤ weight s := single_le_sum (fun j _ => Nat.zero_le (s j).val) (mem_univ i)
  exact Nat.eq_zero_of_le_zero (p.trans q)

def Z (h n : ℕ) := ∑ t : Word h n, (amplitude t)^2
def probe (s : Word h n) := amplitude s / √(Z h n)

lemma term_le (t : Word h n) : (amplitude t)^2 ≤ Z h n :=
  single_le_sum (fun _ _ => sq_nonneg _) (mem_univ t)

theorem Z_pos (h n : ℕ) : 0 < Z h n := by
  have t := term_le (0 : Word h n)
  rw [amplitude_zero,one_pow] at t
  exact zero_lt_one.trans_le t

theorem normalized (h n : ℕ) : ∑ t : Word h n, (probe t)^2 = 1 := by
  simp only [probe,div_pow,Real.sq_sqrt (Z_pos h n).le,← sum_div]
  exact div_self (Z_pos h n).ne'

theorem on_probe (r : Fin (h+1) → ℝ) (s : Word h n) :
    applyRows r probe s = scale r s / denom s * binomial (weight s) C / √(Z h n) := by
  rw [← transform]
  simp only [applyRows,probe,mul_div_assoc, sum_div]

/-- The even words are assigned to the first device. Odd words and every record
with an extra flag are assigned to the second device. -/
def firstError (x : Word h n → ℝ) := ∑ s, if weight s % 2 = 0 then 0 else (x s)^2
def secondError (r : Fin (h+1) → ℝ) (x : Word h n → ℝ) :=
  ∑ s, if weight s % 2 = 0 then (applyRows r x s)^2 else 0
def risk (r : Fin (h+1) → ℝ) (x : Word h n → ℝ) := (firstError x+secondError r x)/2

theorem first_exact (h n : ℕ) : firstError (probe (h := h) (n := n)) = 0 := by
  apply sum_eq_zero
  intro s _
  by_cases a : weight s%2 = 0
  · simp [a]
  · simp [probe,amplitude,C,a]

theorem second_exact (r : Fin (h+1) → ℝ) (n : ℕ) :
    secondError r (probe (n := n)) = (r 0)^(2*n)/Z h n := by
  unfold secondError
  rw [sum_eq_single_of_mem (0 : Word h n) (mem_univ _)]
  · simp [on_probe,scale,div_pow,Real.sq_sqrt (Z_pos h n).le,pow_mul,mul_comm 2 n]
  · intro s _ hs
    split
    · rename_i he
      rw [on_probe,binomial_even he (weight_pos hs)]
      simp
    · rfl

theorem risk_eq (r : Fin (h+1) → ℝ) (n : ℕ) :
    risk r (probe (n := n)) = (r 0)^(2*n)/(2*Z h n) := by
  rw [risk,first_exact,second_exact]
  ring

theorem risk_bound {r : Fin (h+1) → ℝ} (hr : 0 < r 0) (hu : r 0 ≤ 1) (n : ℕ) :
    0 < risk r (probe (n := n)) ∧ risk r (probe (n := n)) ≤ 1/Z h n := by
  have z := Z_pos h n
  rw [risk_eq]
  refine ⟨by positivity,?_⟩
  rw [div_le_div_iff₀ (by positivity) z]
  linarith [mul_le_mul_of_nonneg_right (show (r 0)^(2*n) ≤ 1 from pow_le_one₀ hr.le hu) z.le]

end Quantum.Parallel
