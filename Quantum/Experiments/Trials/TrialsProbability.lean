import Quantum.Experiments.Trials.TrialsNumbers
import Quantum.Noise.Crossover.CrossoverBinomial

noncomputable section
open Finset Quantum.Crossover Quantum.Memory.Experiment.Reset
namespace Quantum.Trials

def score (k j : ℕ) : ℝ := if j ≤ k then 1 else 0

/-- Each trial fails with probability `p`. The tester passes on at most `k` failures. -/
def pass (n k : ℕ) (p : ℝ) := expectation (1-p) n (score k)

theorem independent (n : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    expectation (1-p) n f = average (1-p) n (fun l => f (surviving l)) := by
  induction n generalizing f with
  | zero => simp [expectation,weight,average,surviving]
  | succ n ih =>
    rw [expectation_step,average,ih,ih]
    rfl

theorem monotone_expectation {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) (pq : p ≤ q)
    (n : ℕ) {f : ℕ → ℝ} (d : Antitone f) :
    expectation (1-q) n f ≤ expectation (1-p) n f := by
  induction n generalizing f with
  | zero => simp [expectation,weight]
  | succ n ih =>
    have s : Antitone (fun j => f (j+1)) := fun i j h => d (Nat.succ_le_succ h)
    have l := ih s
    have r := ih d
    have a : expectation (1-p) n (fun j => f (j+1)) ≤ expectation (1-p) n f := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left (d (Nat.le_succ i))
      unfold weight
      have z := sub_nonneg.mpr (pq.trans hq)
      rw [sub_sub_cancel]
      positivity
    rw [expectation_step,expectation_step,sub_sub_cancel,sub_sub_cancel]
    linarith only [mul_le_mul_of_nonneg_left l (hp.trans pq),
      mul_le_mul_of_nonneg_left r (sub_nonneg.mpr hq),
      mul_le_mul_of_nonneg_left a (sub_nonneg.mpr pq)]

theorem pass_anti (n k : ℕ) {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) (pq : p ≤ q) :
    pass n k q ≤ pass n k p := by
  apply monotone_expectation hp hq pq
  intro i j hij
  unfold score
  split_ifs <;> norm_num
  omega

theorem pass_sum {n k : ℕ} (hk : k ≤ n) (p : ℝ) :
    pass n k p = ∑ i ∈ range (k+1), (n.choose i:ℝ) * p^i * (1-p)^(n-i) := by
  unfold pass expectation
  rw [← sum_subset (range_mono (Nat.succ_le_succ hk))]
  · apply sum_congr rfl
    intro i hi
    have h := Nat.le_of_lt_succ (mem_range.mp hi)
    simp [weight,score,h]
  · intro i _ hi
    have h : ¬i ≤ k := fun u => hi (mem_range.mpr (Nat.lt_succ_of_le u))
    simp [score,h]

theorem numerator_sum {n k : ℕ} (hk : k ≤ n) (a b : ℕ) :
    numerator n k a b = ∑ i ∈ range (k+1), n.choose i * a^i * b^(n-i) := by
  induction k with
  | zero => simp [numerator,partialWeight]
  | succ k ih =>
    rw [sum_range_succ,← ih (by omega),numerator,numerator,partialWeight,
      ← Nat.choose_eq_descFactorial_div_factorial,add_mul,mul_assoc,← pow_succ']
    rw [show n - (k+1) + 1 = n-k by omega]

theorem pass_ratio {n k : ℕ} (hk : k ≤ n) (a b : ℕ) (h : 0 < a+b) :
    pass n k ((a:ℝ)/(a+b:ℕ)) = (numerator n k a b:ℝ) / ((a+b:ℕ):ℝ)^n := by
  have y : 0 < ((a+b:ℕ):ℝ) := by exact_mod_cast h
  rw [pass_sum hk,numerator_sum hk,Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro i hi
  have l : i ≤ n := (Nat.le_of_lt_succ (mem_range.mp hi)).trans hk
  have g : 1-(a:ℝ)/((a+b:ℕ):ℝ) = (b:ℝ)/((a+b:ℕ):ℝ) := by field_simp; push_cast; ring
  rw [g,div_pow,div_pow,← mul_div_assoc (n.choose i:ℝ) ((a:ℝ)^i),div_mul_div_comm,
    ← pow_add,Nat.add_sub_of_le l]
  push_cast
  rfl

end Quantum.Trials
