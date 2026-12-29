import Quantum.Parallel.Sharpness.ParallelTest

noncomputable section
open Finset Real
namespace Quantum.Parallel

variable {h n : ℕ}

theorem large_even (h n : ℕ) : ∃ s : Word h n,
    weight s % 2 = 0 ∧ weight s ≤ h*n ∧ h*n ≤ weight s + 1 := by
  by_cases e : h*n%2 = 0
  · exact ⟨fun _ => Fin.last h,by simp [weight,mul_comm,e],
      by simp [weight,mul_comm],by simp [weight,mul_comm]⟩
  cases h with
  | zero => simp at e
  | succ h =>
    cases n with
    | zero => simp at e
    | succ n =>
      let s : Word (h+1) (n+1) := Fin.cons (⟨h,by omega⟩ : Fin (h+2)) (fun _ => Fin.last (h+1))
      have u : (h+1)*(n+1) = weight s + 1 := by
        rw [weight,Fin.sum_univ_succ];simp [s];ring
      rw [u] at e
      exact ⟨s,by omega,by omega,by omega⟩

theorem denom_le (t : Word h n) : denom t ≤ (h.factorial:ℝ)^n := by
  have u : (∏ _ : Fin n, (h.factorial:ℝ)) = (h.factorial:ℝ)^n := by simp
  rw [← u]
  exact prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun i _ =>
    Nat.cast_le.mpr (Nat.factorial_le (Nat.lt_succ_iff.mp (t i).isLt))

lemma fact_pos (k : ℕ) : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k

lemma log_factorial (hn : 0 < n) (k : ℕ) :
    k * log n - (n:ℝ) ≤ log (k.factorial:ℝ) := by
  have p : (0:ℝ) < n := by exact_mod_cast hn
  have l := Real.log_le_log (div_pos (pow_pos p k) (fact_pos k)) (Real.pow_div_factorial_le_exp n p.le k)
  rw [Real.log_div (by positivity) (fact_pos _).ne',Real.log_pow,Real.log_exp] at l
  linarith

theorem log_term (hn : 0 < n) {t : Word h n} (he : weight t%2 = 0) :
    2*((weight t:ℝ)*log n - n - weight t*log 3 - n*log (h.factorial:ℝ)) ≤ log (Z h n) := by
  let k := weight t
  have p := fact_pos k
  have q := fact_pos h
  have d := denom_pos t
  have a : (k.factorial:ℝ)/3^k/(h.factorial:ℝ)^n ≤ |amplitude t| := by
    rw [amplitude,abs_div,abs_of_pos d]
    exact div_le_div₀ (abs_nonneg _) (C_growth he) d (denom_le t)
  have b := (pow_le_pow_left₀ (by positivity) a 2).trans_eq (sq_abs _)
  have r := Real.log_le_log (by positivity) (b.trans (term_le t))
  rw [Real.log_pow,Real.log_div (by positivity) (by positivity),
    Real.log_div p.ne' (by positivity),Real.log_pow,Real.log_pow] at r
  push_cast at r
  change 2*((k:ℝ)*log n - n - k*log 3 - n*log (h.factorial:ℝ)) ≤ _
  linarith [log_factorial hn k]

def loss (h : ℕ) := 2*(2+(h:ℝ)*log 3+log (h.factorial:ℝ))

theorem log_Z (h : ℕ) {n : ℕ} (hn : 0 < n) :
    2*h*n*log n - loss h*n ≤ log (Z h n) := by
  obtain ⟨s,e,u,v⟩ := large_even h n
  have r : (weight s:ℝ) ≤ h*(n:ℝ) := by exact_mod_cast u
  have l : (h:ℝ)*n ≤ weight s+1 := by exact_mod_cast v
  have p : (1:ℝ) ≤ n := by exact_mod_cast hn
  have a := mul_le_mul_of_nonneg_right l (Real.log_nonneg p)
  have b := mul_le_mul_of_nonneg_right r (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3))
  unfold loss
  linarith only [a,b,log_term hn (t := s) e, Real.log_le_sub_one_of_pos (show (0:ℝ) < n by linarith)]

theorem achievable {r : Fin (h+1) → ℝ} (hr : 0 < r 0) (hu : r 0 ≤ 1) (hn : 0 < n) :
    ∃ x : Word h n → ℝ, (∑ t, (x t)^2) = 1 ∧ 0 < risk r x ∧
      2*h*n*log n - loss h*n ≤ -log (risk r x) := by
  obtain ⟨p,t⟩ := risk_bound hr hu n
  refine ⟨probe,normalized h n,p,?_⟩
  have j := Real.log_le_log p t
  rw [one_div,Real.log_inv] at j
  linarith [log_Z h hn]

end Quantum.Parallel
