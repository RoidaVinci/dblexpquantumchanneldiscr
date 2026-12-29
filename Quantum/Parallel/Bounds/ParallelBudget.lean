import Quantum.Parallel.Bounds.ParallelConverse

noncomputable section
open Real Quantum.Sharing Quantum.Height
namespace Quantum.FilterPower
variable {I J L S : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype S]

def risks (a : I → Op J L) (b : S → Op J L) (n : ℕ) := {r : ℝ |
  ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (x : K × Word J n → ℂ) (T : Readout K L n),
    len x = 1 ∧ r = risk a b n x T}

def optimum (a : I → Op J L) (b : S → Op J L) (n : ℕ) := sInf (risks a b n)

lemma nonempty [Nonempty J] (a : I → Op J L) (b : S → Op J L) (n : ℕ) :
    (risks a b n).Nonempty := by
  classical
  have u : Nonempty (Word J n) := by
    induction n with
    | zero => exact ⟨()⟩
    | succ k ih => exact ⟨(Classical.arbitrary J,ih.some)⟩
  let x : State (Unit × Word J n) := EuclideanSpace.single ((),u.some) 1
  have hx : len x.ofLp = 1 := by simp [len,x]
  exact ⟨_,Unit,inferInstance,inferInstance,x.ofLp,injectFirst,hx,rfl⟩

/-- The bound is uniform over finite reference dimensions, so passage to the
infimum needs no assumption that a minimizing tester exists. -/
theorem optimum_bound [Nonempty J] (a : I → Op J L) (b : S → Op J L) {d : ℕ}
    (h : level (spans a) (spans b) (d+1) = ⊥) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → 0 < optimum a b n ∧
      -log (optimum a b n) ≤ 2*d*n*log n + 2*n*log C + log 8 := by
  classical
  obtain ⟨C,c,u⟩ := all_parallel a b h
  refine ⟨C,c,fun n hn => ?_⟩
  have p : 1/(8*((C*(n:ℝ)^d)^n)^2) ≤ optimum a b n := by
    apply le_csInf (nonempty a b n)
    rintro _ ⟨K,_,_,x,T,hx,rfl⟩
    exact (u n hn K x hx T).1
  exact ⟨lt_of_lt_of_le (by positivity) p,parallel_log c hn d p⟩

theorem budget [Nonempty J] (a : I → Op J L) (b : S → Op J L) {d : ℕ}
    (h : level (spans a) (spans b) (d+1) = ⊥) :
    ∃ D : ℝ, 0 < D ∧ ∀ A : ℝ, exp 1 ≤ A → ∀ n : ℕ, 0 < n →
      optimum a b n ≤ exp (-A) → A / (D*log A) ≤ n := by
  obtain ⟨C,_,u⟩ := optimum_bound a b h
  let D := 1 + 2*(d:ℝ) + 2*|log C| + |log 8|
  have one : 1 ≤ D := by unfold D; linarith [abs_nonneg (log C),abs_nonneg (log 8),
    (show (0:ℝ) ≤ d by positivity)]
  have pos : 0 < D := by linarith
  refine ⟨D,pos,fun A ha n hn e => ?_⟩
  have la := log_le_log (exp_pos _) ha
  rw [log_exp] at la
  rw [div_le_iff₀ (mul_pos pos (by linarith))]
  have ln : (1:ℝ) ≤ n := by exact_mod_cast hn
  have nl : (n:ℝ) ≤ n*log A := le_mul_of_one_le_right (by positivity) la
  rcases le_total A (n:ℝ) with l|l
  · exact l.trans (nl.trans (by rw [mul_left_comm]; exact le_mul_of_one_le_left (by linarith) one))
  obtain ⟨pn,v⟩ := u n hn
  have q := log_le_log pn e
  rw [log_exp] at q
  have h₁ := mul_le_mul_of_nonneg_left (log_le_log (by positivity) l)
    (show 0 ≤ 2*(d:ℝ)*n by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (le_abs_self (log C)) (show 0 ≤ 2*(n:ℝ) by positivity)
  have h₃ := mul_le_mul_of_nonneg_right nl (abs_nonneg (log C))
  have h₄ := mul_le_mul_of_nonneg_right (ln.trans nl) (abs_nonneg (log 8))
  unfold D
  linarith only [q,v,h₁,h₂,h₃,h₄,le_abs_self (log 8),ln,nl]

end Quantum.FilterPower
