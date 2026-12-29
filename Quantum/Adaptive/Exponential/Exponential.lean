import Quantum.Adaptive.Exponential.ExponentialDistinct
import Quantum.Adaptive.General.GeneralCutoff

noncomputable section
open Finset Real Set Quantum.Individual Quantum.Height Quantum.Cutoff
namespace Quantum.General

variable {E F I J : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {A : Channel I E F} {B : Channel J E F} {m n : ℕ}

/-- Repeating one probe with only classical outcomes yields a common
exponential upper bound for all storage constraints. -/
theorem exponential_upper (d : channelAction A ≠ channelAction B) :
    ∃ q ∈ Ioo (0:ℝ) 1, ∀ m n : ℕ, ∃ r ∈ risks A B m n, r ≤ q^n/2 := by
  obtain ⟨L,_,R,x,hx,e⟩ := distinguishing_probe d
  let u := affinity (outcome A R x) (outcome B R x)
  have nn : 0 ≤ u := sum_nonneg fun _ _ => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have lt : u < 1 := affinity_lt (outcome_nn A R x) (outcome_nn B R x)
    (outcome_sum A R hx) (outcome_sum B R hx) e
  refine ⟨(1+u)/2,⟨by linarith,by linarith⟩,fun m n => ?_⟩
  obtain ⟨r,hr,t⟩ := probe_risk A B m n R hx
  exact ⟨r,hr,t.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ nn (by linarith) n)
    (by norm_num))⟩

/-- Uniform nonasymptotic bounds in the first regime of Theorem 1.
The two constants work simultaneously for all positive shareabilities. -/
theorem exponential_bounds (d : channelAction A ≠ channelAction B)
    (e : LinearMap.id ∈ crossSpan (space A) (space B) ∨ HasHeight (space A) (space B) 1) :
    ∃ R q : ℝ, 1 < R ∧ q ∈ Ioo (0:ℝ) 1 ∧ ∀ (m : ℕ), 0 < m → ∀ n : ℕ,
      1/(4*R^n) ≤ optimum A B m n ∧ optimum A B m n ≤ q^n/2 := by
  obtain ⟨R,hr,l⟩ := exponential_risks e
  obtain ⟨q,hq,u⟩ := exponential_upper d
  refine ⟨R,q,hr,hq,fun m hm n => ?_⟩
  obtain ⟨r,h,t⟩ := u m n
  exact ⟨le_csInf ⟨r,h⟩ (l m hm n),(csInf_le ⟨0,bounded A B m n⟩ h).trans t⟩

lemma log_sandwich {q a b p : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (ha : 0 < a) (hb : 0 < b)
    (hn : 0 < n) (l : a*b^n ≤ p) (h : p ≤ q^n/2) :
    0 < p ∧ -log q * n ≤ -log p ∧ -log p ≤ (1 + |log a| + |log b|) * n := by
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have pp := lt_of_lt_of_le (by positivity : 0 < a*b^n) l
  have qn := pow_pos hq.1 n
  refine ⟨pp,?_,?_⟩
  · have v := log_le_log pp (show p ≤ q^n by linarith)
    rw [log_pow] at v
    linarith only [v]
  · have v := log_le_log (by positivity) l
    rw [log_mul ha.ne' (by positivity),log_pow] at v
    linarith only [v,n1,mul_le_mul_of_nonneg_right (neg_le_abs (log b))
      (show (0:ℝ) ≤ n by positivity),mul_le_mul_of_nonneg_left n1 (abs_nonneg (log a)),
      neg_le_abs (log a)]

theorem exponential_rate (d : channelAction A ≠ channelAction B)
    (e : LinearMap.id ∈ crossSpan (space A) (space B) ∨ HasHeight (space A) (space B) 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m : ℕ, 0 < m → ∀ n : ℕ, 0 < n →
      0 < optimum A B m n ∧ c*n ≤ -log (optimum A B m n) ∧ -log (optimum A B m n) ≤ C*n := by
  obtain ⟨R,q,hr,hq,u⟩ := exponential_bounds d e
  have rp : 0 < R := by linarith
  refine ⟨-log q,1+|log (1/4)|+|log (1/R)|,neg_pos.mpr (log_neg hq.1 hq.2),by positivity,
    fun m hm n hn => ?_⟩
  obtain ⟨lo,hi⟩ := u m hm n
  apply log_sandwich hq (by norm_num) (by positivity) hn _ hi
  simpa only [div_pow,one_pow,div_mul_div_comm,one_mul] using lo

theorem geometric_rate (d : channelAction A ≠ channelAction B)
    (h : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ n, a*b^n ≤ optimum A B m n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 0 < n → 0 < optimum A B m n ∧
      c*n ≤ -log (optimum A B m n) ∧ -log (optimum A B m n) ≤ C*n := by
  obtain ⟨a,b,ha,hb,lo⟩ := h
  obtain ⟨q,hq,u⟩ := exponential_upper d
  refine ⟨-log q,1+|log a|+|log b|,neg_pos.mpr (log_neg hq.1 hq.2),by positivity,fun n hn => ?_⟩
  obtain ⟨r,h,t⟩ := u m n
  exact log_sandwich hq ha hb hn (lo n) ((csInf_le ⟨0,bounded A B m n⟩ h).trans t)

theorem cutoff_exponential_rate (d : channelAction A ≠ channelAction B)
    (e : LinearMap.id ∉ crossSpan (space A) (space B)) (H : Curve (curve A B)) (hm : 0 < m)
    (slow : cutoff (curve A B) ≤ ↑(m:ℝ)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 0 < n → 0 < optimum A B m n ∧
      c*n ≤ -log (optimum A B m n) ∧ -log (optimum A B m n) ≤ C*n := by
  obtain ⟨_,D⟩ := data e
  exact geometric_rate d (cutoff_lower D H hm slow)

theorem stable_exponential_rate (d : channelAction A ≠ channelAction B)
    (e : LinearMap.id ∉ crossSpan (space A) (space B)) (p : level (space A) (space B) n ≠ ⊥)
    (s : level (space A) (space B) (n+1) = level (space A) (space B) n)
    (hm : 0 < m) (slow : cutoff (curve A B) ≤ ↑(m:ℝ)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 0 < k → 0 < optimum A B m k ∧
      c*k ≤ -log (optimum A B m k) ∧ -log (optimum A B m k) ≤ C*k :=
  geometric_rate d ((infinite_cutoff e p s hm).2 slow)

/-- The exponential side of Theorem 2, including equality at the cutoff.
The nonzero first level expresses height strictly greater than one. -/
theorem threshold_exponential_rate (d : channelAction A ≠ channelAction B)
    (e : LinearMap.id ∉ crossSpan (space A) (space B))
    (h : level (space A) (space B) 1 ≠ ⊥) (hm : 0 < m)
    (slow : cutoff (curve A B) ≤ ↑(m:ℝ)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 0 < k → 0 < optimum A B m k ∧
      c*k ≤ -log (optimum A B m k) ∧ -log (optimum A B m k) ≤ C*k := by
  rcases dichotomy (space A) (space B) with ⟨j,_,hj⟩ | ⟨j,_,p,s⟩
  · have hj' : 1 < j := by
      by_contra! le
      exact h (eq_bot_iff.mpr ((descending (space A) (space B) le).trans_eq hj.1))
    cases j with
    | zero => contradiction
    | succ j => exact cutoff_exponential_rate d e (finite_curve e hj hj') hm slow
  · exact stable_exponential_rate d e p (s 1) hm slow

end Quantum.General
