import Quantum.Parallel.Sharpness.ParallelGeometry
import Quantum.Parallel.Sharpness.ParallelReadout
import Quantum.Noise.Replacement.HiddenRate

noncomputable section
open Real Quantum.Individual Quantum.Height
namespace Quantum.Parallel.Measurement
variable {h d : ℕ}

abbrev optimum (D : Remainder h d) := FilterPower.optimum (first h).A (second D).A

theorem sharp (D : Remainder h d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
    0 < optimum D n ∧ |-log (optimum D n) - 2*h*n*log n| ≤ C*n := by
  obtain ⟨M,_,m⟩ := FilterPower.optimum_bound (first h).A (second D).A (d := h) (height D).1
  refine ⟨|loss h| + 2*|log M| + |log 8|,by positivity,fun n hn => ?_⟩
  obtain ⟨q,u⟩ := m n hn
  obtain ⟨x,hx,_,l⟩ := achievable (h := h) (r := standard h) (by norm_num [standard])
    (by norm_num [standard]) hn
  have low : BddBelow (FilterPower.risks (first h).A (second D).A n) := by
    refine ⟨0,?_⟩
    rintro _ ⟨K,_,_,y,T,_,rfl⟩
    exact div_nonneg (add_nonneg (FilterPower.loss_nn _ _ _ _) (FilterPower.loss_nn _ _ _ _))
      (by norm_num)
  have a := Real.log_le_log q (csInf_le low (implemented D x hx))
  have one : (1:ℝ) ≤ n := by exact_mod_cast hn
  have nn : (0:ℝ) ≤ n := by positivity
  refine ⟨q,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [a,l,mul_le_mul_of_nonneg_right (le_abs_self (loss h)) nn,
      mul_nonneg (abs_nonneg (log M)) nn,mul_nonneg (abs_nonneg (log 8)) nn]
  · linarith only [u,mul_le_mul_of_nonneg_right (le_abs_self (log M)) nn,
      mul_nonneg (abs_nonneg (loss h)) nn,mul_le_mul_of_nonneg_left one (abs_nonneg (log 8)),
      le_abs_self (log 8)]

/-- One trace-preserving pair simultaneously exhibits the two rates in
Theorem 1. The last output is a single extra flag for the residual effect. -/
theorem family (hh : 0 < h) :
    ∃ (d : ℕ) (D : Remainder h d) (L C : ℝ),
    HasHeight (space (first h)) (space (second D)) (h+1) ∧
    LinearMap.id ∉ crossSpan (space (first h)) (space (second D)) ∧
    0 < L ∧ Rate (Hidden.clean (first h) (second D)) (h+1:ℕ) L ∧
    Rate (General.optimum (first h) (second D) 1) (h+1:ℕ) L ∧
    0 ≤ C ∧ ∀ n : ℕ, 0 < n → 0 < optimum D n ∧
      |-log (optimum D n) - 2*h*n*log n| ≤ C*n := by
  obtain ⟨d,⟨D⟩⟩ := completion h
  obtain ⟨L,p,_,r,s⟩ := Hidden.sharp_rate (exclude D hh) (height D) (by omega)
  obtain ⟨C,c,u⟩ := sharp D
  exact ⟨d,D,L,C,height D,exclude D hh,p,r,s,c,u⟩

end Quantum.Parallel.Measurement
