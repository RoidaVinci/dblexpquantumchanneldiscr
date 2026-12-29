import Quantum.Examples.Binary.Curve
import Quantum.Foundations.Rate

noncomputable section
open Real Set Filter Topology
namespace Quantum.Memory

lemma power_deficit {y : ℝ} (hy : y ∈ Ico (0:ℝ) 1) (k : ℕ) :
    1-y ≤ 1-y^(k+1) ∧ 1-y^(k+1) ≤ (k+1:ℝ)*(1-y) := by
  constructor
  · rw [pow_succ]
    exact sub_le_sub_left (mul_le_of_le_one_left hy.1 (pow_le_one₀ hy.1 hy.2.le)) _
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ y (k+1),Nat.cast_succ]
      linarith [mul_nonneg (sub_nonneg.mpr (power_mem hy k).2.le) (sub_nonneg.mpr hy.2.le)]

end Quantum.Memory
