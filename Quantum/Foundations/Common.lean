import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace Quantum

/-- Affine error in a negative log probability, with a uniform constant. -/
def Rate (p : ℕ → ℝ) (h L : ℝ) : Prop :=
  (∀ n, 0 < p n) ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, |-Real.log (p n) - L * h ^ n| ≤ C * (n + 1 : ℝ)

/-- The support test is homogeneous, including vectors of norm zero. -/
def Angle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : ℝ) (U V : Submodule ℂ E) : Prop :=
  ∀ u ∈ U, ∀ v ∈ V, ‖inner ℂ u v‖ ≤ s * ‖u‖ * ‖v‖

end Quantum
