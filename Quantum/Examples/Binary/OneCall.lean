import Quantum.Examples.Binary.Curve
import Quantum.Foundations.Gram

noncomputable section
open scoped InnerProductSpace
open Real Set
namespace Quantum.Memory
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The two shared flags impose these necessary conditions. The hidden-fault
measurement imposes the stronger first condition on the full second support. -/
def Cap (s : ℝ) (x y : E) : Prop := ‖⟪x,y⟫_ℂ‖ ≤ s*‖x‖*‖y‖

lemma capped_young {s g : ℝ} (hg : 0 ≤ g) {x y : E} (h : Cap s x y) :
    2*g*(⟪x,y⟫_ℂ).re ≤ s^2*‖x‖^2 + g^2*‖y‖^2 := by
  have r := (Complex.re_le_norm _).trans h
  linarith [mul_le_mul_of_nonneg_left r hg, sq_nonneg (s*‖x‖ - g*‖y‖)]

lemma capped_young' {s g : ℝ} (hg : 0 ≤ g) {x y : E} (h : Cap s x y) :
    2*g*(⟪x,y⟫_ℂ).re ≤ g^2*‖x‖^2 + s^2*‖y‖^2 := by
  have r := (Complex.re_le_norm _).trans h
  linarith [mul_le_mul_of_nonneg_left r hg, sq_nonneg (g*‖x‖ - s*‖y‖)]

end Quantum.Memory
