import Quantum.Examples.Binary.OneCall
import Quantum.Examples.FlagDetector.Test

noncomputable section
open Real Set Quantum.Memory
open scoped InnerProductSpace
namespace Quantum.Qubit
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def Line (s C : ℝ) (p q : E → ℝ) : Prop := ∀ x y,
    2*(⟪x,y⟫_ℂ).re ≤ s*(‖x‖^2+‖y‖^2)+C*(p x+q y)

lemma dot_split (T : E →ₗᵢ[ℂ] Double E) (x y : E) :
    (⟪x,y⟫_ℂ).re = (⟪(T x).fst,(T y).fst⟫_ℂ).re+(⟪(T x).snd,(T y).snd⟫_ℂ).re := by
  rw [← T.inner_map_map,WithLp.prod_inner_apply,Complex.add_re]
  rfl

theorem terminal_line (T : E →ₗᵢ[ℂ] Double E) {s : ℝ} (hs : 0 < s) :
    Line s (1/s) (fun x => ‖(T x).snd‖^2) (fun y => ‖(T y).fst‖^2) := by
  intro x y
  have a : Cap 1 (T x).fst (T y).fst := by
    simpa [Cap] using norm_inner_le_norm (𝕜 := ℂ) (T x).fst (T y).fst
  have b : Cap 1 (T x).snd (T y).snd := by
    simpa [Cap] using norm_inner_le_norm (𝕜 := ℂ) (T x).snd (T y).snd
  rw [dot_split T,← mass T x,← mass T y]
  apply le_of_mul_le_mul_left _ hs
  rw [mul_add s (s * _),← mul_assoc s (1/s),mul_one_div_cancel hs.ne']
  linarith [capped_young' hs.le a,capped_young hs.le b,
    sq_nonneg (s*‖(T x).snd‖),sq_nonneg (s*‖(T y).fst‖)]

end Quantum.Qubit
