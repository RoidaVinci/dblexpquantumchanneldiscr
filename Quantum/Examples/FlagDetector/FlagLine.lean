import Quantum.Noise.Replacement.HiddenNoise
import Quantum.Experiments.Control.ControlIsometry

noncomputable section
open Finset Real Quantum.Individual Quantum.Height Quantum.Sharing Quantum.Control
open scoped InnerProductSpace
namespace Quantum.Hidden
variable {H E F I J : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {n : ℕ} {p q : H → ℝ}

theorem Ideal.good {A : Channel I E F} {B : Channel J E F} (T : Ideal A B H n p q) :
    Good p ∧ Good q := by
  induction T with
  | stop T => exact ⟨⟨(Qubit.stop_effect T).1,Form.sq (rightMap T)⟩,
                       ⟨(Qubit.stop_effect T).2,Form.sq (leftMap T)⟩⟩
  | record T _ ih => exact ⟨branch_good T (fun i => (ih i).1),branch_good T (fun i => (ih i).2)⟩
  | use _ ih => exact ⟨after_good _ ih.1,after_good _ ih.2⟩

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma record_gram (T : Channel I E F) (x y : E) :
    ∑ i, (⟪T.A i x,T.A i y⟫_ℂ).re = (⟪x,y⟫_ℂ).re := by
  have h := (dilation T).inner_map_map x y
  rw [PiLp.inner_apply] at h
  exact (Complex.re_sum _ _).symm.trans (congrArg Complex.re h)

end Quantum.Hidden
