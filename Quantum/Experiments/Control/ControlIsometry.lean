import Quantum.Experiments.Control.ControlDistance

noncomputable section
open Finset Set Quantum.Individual Quantum.Height Quantum.Sharing
namespace Quantum.Control

variable {E F I : Type} [Fintype I]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def dilation (A : Channel I E F) : E →ₗᵢ[ℂ] Ref I F where
  toFun x := vec (fun i => A.A i x)
  map_add' := by intros; ext i; simp [vec]
  map_smul' := by intros; ext i; simp [vec]
  norm_map' := by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖vec (fun i => A.A i x)‖^2 = ‖x‖^2
    rw [vec_mass]
    exact A.total x

end Quantum.Control
