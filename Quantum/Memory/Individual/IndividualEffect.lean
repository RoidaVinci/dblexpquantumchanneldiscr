import Quantum.Memory.Individual.Individual

noncomputable section
open Real Set
open scoped InnerProductSpace
namespace Quantum.Individual

variable {I J E F : Type} [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

namespace Channel

def apply (M : Channel I E F) (f : F → ℝ) (x : E) := ∑ i, f (M.A i x)

end Channel
end Quantum.Individual
