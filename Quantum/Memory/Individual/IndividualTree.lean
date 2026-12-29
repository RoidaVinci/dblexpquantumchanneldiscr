import Quantum.Memory.Individual.IndividualEffect

noncomputable section
open Real Set
open scoped InnerProductSpace
namespace Quantum.Individual

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

def miss₀ (T : S →ₗᵢ[ℂ] Double S) (x : S) := ‖(T x).snd‖^2
def miss₁ (T : S →ₗᵢ[ℂ] Double S) (x : S) := ‖(T x).fst‖^2

end Quantum.Individual
