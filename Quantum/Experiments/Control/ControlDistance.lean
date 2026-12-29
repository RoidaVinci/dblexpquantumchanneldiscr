import Quantum.Adaptive.Height.Device

noncomputable section
open Finset Set Quantum.Individual Quantum.Height Quantum.Sharing
namespace Quantum.Control

variable {E F I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- A recorded instrument allows a separate continuation for each outcome. -/
def branch (A : Channel I E F) (p : I → F → ℝ) (x : E) := ∑ i, p i (A.A i x)

def lift (K : Type) [Fintype K] (A : Channel I E F) : Channel I (Ref K E) (Ref K F) :=
  ⟨fun i => amplify (A.A i), amplify_total A⟩

lemma branch_good (A : Channel I E F) {p : I → F → ℝ} (hp : ∀ i, Good (p i)) :
    Good (branch A p) := by
  have h : Form (branch A p) := by
    rw [show branch A p = ∑ i, fun x => p i (A.A i x) by ext x; simp [branch, Finset.sum_apply]]
    apply Finset.sum_induction _ Form (fun _ _ a b => a.add b)
    · exact ⟨ℂ, inferInstance, inferInstance, inferInstance, 0, by simp⟩
    · exact fun i _ => (hp i).form.comp (A.A i)
  exact ⟨h.effect (fun x => (sum_le_sum (s := univ) fun i _ =>
    (hp i).le (A.A i x)).trans_eq (A.total x)), h⟩

end Quantum.Control
