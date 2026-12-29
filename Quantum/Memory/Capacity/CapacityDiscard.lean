import Quantum.Memory.Capacity.CapacityDicke

noncomputable section
open Finset Quantum.Sharing
namespace Quantum.Capacity

variable {A : Type} {m : ℕ}

def SymmetricKernel (L : Kernel A (Word Bool m)) := ∀ i j w w' v v',
  ones m w = ones m w' → ones m v = ones m v' → L i j w v = L i j w' v'

theorem dicke_symmetric (m : ℕ) : SymmetricKernel (dickeJoint m) := by
  intro i j w w' v v' a b
  have aw : label w = label w' := Fin.ext a
  have bv : label v = label v' := Fin.ext b
  simp only [dickeJoint,kraus,dicke,aw,bv]

theorem SymmetricKernel.tail {L : Kernel A (Word Bool (m+1))} (h : SymmetricKernel L) :
    SymmetricKernel (second (B := Bool) (C := Word Bool m) L) := by
  intro i j w w' v v' a b
  apply sum_congr rfl
  intro x _
  exact h i j (x,w) (x,w') (x,v) (x,v') (congrArg (· + x.toNat) a) (congrArg (· + x.toNat) b)

theorem SymmetricKernel.swap {L : Kernel A (Word Bool (m+2))} (h : SymmetricKernel L) :
    first (B := Bool) (C := Word Bool m) (second (B := Bool) (C := Word Bool (m+1)) L) =
    first (B := Bool) (C := Word Bool (m+1)) L := by
  funext i j x y
  change (∑ w : Word Bool m, ∑ z : Bool, L i j (z,x,w) (z,y,w)) =
    ∑ p : Bool × Word Bool m, L i j (x,p) (y,p)
  rw [sum_comm,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro w _
  exact h i j (z,x,w) (x,z,w) (z,y,w) (y,z,w) (Nat.add_right_comm _ _ _) (Nat.add_right_comm _ _ _)

theorem SymmetricKernel.all {L : Kernel A (Word Bool (m+1))} (h : SymmetricKernel L) :
    AllMarginals (first (B := Bool) (C := Word Bool m) L) (m+1) L := by
  induction m with
  | zero => exact ⟨rfl,trivial⟩
  | succ m ih =>
    refine ⟨rfl,?_⟩
    have a := ih h.tail
    rw [h.swap] at a
    exact a

/-- The fixed memory with `m+1` receivers. Retain the first qubit of the
Dicke embedding and discard all `m` others. -/
def discard (m : ℕ) : Kernel (Fin (m+2)) Bool :=
  first (B := Bool) (C := Word Bool m) (dickeJoint (m+1))

theorem discard_shareable (m : ℕ) : Shareable (m+1) (discard m) :=
  ⟨dickeJoint (m+1),dicke_channel _,(dicke_symmetric (m+1)).all⟩

theorem discard_quantum_capacity (m : ℕ) (hm : 1 ≤ m) : quantumCapacity (discard m) = 0 :=
  (discard_shareable m).zero_capacity (by omega)

end Quantum.Capacity
