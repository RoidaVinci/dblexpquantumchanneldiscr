import Quantum.Memory.Examples.MemoryExamplesSymmetric

noncomputable section
open Finset Quantum.Sharing Quantum.Capacity
open scoped ComplexConjugate Classical
namespace Quantum.Individual.Examples

variable {A B I : Type} [Fintype B] [Fintype I]
  (u : A → I → ℂ) (v : I → B → ℂ)

/-- Given the classical measurement outcome k, prepare one fresh copy of
its prescribed state for every recipient. -/
def copies (m : ℕ) : Kernel A (Word B m) :=
  kraus (fun i w k => u i k * prodAmp (v k) m w)

variable (hv : ∀ k, ∑ b, v k b * conj (v k b) = 1)

include hv in
lemma copies_first (m : ℕ) : first (B:=B) (C:=Word B m) (copies u v (m+1)) =
    kraus (fun i b j => u i j * v j b) := by
  funext i j x y
  change (∑ w : Word B m, ∑ k, (u i k * (v k x * prodAmp (v k) m w)) *
    conj (u j k * (v k y * prodAmp (v k) m w))) = _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  calc
    _ = (u i k * v k x * conj (u j k * v k y)) *
          ∑ w, prodAmp (v k) m w * conj (prodAmp (v k) m w) := by
            rw [mul_sum]
            exact sum_congr rfl fun _ _ => by simp only [map_mul]; ring
    _ = _ := by rw [product_dot,hv,one_pow,mul_one]

include hv in
lemma copies_second (m : ℕ) : second (B:=B) (C:=Word B m) (copies u v (m+1)) = copies u v m := by
  funext i j x y
  change (∑ b : B, ∑ k, (u i k * (v k b * prodAmp (v k) m x)) *
    conj (u j k * (v k b * prodAmp (v k) m y))) = _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  calc
    _ = (u i k * prodAmp (v k) m x * conj (u j k * prodAmp (v k) m y)) *
          ∑ b, v k b * conj (v k b) := by
            rw [mul_sum]
            exact sum_congr rfl fun _ _ => by simp only [map_mul]; ring
    _ = _ := by rw [hv,mul_one]

include hv in
lemma copies_all (m : ℕ) : AllMarginals (kraus (fun i b j => u i j * v j b)) m (copies u v m) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    refine ⟨copies_first u v hv m,?_⟩
    rw [copies_second u v hv]
    exact ih

include hv in
theorem prepare_shareable (h : channel (kraus (fun i b j => u i j * v j b))) (m : ℕ) :
    Shareable m (kraus (fun i b j => u i j * v j b)) := by
  have valid (n : ℕ) : channel (copies u v (n+1)) := by
    apply channel_of_first (B:=B) (C:=Word B n)
    · exact ⟨I,inferInstance,_,rfl⟩
    · rwa [copies_first u v hv]
  refine ⟨copies u v m,?_,copies_all u v hv m⟩
  rw [← copies_second u v hv m]
  exact channel.second (B:=B) (C:=Word B m) (valid m)

end Quantum.Individual.Examples
