import Quantum.Adaptive.Physical.PhysicalMarginals

noncomputable section
open Finset Quantum.Sharing Quantum.Capacity
open scoped InnerProductSpace ComplexConjugate
namespace Quantum.Physical

variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def rotate (W : I → B → ℂ) : Kernel B I := fun b c i j => W i b * conj (W j c)

lemma rotate_channel (X : OrthonormalBasis I ℂ H) (Y : OrthonormalBasis B ℂ H) :
    channel (rotate (Sharing.overlap X Y)) := by
  classical
  refine ⟨⟨Unit,inferInstance,fun b i _ => Sharing.overlap X Y i b,?_⟩,?_⟩
  · funext b c i j; simp [rotate,kraus]
  · intro b c
    simp only [rotate,Sharing.overlap,inner_conj_symm]
    rw [show (∑ i, ⟪X i,Y b⟫_ℂ * ⟪Y c,X i⟫_ℂ) = ⟪Y c,Y b⟫_ℂ from
      (sum_congr rfl (fun _ _ => mul_comm _ _)).trans (X.sum_inner_mul_inner _ _)]
    by_cases h : b = c <;> simp [orthonormal_iff_ite.mp Y.orthonormal,h,Ne.symm]

omit [Fintype I] [Fintype B] in
lemma rotate_uses (W : I → B → ℂ) (m : ℕ) :
    uses (rotate W) m = rotate (tensor W m) := by
  induction m with
  | zero => funext i j x y; simp [uses,rotate,tensor]
  | succ m ih =>
    change parallel (rotate W) (uses (rotate W) m) = rotate (kron W (tensor W m))
    rw [ih]
    funext i j x y
    simp only [parallel,rotate,kron,map_mul]
    ring

lemma spectral (X : OrthonormalBasis I ℂ H) (Y : OrthonormalBasis B ℂ H) (x : H) :
    applyM (Sharing.overlap X Y) (coords Y x) = coords X x := by
  funext i
  simp only [coords,applyM,Sharing.overlap,OrthonormalBasis.repr_apply_apply,Y.sum_inner_mul_inner]

/-- Composition of arbitrary product-basis changes, entry by entry. -/
lemma tensor_comp (X : OrthonormalBasis I ℂ H) (Y : OrthonormalBasis J ℂ H)
    (Z : OrthonormalBasis B ℂ H) (m : ℕ) (a : Word I m) (c : Word B m) :
    ∑ b, tensor (Sharing.overlap X Y) m a b * tensor (Sharing.overlap Y Z) m b c =
      tensor (Sharing.overlap X Z) m a c := by
  induction m with
  | zero =>
    change (∑ _ : Unit, (1:ℂ) * 1) = 1
    simp
  | succ m ih =>
    change I × Word I m at a
    change B × Word B m at c
    change (∑ b : J × Word J m,
      kron (Sharing.overlap X Y) (tensor (Sharing.overlap X Y) m) a b *
      kron (Sharing.overlap Y Z) (tensor (Sharing.overlap Y Z) m) b c) =
      kron (Sharing.overlap X Z) (tensor (Sharing.overlap X Z) m) a c
    rw [Fintype.sum_prod_type]
    unfold kron
    have s : Sharing.overlap X Z a.1 c.1 = ∑ j, Sharing.overlap X Y a.1 j *
        Sharing.overlap Y Z j c.1 := (Y.sum_inner_mul_inner _ _).symm
    rw [s,← ih a.2 c.2,Capacity.expand]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    ring

lemma tensor_apply (X : OrthonormalBasis I ℂ H) (Y : OrthonormalBasis J ℂ H)
    (Z : OrthonormalBasis B ℂ H) (m : ℕ) (u : Word B m → ℂ) :
    applyM (tensor (Sharing.overlap X Y) m) (applyM (tensor (Sharing.overlap Y Z) m) u) =
      applyM (tensor (Sharing.overlap X Z) m) u := by
  funext i
  simp only [applyM,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,tensor_comp]

lemma tensor_id (X : OrthonormalBasis I ℂ H) (m : ℕ) (u : Word I m → ℂ) :
    applyM (tensor (Sharing.overlap X X) m) u = u := by
  classical
  induction m with
  | zero =>
    change Unit → ℂ at u
    change applyM (fun _ _ : Unit => 1) u = u
    funext i; simp [applyM]
  | succ m ih =>
    change I × Word I m → ℂ at u
    change applyM (kron (Sharing.overlap X X) (tensor (Sharing.overlap X X) m)) u = u
    funext i
    simp only [applyM,Fintype.sum_prod_type,kron,Sharing.overlap,
      orthonormal_iff_ite.mp X.orthonormal,ite_mul,zero_mul,one_mul]
    rw [sum_eq_single i.1]
    · simpa [applyM,Sharing.overlap] using congrFun (ih (fun j => u (i.1,j))) i.2
    · intro b _ h; simp [Ne.symm h]
    · simp

lemma adjoint_sum (W : I → B → ℂ) (u : B → ℂ) (v : I → ℂ) :
    (∑ i, conj (applyM W u i) * v i) = ∑ b, conj (u b) * applyM (rev W) v b := by
  simp only [applyM,rev,map_sum,map_mul,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

/-- Both spectral bases are free. The joint output may be entangled. -/
theorem tensor_dot (X : OrthonormalBasis I ℂ H) (Y : OrthonormalBasis J ℂ H)
    (Z : OrthonormalBasis B ℂ H) (m : ℕ) (u v : Word B m → ℂ) :
    dot (tensor (Sharing.overlap X Y) m) (applyM (tensor (Sharing.overlap X Z) m) u)
        (applyM (tensor (Sharing.overlap Y Z) m) v) = ∑ b, conj (u b) * v b := by
  have r : rev (Sharing.overlap X Z) = Sharing.overlap Z X := by
    funext i j; exact inner_conj_symm _ _
  rw [dot,tensor_apply,adjoint_sum,← tensor_rev,r,tensor_apply,tensor_id]

end Quantum.Physical
