import Quantum.Memory.Sharing.SharingEncode

noncomputable section
open Finset Real Set Quantum.Qubit Quantum.Conversion
open scoped InnerProductSpace ComplexConjugate
namespace Quantum.Sharing

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] {t : ℝ} {m : ℕ} {U V : Submodule ℂ E}

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S T : Submodule ℂ H}

def joint (D : Encode (t^m) S T F) (R : OrthonormalBasis K ℂ F) (A : OrthonormalBasis I ℂ E)
    (x y : E) (z : H) (j : K) := packet A x y m (R.repr (D.l z) j) (R.repr (D.r z) j)

lemma coef_gram (R : OrthonormalBasis K ℂ F) (x y : F) :
    ∑ j, conj (R.repr x j) * R.repr y j = ⟪x,y⟫_ℂ := by
  simp only [OrthonormalBasis.repr_apply_apply,inner_conj_symm,R.sum_inner_mul_inner]

lemma joint_gram (D : Encode (t^m) S T F) (R : OrthonormalBasis K ℂ F) (A : OrthonormalBasis I ℂ E)
    (B : OrthonormalBasis J ℂ E) {x y : E} (xy : Pair t x y) (u v : H) :
    ∑ j, dot (tensor (overlap A B) m) (joint D R A x y u j) (joint D R B x y v j) = ⟪u,v⟫_ℂ := by
  simp only [joint,packet_dot A B xy,sum_add_distrib,← sum_mul,coef_gram]
  rw [D.gram,Complex.ofReal_pow]

lemma joint_norm (D : Encode (t^m) S T F) (R : OrthonormalBasis K ℂ F) (A : OrthonormalBasis I ℂ E)
    {x y : E} (xy : Pair t x y) (u : H) :
    ∑ j, flat (joint D R A x y u j) = ‖u‖^2 := by
  have e := congrArg Complex.re (joint_gram D R A A xy u u)
  rw [Complex.re_sum,show (⟪u,u⟫_ℂ).re = ‖u‖^2 from (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm] at e
  simpa only [joint,packet_dot A A xy,packet_flat A xy] using e

/-- The same joint vector is expanded in the two spectral bases. Each Kraus
coordinate is a superposition of two symmetric product powers. -/
def symmetricExtension (D : Encode (t^m) S T F) (R : OrthonormalBasis K ℂ F)
    {a b : E → ℝ} (A : Diagonal I a) (B : Diagonal J b) {x y : E} (xy : Pair t x y)
    (ax : a x = 0) (by' : b y = 0) :
    Extension K A B m (fun u => a y*‖D.r u‖^2) (fun v => b x*‖D.l v‖^2) where
  left := joint D R A.basis x y
  right := joint D R B.basis x y
  norm₀ := joint_norm D R A.basis xy
  norm₁ := joint_norm D R B.basis xy
  gram := by
    intro u v
    have e := congrArg Complex.re (joint_gram D R A.basis B.basis xy u v)
    simpa only [Complex.re_sum,dot,cross] using e
  marginal₀ := by
    intro u
    simp only [joint,packet,A.cancel xy.left xy.right ax,← sum_mul,
      OrthonormalBasis.repr_apply_apply,R.sum_sq_norm_inner_right]
    ring
  marginal₁ := by
    intro u
    have e (j : K) : energy (total B.cost 0 m) (joint D R B.basis x y u j) =
        ‖R.repr (D.l u) j‖^2 * ((m:ℝ)*b x) := by
      rw [joint,packet,add_comm]
      exact B.cancel xy.right xy.left by' m _ _
    simp only [e,← sum_mul,OrthonormalBasis.repr_apply_apply,R.sum_sq_norm_inner_right]
    ring

end

end Quantum.Sharing
