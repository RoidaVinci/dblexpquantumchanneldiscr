import Quantum.Memory.Sharing.Sharing
import Quantum.Examples.FlagDetector.Line

noncomputable section
open Finset
open scoped ComplexConjugate InnerProductSpace
open Quantum.Qubit
namespace Quantum.Sharing

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def overlap (A : OrthonormalBasis I ℂ E) (B : OrthonormalBasis J ℂ E) (i : I) (j : J) :=
  ⟪A i,B j⟫_ℂ

def synth (A : OrthonormalBasis I ℂ E) (x : I → ℂ) := A.repr.symm (WithLp.toLp 2 x)

lemma synth_sum (A : OrthonormalBasis I ℂ E) (x : I → ℂ) :
    synth A x = ∑ i, x i • A i := (A.sum_repr_symm (WithLp.toLp 2 x)).symm

lemma synth_norm (A : OrthonormalBasis I ℂ E) (x : I → ℂ) : ‖synth A x‖^2 = flat x := by
  rw [synth,LinearIsometryEquiv.norm_map,PiLp.norm_sq_eq_of_L2]
  simp [flat,energy]

lemma synth_cross (A : OrthonormalBasis I ℂ E) (B : OrthonormalBasis J ℂ E)
    (x : I → ℂ) (y : J → ℂ) :
    (⟪synth A x,synth B y⟫_ℂ).re = cross (overlap A B) x y := by
  rw [synth_sum,synth_sum,sum_inner]
  simp only [cross,applyM,overlap,inner_sum,inner_smul_left,inner_smul_right,
    Complex.re_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [mul_comm (y j),mul_assoc]

theorem overlap_unit (A : OrthonormalBasis I ℂ E) (B : OrthonormalBasis J ℂ E) :
    UnitBlock (overlap A B) := by
  intro x y
  change _ ≤ flat x + flat y
  rw [← synth_norm A,← synth_norm B,← synth_cross]
  have e := sq_nonneg ‖synth A x-synth B y‖
  rw [@norm_sub_sq ℂ] at e
  change 0 ≤ ‖synth A x‖^2 - 2 * (⟪synth A x,synth B y⟫_ℂ).re + ‖synth B y‖^2 at e
  linarith

/-- Spectral coordinates for a nonnegative error effect. Different outcomes may
have different bases. -/
structure Diagonal (I : Type) [Fintype I] (p : E → ℝ) where
  basis : OrthonormalBasis I ℂ E
  cost : I → ℝ
  nn : ∀ i, 0 ≤ cost i
  spec : ∀ x, p (synth basis x) = energy cost x

/-- Finite Kraus coordinates of the joint extension, in the respective
spectral bases. The last two identities are equality of the total of the m
marginal error expectations to m times the observed single-output error. -/
structure Extension (K : Type) [Fintype K] {p q : E → ℝ} (A : Diagonal I p) (B : Diagonal J q)
    (m : ℕ) (f g : F → ℝ) where
  left : F → K → Word I m → ℂ
  right : F → K → Word J m → ℂ
  norm₀ : ∀ x, ∑ k, flat (left x k) = ‖x‖^2
  norm₁ : ∀ y, ∑ k, flat (right y k) = ‖y‖^2
  gram : ∀ x y, ∑ k, cross (tensor (overlap A.basis B.basis) m) (left x k) (right y k) =
    (⟪x,y⟫_ℂ).re
  marginal₀ : ∀ x, ∑ k, energy (total A.cost 0 m) (left x k) = (m:ℝ)*f x
  marginal₁ : ∀ y, ∑ k, energy (total B.cost 0 m) (right y k) = (m:ℝ)*g y

theorem Extension.pull {p q : E → ℝ} {A : Diagonal I p} {B : Diagonal J q}
    {m : ℕ} {f g : F → ℝ} (D : Extension K A B m f g)
    {t C : ℝ} (ht : 0 < t) (tu : t ≤ 1) (hc : 0 ≤ C) (h : Line t C p q) :
    Line (t^m) (charge t m * C * m) f g := by
  have localBound : ∀ x y, 2*cross (overlap A.basis B.basis) x y ≤
      t*(flat x + flat y) + C*(energy A.cost x + energy B.cost y) := by
    intro x y
    simpa only [synth_norm,synth_cross,A.spec,B.spec] using
      h (synth A.basis x) (synth B.basis y)
  intro x y
  have e := sum_le_sum (s := univ) fun k _ => error_tensor (overlap_unit A.basis B.basis)
    ht tu hc A.nn B.nn localBound m (D.left x k) (D.right y k)
  simp only [sum_add_distrib,← mul_sum,D.gram,D.norm₀,D.norm₁,D.marginal₀,D.marginal₁] at e
  linarith only [e]

/-- Summing over a finite classical instrument preserves the line exactly.
Each branch may have its own continuation and sharing channel. -/
theorem instrument {t C : ℝ} (T : K → F → E) (p q : K → E → ℝ)
    (mass : ∀ x, ∑ k, ‖T k x‖^2 = ‖x‖^2)
    (gram : ∀ x y, ∑ k, (⟪T k x,T k y⟫_ℂ).re = (⟪x,y⟫_ℂ).re)
    (h : ∀ k, Line t C (p k) (q k)) :
    Line t C (fun x => ∑ k, p k (T k x)) (fun y => ∑ k, q k (T k y)) := by
  intro x y
  have e := sum_le_sum (s := univ) fun k _ => h k (T k x) (T k y)
  simpa only [sum_add_distrib,← mul_sum,gram,mass] using e

end Quantum.Sharing
