import Quantum.Adaptive.Geometry.ProbeAngle
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
open Finset Set
open scoped InnerProductSpace ComplexConjugate
namespace Quantum.Height
variable {E F I : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def dot (x y : I → E) : ℂ := ⟪vec x,vec y⟫_ℂ
lemma dot_sum (x y : I → E) : dot x y = ∑ i, ⟪x i,y i⟫_ℂ := PiLp.inner_apply _ _

def decision (x y : I → E) : (E →ₗ[ℂ] E) →ₗ[ℂ] ℂ where
  toFun a := dot x (a ∘ y)
  map_add' := by intros; simp [dot_sum,inner_add_right,sum_add_distrib]
  map_smul' := by intros; simp [dot_sum,inner_smul_right,mul_sum]

lemma decision_id (x y : I → E) : decision x y LinearMap.id = dot x y := rfl

variable [FiniteDimensional ℂ E]

def columns (y : I → E) : (E →ₗ[ℂ] E) →ₗ[ℂ] Ref I E := applied y

theorem represent (f : (E →ₗ[ℂ] E) →ₗ[ℂ] ℂ) :
    ∃ x : Fin (Module.finrank ℂ E) → E, decision x (Module.finBasis ℂ E) = f := by
  let B := Module.finBasis ℂ E
  let V := Ref (Fin (Module.finrank ℂ E)) E
  let C := columns (B : Fin (Module.finrank ℂ E) → E)
  have inj : Function.Injective C := by
    intro a b h
    apply B.ext
    exact fun i => congrArg (fun z => z.ofLp i) h
  obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective C (LinearMap.ker_eq_bot.mpr inj)
  let _ := FiniteDimensional.complete ℂ V
  let z := (InnerProductSpace.toDual ℂ V).symm (LinearMap.toContinuousLinearMap (f.comp r))
  refine ⟨z.ofLp,?_⟩
  ext a
  change ⟪z,C a⟫_ℂ = f a
  unfold z
  rw [InnerProductSpace.toDual_symm_apply]
  exact congrArg f (LinearMap.congr_fun hr a)

variable [FiniteDimensional ℂ F]

def crossSpan (A B : Space E F) : Space E E := Submodule.span ℂ (Set.range
  fun z : A × B => (LinearMap.adjoint z.1.val).comp z.2.val)

lemma decision_cross (x y : I → E) (a b : E →ₗ[ℂ] F) :
    decision x y ((LinearMap.adjoint a).comp b) = dot (a ∘ x) (b ∘ y) := by
  simp [decision,dot_sum,LinearMap.adjoint_inner_right]

theorem orthogonal_seed {A B : Space E F} (h : LinearMap.id ∉ crossSpan A B) :
    ∃ x y : Fin (Module.finrank ℂ E) → E, dot x y = 1 ∧
    ∀ a ∈ A, ∀ b ∈ B, dot (a ∘ x) (b ∘ y) = 0 := by
  obtain ⟨f,ne,k⟩ := Submodule.exists_le_ker_of_notMem h
  obtain ⟨x,hx⟩ := represent ((f LinearMap.id)⁻¹ • f)
  refine ⟨x,Module.finBasis ℂ E,?_,fun a ha b hb => ?_⟩
  · rw [← decision_id,hx,LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ ne]
  · have e : f ((LinearMap.adjoint a).comp b) = 0 :=
      k (Submodule.subset_span ⟨(⟨a,ha⟩,⟨b,hb⟩),rfl⟩)
    rw [← decision_cross,hx,LinearMap.smul_apply,e,smul_zero]

theorem no_seed {A B : Space E F} (h : LinearMap.id ∈ crossSpan A B)
    {x y : I → E} (e : ∀ a ∈ A, ∀ b ∈ B, dot (a ∘ x) (b ∘ y) = 0) : dot x y = 0 := by
  have k : crossSpan A B ≤ LinearMap.ker (decision x y) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,b⟩,rfl⟩
    change decision x y ((LinearMap.adjoint a.val).comp b.val) = 0
    rw [decision_cross]
    exact e _ a.property _ b.property
  exact k h

end Quantum.Height
