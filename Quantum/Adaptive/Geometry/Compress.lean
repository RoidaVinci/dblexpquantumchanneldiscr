import Quantum.Adaptive.Height.Progress

noncomputable section
open Finset Set InnerProductSpace
open scoped InnerProductSpace ComplexConjugate
namespace Quantum.Height
variable {E F I J : Type} [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def density (x : I → E) := ∑ i, rankOne ℂ (x i) (x i)

lemma density_form (x : I → E) (v : E) :
    ⟪density x v,v⟫_ℂ = ↑(∑ i, ‖⟪x i,v⟫_ℂ‖^2) := by
  rw [density,_root_.sum_apply,sum_inner,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [rankOne_apply,inner_smul_left,Complex.conj_mul',Complex.ofReal_pow]

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- Use all eigenvalues, including zeros, to keep the reference size fixed. -/
lemma factor_density (x : I → E) :
    ∃ z : Fin (Module.finrank ℂ E) → E, density x = density z := by
  have h : (density x).IsPositive :=
    ContinuousLinearMap.isPositive_sum _ (fun _ _ => isPositive_rankOne_self _)
  let a (i : Fin (Module.finrank ℂ E)) :=
    ((h.isSymmetric.eigenvalues rfl i).sqrt : ℂ) • h.isSymmetric.eigenvectorBasis rfl i
  have act (i : Fin (Module.finrank ℂ E)) :
      (h.isSymmetric.eigenvalues rfl i : ℂ) • h.isSymmetric.eigenvectorBasis rfl i =
      density x (h.isSymmetric.eigenvectorBasis rfl i) :=
    (h.isSymmetric.apply_eigenvectorBasis rfl i).symm
  refine ⟨a,ContinuousLinearMap.ext fun v => ?_⟩
  change density x v = (∑ i, rankOne ℂ (a i) (a i)) v
  simp_rw [_root_.sum_apply,rankOne_apply,a,inner_smul_left,smul_smul,mul_assoc,
    Complex.conj_ofReal,mul_comm (⟪_,_⟫_ℂ),← mul_assoc,← Complex.ofReal_mul,
    ← Real.sqrt_mul (h.toLinearMap.nonneg_eigenvalues rfl _),
    Real.sqrt_mul_self (h.toLinearMap.nonneg_eigenvalues rfl _),mul_comm _ (⟪_,_⟫_ℂ),
    ← smul_eq_mul,smul_assoc,act,← map_smul,← map_sum,
    ← OrthonormalBasis.repr_apply_apply,OrthonormalBasis.sum_repr]

lemma density_mass {x : I → E} {y : J → E} (eq : density x = density y) (a : E →ₗ[ℂ] F) :
    mass (a ∘ x) = mass (a ∘ y) := by
  let B := stdOrthonormalBasis ℂ F
  simp only [mass,Function.comp_apply,← B.sum_sq_norm_inner_left,← LinearMap.adjoint_inner_right]
  rw [sum_comm,sum_comm (s := (univ : Finset J))]
  apply sum_congr rfl
  intro i _
  apply Complex.ofReal_injective
  rw [← density_form,← density_form,eq]

abbrev Size (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  Fin (Module.finrank ℂ (Double E))

theorem reference_size : Fintype.card (Size E) = 2 * Module.finrank ℂ E := by
  rw [Fintype.card_fin,(WithLp.linearEquiv 2 ℂ (E × E)).finrank_eq,Module.finrank_prod,two_mul]

theorem compress {A B : Space E F} {δ : ℝ} {x y : I → E} (h : feasible A B δ x y) :
    ∃ u v : Size E → E, mass u = mass x ∧ mass v = mass y ∧ mass (u-v) = mass (x-y) ∧
      feasible A B δ u v := by
  obtain ⟨z,e⟩ := factor_density (fun i => both (x i) (y i))
  let P := WithLp.fstₗ 2 ℂ E E
  let Q := WithLp.sndₗ 2 ℂ E E
  refine ⟨P ∘ z,Q ∘ z,(density_mass e P).symm,(density_mass e Q).symm,
    (density_mass e (P-Q)).symm,?_⟩
  intro a ha b hb
  exact (congrArg₂ (fun r t : ℝ => δ*(r+t)) (density_mass e.symm (a.comp P))
    (density_mass e.symm (b.comp Q))).le.trans ((h a ha b hb).trans_eq
      (density_mass e (a.comp P-b.comp Q)))

end Quantum.Height
