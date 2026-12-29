import Quantum.Adaptive.Geometry.EndpointBasis

noncomputable section
open Finset Set
open scoped InnerProductSpace ComplexConjugate
namespace Quantum.Height

variable {E F I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

lemma decision_join {s : ℝ} (hs : 0 ≤ s) (u v : I → E) (x y : J → E) (T : E →ₗ[ℂ] E) :
    decision (join s u x) (join s v y) T = s * decision u v T + decision x y T := by
  simp only [decision,LinearMap.coe_mk,AddHom.coe_mk,dot_sum,Function.comp_apply,join,
    Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,← mul_assoc,← sq,← Complex.ofReal_pow,Real.sq_sqrt hs,← mul_sum]

lemma decision_blocks (X : J → K → E) (Y : K → E) (c : J → ℂ) (T : E →ₗ[ℂ] E) :
    decision (fun z : J × K => X z.1 z.2) (fun z => c z.1 • Y z.2) T =
      ∑ j, c j * decision (X j) Y T := by
  simp only [decision,LinearMap.coe_mk,AddHom.coe_mk,dot_sum,Function.comp_apply,
    Fintype.sum_prod_type,map_smul,inner_smul_right,mul_sum]

lemma blocks_mass_bound (Y : K → E) {c : J → ℂ} {C : J → ℝ} (bound : ∀ j, ‖c j‖ ≤ C j) :
    mass (fun z : J × K => c z.1 • Y z.2) ≤ ∑ j, C j ^ 2 * mass Y := by
  simp only [mass,Fintype.sum_prod_type,norm_smul,mul_pow,mul_sum]
  exact sum_le_sum fun j _ => sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (bound j) 2) (sq_nonneg _)

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] {A B : Space E F}

/-- Normalizing the cross-span residuals by `s` gives uniformly bounded
coordinates. Their direct sum realizes the negative residual, with no
contribution to the input overlap. Scaling both probes by `√s` below
therefore costs only order `s` in squared norm. -/
theorem correction (e : LinearMap.id ∉ crossSpan A B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ (I : Type) (_ : Fintype I) (x y : I → E),
      mass x = 1 → mass y = 1 → feasible A B (1-s) x y →
      ∃ (K : Type) (_ : Fintype K) (u v : K → E), mass u + mass v ≤ C ∧
        decision u v LinearMap.id = 0 ∧
        ∀ T ∈ crossSpan A B, s * decision u v T + decision x y T = 0 := by
  let S := crossSpan A B
  let D := Module.finBasis ℂ S
  let Y := (Module.finBasis ℂ E : Fin (Module.finrank ℂ E) → E)
  obtain ⟨X,a,b⟩ := correcting_basis S e
  let U := fun z : Fin (Module.finrank ℂ S) × Fin (Module.finrank ℂ E) => X z.1 z.2
  choose C c bound using fun j => cross_residual (A := A) (B := B) (D j).property
  refine ⟨mass U + ∑ j, C j ^ 2 * mass Y,
    add_nonneg (mass_nn _) (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (mass_nn _)),
    fun s hs I _ x y mx my f => ?_⟩
  let r := fun j => -decision x y (D j).val / (s:ℂ)
  let V := fun z : Fin (Module.finrank ℂ S) × Fin (Module.finrank ℂ E) => r z.1 • Y z.2
  have p (j) : ‖r j‖ ≤ C j := by
    rw [show r j = _ from rfl,norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,
      div_le_iff₀ hs]
    exact bound j s hs.le I _ x y mx my f
  have z : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have d (T : E →ₗ[ℂ] E) : decision U V T = ∑ j, r j * decision (X j) Y T :=
    decision_blocks X Y r T
  refine ⟨_,inferInstance,U,V,add_le_add le_rfl (blocks_mass_bound Y p),?_,fun T hT => ?_⟩
  · rw [d]
    exact sum_eq_zero fun j _ => mul_eq_zero_of_right _ (a j)
  · let W : S := ⟨T,hT⟩
    have w : ∑ j, (D.repr W j) * decision x y (D j).val = decision x y T := by
      have k := congrArg (decision x y) (congrArg S.subtype (D.sum_repr W))
      simp only [map_sum,map_smul,smul_eq_mul] at k
      exact k
    rw [d,mul_sum,← w,← sum_add_distrib]
    apply sum_eq_zero
    intro j _
    have q : decision (X j) Y T = D.repr W j := b W j
    rw [q]
    unfold r
    field_simp
    ring

end Quantum.Height
