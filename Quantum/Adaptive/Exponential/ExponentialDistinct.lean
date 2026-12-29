import Quantum.Adaptive.Exponential.ExponentialProbe

noncomputable section
open Finset Real Set Quantum.Individual Quantum.Sharing Quantum.Height
open scoped InnerProductSpace ComplexConjugate
namespace Quantum.General

variable {E F I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {A : Channel I E F} {B : Channel J E F}

/-- Schrödinger action. Distinctness refers to these maps, so equivalent
Kraus representations are always identified. -/
def channelAction (A : Channel I E F) (X : E →ₗ[ℂ] E) : F →ₗ[ℂ] F :=
  ∑ i, (A.A i).comp (X.comp (LinearMap.adjoint (A.A i)))

def born (A : Channel I E F) (x : E) (y : F) := ∑ i, ‖⟪y,A.A i x⟫_ℂ‖^2

def pulled (A : Channel I E F) (y : F) : E →ₗ[ℂ] E where
  toFun x := ∑ i, ⟪y,A.A i x⟫_ℂ • LinearMap.adjoint (A.A i) y
  map_add' := by intros; simp [inner_add_right,add_smul,sum_add_distrib]
  map_smul' := by intros; simp [inner_smul_right,smul_sum,mul_smul]

lemma born_pulled (A : Channel I E F) (x : E) (y : F) :
    ⟪pulled A y x,x⟫_ℂ = (born A x y : ℂ) := by
  simp only [pulled,LinearMap.coe_mk,AddHom.coe_mk,sum_inner,inner_smul_left,
    LinearMap.adjoint_inner_left,Complex.conj_mul',born,Complex.ofReal_sum,Complex.ofReal_pow]

lemma trace_pulled (A : Channel I E F) (X : E →ₗ[ℂ] E) (y : F) (R : OrthonormalBasis L ℂ E) :
    ⟪channelAction A X y,y⟫_ℂ = ∑ j, ⟪X (pulled A y (R j)), R j⟫_ℂ := by
  simp only [channelAction,pulled,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.coe_mk,
    AddHom.coe_mk,map_sum,map_smul,sum_inner,inner_smul_left,← LinearMap.adjoint_inner_left,
    inner_conj_symm]
  rw [sum_comm (s := (univ : Finset L))]
  apply sum_congr rfl
  intro i _
  conv_lhs => rw [← LinearMap.adjoint_inner_right]
  simpa only [LinearMap.adjoint_inner_left,mul_comm] using (R.sum_inner_mul_inner (X (LinearMap.adjoint (A.A i) y))
    (LinearMap.adjoint (A.A i) y)).symm

theorem action_eq_of_born (h : ∀ x y, born A x y = born B x y) :
    channelAction A = channelAction B := by
  have e (y : F) : pulled A y = pulled B y := by
    apply (ext_inner_map _ _).mp
    intro x
    rw [born_pulled,born_pulled,h]
  funext X
  apply (ext_inner_map _ _).mp
  intro y
  let R := stdOrthonormalBasis ℂ E
  rw [trace_pulled A X y R,trace_pulled B X y R,e]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma born_scale (A : Channel I E F) (x : E) (y : F) (a b : ℂ) :
    born A (a • x) (b • y) = (‖b‖^2*‖a‖^2)*born A x y := by
  simp only [born,map_smul,inner_smul_left,inner_smul_right,norm_mul,RCLike.norm_conj,mul_pow,
    mul_assoc,mul_sum,mul_left_comm]

theorem born_separate (h : channelAction A ≠ channelAction B) :
    ∃ x : E, ∃ y : F, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ born A x y ≠ born B x y := by
  have k : ¬ ∀ x y, born A x y = born B x y := fun p => h (action_eq_of_born p)
  push Not at k
  obtain ⟨x,y,e⟩ := k
  have nx : x ≠ 0 := by intro z; apply e; simp [z,born]
  have ny : y ≠ 0 := by intro z; apply e; simp [z,born]
  refine ⟨(↑‖x‖:ℂ)⁻¹ • x,(↑‖y‖:ℂ)⁻¹ • y,by simp [norm_smul,norm_ne_zero_iff.mpr nx],
    by simp [norm_smul,norm_ne_zero_iff.mpr ny],?_⟩
  rw [born_scale,born_scale]
  exact mul_right_injective₀ (by simp [nx,ny]) |>.ne e

def singleRef (x : E) : Ref Unit E := vec (fun _ => x)

omit [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] in
lemma single_norm (x : E) (h : ‖x‖ = 1) : ‖singleRef x‖ = 1 := by
  apply Qubit.sq_unit
  simp [singleRef,vec_mass,Height.mass,h]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma single_outcome (A : Channel I E F) (x : E) (y : F)
    (R : OrthonormalBasis L ℂ (Ref Unit F)) (i : L) (e : R i = singleRef y) :
    outcome A R (singleRef x) i = born A x y := by
  unfold outcome born
  apply sum_congr rfl
  intro j _
  change ‖R.repr (amplify (A.A j) (singleRef x)) i‖^2 = _
  rw [OrthonormalBasis.repr_apply_apply,e,PiLp.inner_apply,Fintype.sum_unique]
  rfl

lemma extend_unit {x : E} (h : ‖x‖ = 1) :
    ∃ (L : Type) (_ : Fintype L) (R : OrthonormalBasis L ℂ E) (i : L), R i = x := by
  have o : Orthonormal ℂ (Subtype.val : ({x} : Set E) → E) := by
    constructor
    · rintro ⟨y,hy⟩
      rw [Set.mem_singleton_iff] at hy
      exact hy.symm ▸ h
    · intro i j ne
      exact (ne (Subsingleton.elim _ _)).elim
  obtain ⟨u,R,s,e⟩ := o.exists_orthonormalBasis_extension
  exact ⟨u,inferInstance,R,⟨x,s (Set.mem_singleton x)⟩,by rw [e]⟩

theorem distinguishing_probe (h : channelAction A ≠ channelAction B) :
    ∃ (L : Type) (_ : Fintype L) (R : OrthonormalBasis L ℂ (Ref Unit F)) (x : Ref Unit E),
      ‖x‖ = 1 ∧ outcome A R x ≠ outcome B R x := by
  obtain ⟨x,y,hx,hy,ne⟩ := born_separate h
  obtain ⟨L,_,R,i,e⟩ := extend_unit (single_norm y hy)
  refine ⟨L,inferInstance,R,singleRef x,single_norm _ hx,?_⟩
  intro eq
  apply ne
  rw [← single_outcome A x y R i e,← single_outcome B x y R i e,eq]

end Quantum.General
