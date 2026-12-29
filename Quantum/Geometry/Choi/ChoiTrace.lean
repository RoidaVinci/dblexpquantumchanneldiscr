import Quantum.Geometry.Choi.ChoiSupport

noncomputable section
open Finset Set Quantum.Individual Quantum.Height
open scoped InnerProductSpace ComplexConjugate
namespace Quantum.Choi

variable {E F V I : Type} [Fintype I]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

abbrev Op (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] := Joint E F →L[ℂ] Joint E F

def probe (x : E) (y : F) : Joint E F :=
  vec (fun i => conj ((stdOrthonormalBasis ℂ E).repr x i) • y)

omit [FiniteDimensional ℂ F] in
lemma probe_dot (x : E) (y : F) (a : E →ₗ[ℂ] F) :
    ⟪probe x y,vectorize a⟫_ℂ = ⟪y,a x⟫_ℂ := by
  let B := stdOrthonormalBasis ℂ E
  rw [PiLp.inner_apply]
  conv_rhs => rw [← B.sum_repr x,map_sum,inner_sum]
  apply sum_congr rfl
  intro i _
  change ⟪conj (B.repr x i) • y,a (B i)⟫_ℂ = _
  rw [inner_smul_left,starRingEnd_self_apply,map_smul,inner_smul_right]

omit [FiniteDimensional ℂ F] in
lemma probe_norm (x : E) (y : F) : ‖probe x y‖^2 = ‖x‖^2*‖y‖^2 := by
  rw [probe,vec_mass]
  simp only [Height.mass,norm_smul,Complex.norm_conj,mul_pow,← sum_mul,
    OrthonormalBasis.repr_apply_apply,OrthonormalBasis.sum_sq_norm_inner_right]

/-- Quadratic form of the output partial trace evaluated on a conjugate input. -/
def partialTrace (T : Op E F) (x : E) :=
  ∑ j, quad T (probe x (stdOrthonormalBasis ℂ F j))

lemma partial_gram (a : I → E →ₗ[ℂ] F) (x : E) :
    partialTrace (gram (fun i => vectorize (a i))) x = ∑ i, ‖a i x‖^2 := by
  simp only [partialTrace,gram_quad,probe_dot]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (stdOrthonormalBasis ℂ F).sum_sq_norm_inner_right (a i x)

lemma partial_matrix (A : Channel I E F) (x : E) : partialTrace (matrix A) x = ‖x‖^2 :=
  (partial_gram A.A x).trans (A.total x)

def PSD (T : V →L[ℂ] V) := ∀ z, 0 ≤ quad T z

lemma matrix_psd (A : Channel I E F) : PSD (matrix A) := by
  intro z
  rw [matrix,gram_quad]
  exact sum_nonneg (fun _ _ => sq_nonneg _)

/-- The spectrahedral description is exact, with at most the dimension of
the joint input-output space many Kraus operators. -/
theorem exists_channel (T : Op E F) (s : T.toLinearMap.IsSymmetric) (p : PSD T)
    (tp : ∀ x, partialTrace T x = ‖x‖^2) : ∃ A : Channel (Index (Joint E F)) E F, matrix A = T := by
  obtain ⟨v,e⟩ := positive_gram T s p
  choose a ha using fun i => vectorize_surjective (v i)
  have k : gram (fun i => vectorize (a i)) = T := by simpa only [ha] using e
  have h (x : E) : ∑ i, ‖a i x‖^2 = ‖x‖^2 := by rw [← partial_gram,k,tp]
  exact ⟨⟨a,h⟩,k⟩

lemma quad_add (S T : V →L[ℂ] V) (x : V) : quad (S+T) x = quad S x + quad T x := by
  simp only [quad,add_apply,inner_add_right,Complex.add_re]

lemma quad_sub (S T : V →L[ℂ] V) (x : V) : quad (S-T) x = quad S x - quad T x := by
  simp only [quad,sub_apply,inner_sub_right,Complex.sub_re]

lemma quad_scale (T : V →L[ℂ] V) (r : ℝ) (x : V) : quad (r • T) x = r * quad T x := by
  rw [quad,smul_apply,← Complex.coe_smul,inner_smul_right,Complex.re_ofReal_mul]
  rfl

lemma partial_sub (S T : Op E F) (x : E) : partialTrace (S-T) x = partialTrace S x - partialTrace T x := by
  simp only [partialTrace,quad_sub,sum_sub_distrib]

lemma partial_add (S T : Op E F) (x : E) : partialTrace (S+T) x = partialTrace S x + partialTrace T x := by
  simp only [partialTrace,quad_add,sum_add_distrib]

lemma partial_scale (T : Op E F) (r : ℝ) (x : E) : partialTrace (r • T) x = r * partialTrace T x := by
  simp only [partialTrace,quad_scale,← mul_sum]

lemma symmetric_scale {T : V →L[ℂ] V} (s : T.toLinearMap.IsSymmetric) (r : ℝ) :
    (r • T).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪r • T x,y⟫_ℂ = ⟪x,r • T y⟫_ℂ
  rw [← Complex.coe_smul,← Complex.coe_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  exact congrArg (fun t : ℂ => (r : ℂ)*t) (s x y)

def center (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] : Op E F :=
  (Module.finrank ℂ F : ℝ)⁻¹ • ContinuousLinearMap.id ℂ _

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma center_quad (z : Joint E F) : quad (center E F) z = (Module.finrank ℂ F : ℝ)⁻¹ * ‖z‖^2 := by
  rw [center,quad_scale]
  exact congrArg (fun t : ℝ => (Module.finrank ℂ F : ℝ)⁻¹*t) (norm_sq_eq_re_inner (𝕜 := ℂ) z).symm

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma center_symm : (center E F).toLinearMap.IsSymmetric :=
  symmetric_scale (T := ContinuousLinearMap.id ℂ _) LinearMap.IsSymmetric.id _

variable [Nontrivial F]

omit [FiniteDimensional ℂ E] in
lemma center_strict {z : Joint E F} (hz : z ≠ 0) : 0 < quad (center E F) z := by
  rw [center_quad]
  have h : 0 < Module.finrank ℂ F := Module.finrank_pos
  exact mul_pos (by positivity) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz))

lemma center_trace (x : E) : partialTrace (center E F) x = ‖x‖^2 := by
  have h : 0 < Module.finrank ℂ F := Module.finrank_pos
  simp only [partialTrace,center_quad,probe_norm,(stdOrthonormalBasis ℂ F).orthonormal.norm_eq_one,
    one_pow,mul_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem center_channel : ∃ A : Channel (Index (Joint E F)) E F, matrix A = center E F ∧ Full A := by
  obtain ⟨A,e⟩ := exists_channel (center E F) center_symm
    (fun z => by rw [center_quad]; positivity) center_trace
  refine ⟨A,e,?_⟩
  rw [Full,support,e,LinearMap.range_eq_top,← LinearMap.injective_iff_surjective,← LinearMap.ker_eq_bot]
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  by_contra ne
  have z := center_strict ne
  rw [quad,show center E F x = 0 from hx,inner_zero_right,Complex.zero_re] at z
  exact lt_irrefl _ z

end Quantum.Choi
