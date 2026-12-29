import Quantum.Foundations.Gram
import Mathlib.Analysis.InnerProductSpace.Positive

noncomputable section
open Real Set
open scoped InnerProductSpace ComplexConjugate
namespace Quantum.Conversion
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

abbrev Wide (E : Type) (m : ℕ) := WithLp 2 (E × EuclideanSpace ℂ (Fin m))

def pad (m : ℕ) : E →ₗᵢ[ℂ] Wide E m where
  toFun x := WithLp.toLp 2 (x,0)
  map_add' := by intros; apply WithLp.ofLp_injective 2; simp
  map_smul' := by intros; apply WithLp.ofLp_injective 2; simp
  norm_map' := by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp

def amplitudes {m : ℕ} (u : Fin m → E) : E →ₗ[ℂ] EuclideanSpace ℂ (Fin m) where
  toFun x := WithLp.toLp 2 (fun i => ⟪u i,x⟫_ℂ)
  map_add' := by intros; ext i; simp [inner_add_right]
  map_smul' := by intros; ext i; simp [inner_smul_right]

lemma complete_contraction [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (C : E →L[ℂ] F) (h : ∀ x, ‖C x‖ ≤ ‖x‖) :
    ∃ m : ℕ, ∃ J : E →ₗᵢ[ℂ] Wide F m, ∀ x, (J x).ofLp.1 = C x := by
  let _ := FiniteDimensional.complete ℂ E
  let _ := FiniteDimensional.complete ℂ F
  let D := (1 : E →L[ℂ] E) - (ContinuousLinearMap.adjoint C).comp C
  have form (x : E) : ⟪D x,x⟫_ℂ = ((‖x‖^2-‖C x‖^2 : ℝ):ℂ) := by
    simp [D,inner_sub_left,ContinuousLinearMap.adjoint_inner_left,inner_self_eq_norm_sq_to_K]
  have hd : D.IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff_complex]
    intro x
    rw [form]
    exact ⟨rfl,sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (h x) 2)⟩
  obtain ⟨m,u,du⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp hd
  have norm (x : E) : ‖amplitudes u x‖^2 = ‖x‖^2-‖C x‖^2 := by
    apply Complex.ofReal_injective
    rw [← form,du,sum_apply,sum_inner,PiLp.norm_sq_eq_of_L2,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [InnerProductSpace.rankOne_apply,inner_smul_left,Complex.conj_mul',Complex.ofReal_pow]
    rfl
  refine ⟨m,{toFun := fun x => WithLp.toLp 2 (C x,amplitudes u x), map_add' := ?_,
             map_smul' := ?_,norm_map' := ?_},fun x => rfl⟩
  · intros; apply WithLp.ofLp_injective 2; simp
  · intros; apply WithLp.ofLp_injective 2; simp
  · intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖C x‖^2 + ‖amplitudes u x‖^2 = ‖x‖^2
    rw [norm]; ring

variable [FiniteDimensional ℂ E]

lemma scaled_projection {U V : Submodule ℂ E} {s : ℝ} (hs : 0 ≤ s) (h : Angle s U V) :
    ∃ C : V →L[ℂ] E, (∀ y, ‖C y‖ ≤ ‖y‖) ∧
      ∀ x : U, ∀ y : V, (s:ℂ)*⟪(x:E),C y⟫_ℂ = ⟪(x:E),(y:E)⟫_ℂ := by
  by_cases z : s = 0
  · subst s
    refine ⟨0,by simp,fun x y => ?_⟩
    have e := h x x.property y y.property
    simp at e
    simp [e]
  have sp := hs.lt_of_ne (Ne.symm z)
  refine ⟨(s:ℂ)⁻¹ • (U.starProjection.comp V.subtypeL),fun y => ?_,fun x y => ?_⟩
  · let v := U.orthogonalProjectionOnto (y:E)
    have a := h v v.property y y.property
    rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left v (y:E)] at a
    change ‖⟪v,v⟫_ℂ‖ ≤ s*‖v‖*‖y‖ at a
    simp [inner_self_eq_norm_sq_to_K] at a
    change ‖v‖^2 ≤ s*‖v‖*‖y‖ at a
    change ‖(s:ℂ)⁻¹ • (v:E)‖ ≤ ‖y‖
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs,inv_mul_le_iff₀ sp]
    change ‖v‖ ≤ s*‖y‖
    rcases (norm_nonneg v).eq_or_lt with e|p
    · rw [← e]; positivity
    · apply le_of_mul_le_mul_left _ p; linarith
  · change (s:ℂ)*⟪(x:E),(s:ℂ)⁻¹ • (U.orthogonalProjectionOnto (y:E):E)⟫_ℂ = _
    rw [inner_smul_right,← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast z),one_mul]
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left x (y:E)

theorem environments {U V : Submodule ℂ E} {s : ℝ} (hs : 0 ≤ s) (h : Angle s U V) :
    ∃ m : ℕ, ∃ A : U →ₗᵢ[ℂ] Wide E m, ∃ B : V →ₗᵢ[ℂ] Wide E m,
      ∀ x : U, ∀ y : V, (s:ℂ)*⟪A x,B y⟫_ℂ = ⟪(x:E),(y:E)⟫_ℂ := by
  obtain ⟨C,hc,c⟩ := scaled_projection hs h
  obtain ⟨m,J,j⟩ := complete_contraction C hc
  refine ⟨m,(pad m).comp U.subtypeₗᵢ,J,fun x y => ?_⟩
  change (s:ℂ)*⟪WithLp.toLp 2 ((x:E), (0:EuclideanSpace ℂ (Fin m))),J y⟫_ℂ = _
  rw [WithLp.prod_inner_apply,j]
  simpa using c x y

def ray (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : F →ₗᵢ[ℂ] Double F where
  toFun x := both ((s:ℂ) • x) ((↑(√(1-s^2)):ℂ) • x)
  map_add' := by intros; apply WithLp.ofLp_injective 2; simp [both,smul_add]
  map_smul' := by
    intro a x
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact smul_comm (s:ℂ) a x
    · exact smul_comm (↑(√(1-s^2)):ℂ) a x
  norm_map' := by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have h : 0 ≤ 1-s^2 := by nlinarith [hs.1,hs.2]
    change ‖both ((s:ℂ) • x) ((↑(√(1-s^2)):ℂ) • x)‖^2 = ‖x‖^2
    rw [both_norm,norm_smul,norm_smul,mul_pow,mul_pow]
    simp [sq_abs,Real.sq_sqrt h]
    ring

lemma dot_ray {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (x y : F) :
    ⟪injectFirst x,ray s hs y⟫_ℂ = (s:ℂ)*⟪x,y⟫_ℂ := by
  change ⟪both x 0, both ((s:ℂ) • y) _⟫_ℂ = _
  rw [both_inner,inner_zero_left,add_zero,inner_smul_right]

omit [FiniteDimensional ℂ E] in
def Converts (U V : Submodule ℂ E) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : Prop :=
  ∃ (m : ℕ) (A : U →ₗᵢ[ℂ] Wide E m) (B : V →ₗᵢ[ℂ] Wide E m)
    (T : E →ₗᵢ[ℂ] Double (Wide E m)),
    (∀ x : U, T x = injectFirst (A x)) ∧ (∀ y : V, T y = ray s hs (B y))

theorem support_conversion (U V : Submodule ℂ E) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    Converts U V s hs ↔ Angle s U V := by
  constructor
  · rintro ⟨m,A,B,T,ta,tb⟩ x hx y hy
    let u : U := ⟨x,hx⟩
    let v : V := ⟨y,hy⟩
    rw [← T.inner_map_map,show T x = _ from ta u,show T y = _ from tb v,dot_ray,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hs.1
    exact (norm_inner_le_norm (𝕜 := ℂ) (A u) (B v)).trans_eq (by rw [A.norm_map,B.norm_map];rfl)
  · intro h
    obtain ⟨m,A,B,dot⟩ := environments hs.1 h
    let j : E →ₗᵢ[ℂ] Double (Wide E m) := injectFirst.comp (pad m)
    let f : (U × V) →ₗ[ℂ] Double (Wide E m) :=
      { toFun := fun z => j ((z.1:E)+(z.2:E))
        map_add' := by intros; simp; abel
        map_smul' := by intros; simp [smul_add] }
    let g : (U × V) →ₗ[ℂ] Double (Wide E m) :=
      { toFun := fun z => injectFirst (A z.1) + ray s hs (B z.2)
        map_add' := by intros; simp; abel
        map_smul' := by intros; simp [smul_add] }
    have eq (z : U × V) : ‖f z‖ = ‖g z‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      change ‖j ((z.1:E)+(z.2:E))‖^2 = ‖injectFirst (A z.1)+ray s hs (B z.2)‖^2
      rw [j.norm_map,@norm_add_sq ℂ,@norm_add_sq ℂ,dot_ray,dot,
        LinearIsometry.norm_map,LinearIsometry.norm_map,LinearIsometry.norm_map,LinearIsometry.norm_map]
      rfl
    obtain ⟨R,e⟩ := realize f g eq
    exact ⟨m,A,B,R.comp j,fun x => by simpa [f,g] using e (x,0),
      fun y => by simpa [f,g] using e (0,y)⟩

end Quantum.Conversion
