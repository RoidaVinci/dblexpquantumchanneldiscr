import Quantum.Adaptive.Geometry.GainContinuity

noncomputable section
open Finset Set
open scoped InnerProductSpace ComplexConjugate
namespace Quantum.Height

variable {E F I : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ E]

lemma vec_image_bound (a : E →ₗ[ℂ] F) (x : I → E) (h : mass x = 1) :
    ‖vec (a ∘ x)‖ ≤ ‖LinearMap.toContinuousLinearMap a‖ := by
  let L := LinearMap.toContinuousLinearMap a
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [vec_mass]
  have u : mass (a ∘ x) ≤ ‖L‖^2 * mass x := by
    unfold mass
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm (x i)) 2
  simpa only [h,mul_one] using u

variable [FiniteDimensional ℂ F] {A B : Space E F}

theorem cross_residual {T : E →ₗ[ℂ] E} (hT : T ∈ crossSpan A B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → ∀ (I : Type) (_ : Fintype I) (x y : I → E),
      mass x = 1 → mass y = 1 → feasible A B (1-s) x y → ‖decision x y T‖ ≤ C*s := by
  unfold crossSpan at hT
  induction hT using Submodule.span_induction with
  | mem T h =>
    obtain ⟨⟨a,b⟩,rfl⟩ := h
    let x₀ := ‖LinearMap.toContinuousLinearMap a.val‖
    let y₀ := ‖LinearMap.toContinuousLinearMap b.val‖
    refine ⟨x₀*y₀,mul_nonneg (norm_nonneg _) (norm_nonneg _),fun s hs I _ x y u v f => ?_⟩
    have l := (support_test (by linarith : 1-s ≤ 1) x y).mp f
    rw [sub_sub_cancel] at l
    have q : ‖dot (a.val ∘ x) (b.val ∘ y)‖ ≤ s*‖vec (a.val ∘ x)‖*‖vec (b.val ∘ y)‖ :=
      l _ ⟨a.val,a.property,rfl⟩ _ ⟨b.val,b.property,rfl⟩
    rw [decision_cross]
    refine q.trans ?_
    rw [mul_comm (x₀*y₀),← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (vec_image_bound _ _ u) hs)
      (vec_image_bound _ _ v) (norm_nonneg _) (mul_nonneg hs (norm_nonneg _))
  | zero => exact ⟨0,le_rfl,fun _ _ _ _ _ _ _ _ _ => by simp⟩
  | add T U _ _ a b =>
    obtain ⟨C,c,p⟩ := a
    obtain ⟨D,d,q⟩ := b
    refine ⟨C+D,add_nonneg c d,fun s hs I _ x y u v f => ?_⟩
    rw [map_add,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (p s hs I _ x y u v f) (q s hs I _ x y u v f))
  | smul z T _ a =>
    obtain ⟨C,c,p⟩ := a
    refine ⟨‖z‖*C,mul_nonneg (norm_nonneg _) c,fun s hs I _ x y u v f => ?_⟩
    rw [map_smul,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (p s hs I _ x y u v f) (norm_nonneg _)

/-- A dual coordinate system on the cross span, with zero value on the
identity. Each coordinate has a fixed representation by a pair of probes. -/
theorem correcting_basis (S : Space E E) (e : LinearMap.id ∉ S) :
    ∃ X : Fin (Module.finrank ℂ S) → Fin (Module.finrank ℂ E) → E,
      (∀ j, decision (X j) (Module.finBasis ℂ E) LinearMap.id = 0) ∧
      ∀ T : S, ∀ j, decision (X j) (Module.finBasis ℂ E) T.val =
        (Module.finBasis ℂ S).repr T j := by
  obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective S.subtype
    (LinearMap.ker_eq_bot.mpr S.injective_subtype)
  obtain ⟨f,hf,z⟩ := Submodule.exists_le_ker_of_notMem e
  let G := fun j => ((Module.finBasis ℂ S).coord j).comp r
  let D := fun j => G j - (G j LinearMap.id / f LinearMap.id) • f
  choose X hX using fun j => represent (D j)
  refine ⟨X,fun j => ?_,fun T j => ?_⟩
  · rw [hX]
    simp only [D,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hf,sub_self]
  · have h : f T.val = 0 := z T.property
    have t : r T.val = T := LinearMap.congr_fun hr T
    rw [hX]
    simp only [D,G,LinearMap.sub_apply,LinearMap.smul_apply,h,smul_zero,sub_zero,
      LinearMap.comp_apply,t,Module.Basis.coord_apply]

end Quantum.Height
