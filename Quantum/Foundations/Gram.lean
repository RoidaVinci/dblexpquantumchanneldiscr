import Quantum.Foundations.Common
import Mathlib.Analysis.InnerProductSpace.ProdL2

noncomputable section
open scoped InnerProductSpace
namespace Quantum
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def combine (x y : E) : (ℂ × ℂ) →ₗ[ℂ] E where
  toFun z := z.1 • x + z.2 • y
  map_add' := by intros; simp [add_smul]; abel
  map_smul' := by intros; simp [smul_add, mul_smul]

lemma same_pair_norm (x y u v : E) (hx : ‖x‖ = ‖u‖) (hy : ‖y‖ = ‖v‖)
    (hi : ⟪x, y⟫_ℂ = ⟪u, v⟫_ℂ) (z : ℂ × ℂ) : ‖combine x y z‖ = ‖combine u v z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖z.1 • x + z.2 • y‖^2 = ‖z.1 • u + z.2 • v‖^2
  simp only [@norm_add_sq ℂ, norm_smul, inner_smul_left, inner_smul_right, hx, hy, hi]

/-- Extend a map on any finite-dimensional family, including a dependent family. -/
theorem realize [FiniteDimensional ℂ E] {V : Type} [AddCommGroup V] [Module ℂ V]
    (f g : V →ₗ[ℂ] E) (h : ∀ z, ‖f z‖ = ‖g z‖) :
    ∃ T : E →ₗᵢ[ℂ] E, ∀ z, T (f z) = g z := by
  obtain ⟨r,hr⟩ := LinearMap.exists_rightInverse_of_surjective f.rangeRestrict
    f.range_rangeRestrict
  have back (x : LinearMap.range f) : f (r x) = (x : E) :=
    congrArg Subtype.val (LinearMap.congr_fun hr x)
  let T : (LinearMap.range f) →ₗᵢ[ℂ] E :=
    { toLinearMap := g.comp r
      norm_map' := fun x => by
        change ‖g (r x)‖ = ‖x.val‖
        rw [← h, back] }
  refine ⟨T.extend, fun z => ?_⟩
  change T.extend (f.rangeRestrict z : E) = _
  rw [LinearIsometry.extend_apply]
  change g (r (f.rangeRestrict z)) = g z
  apply sub_eq_zero.mp
  rw [← map_sub, ← norm_eq_zero, ← h, map_sub, back]
  simp

theorem pair_isometry [FiniteDimensional ℂ E] (x y u v : E)
    (hx : ‖x‖ = ‖u‖) (hy : ‖y‖ = ‖v‖) (hi : ⟪x,y⟫_ℂ = ⟪u,v⟫_ℂ) :
    ∃ T : E →ₗᵢ[ℂ] E, T x = u ∧ T y = v := by
  obtain ⟨T,h⟩ := realize _ _ (same_pair_norm x y u v hx hy hi)
  exact ⟨T, by simpa [combine] using h (1,0), by simpa [combine] using h (0,1)⟩

abbrev Double (E : Type) := WithLp 2 (E × E)

def both (x y : E) : Double E := WithLp.toLp 2 (x,y)

omit [InnerProductSpace ℂ E] in
@[simp] theorem both_norm (x y : E) : ‖both x y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]; rfl

@[simp] theorem both_inner (x y u v : E) :
    ⟪both x y, both u v⟫_ℂ = ⟪x,u⟫_ℂ + ⟪y,v⟫_ℂ := by
  rw [WithLp.prod_inner_apply]; rfl

def injectFirst : E →ₗᵢ[ℂ] Double E where
  toFun x := both x 0
  map_add' := by intros; apply WithLp.ofLp_injective 2; simp [both]
  map_smul' := by intros; apply WithLp.ofLp_injective 2; simp [both]
  norm_map' := by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp

theorem split_pair [FiniteDimensional ℂ E] (x y a b c d : E)
    (hx : ‖x‖^2 = ‖a‖^2 + ‖b‖^2) (hy : ‖y‖^2 = ‖c‖^2 + ‖d‖^2)
    (hi : ⟪x,y⟫_ℂ = ⟪a,c⟫_ℂ + ⟪b,d⟫_ℂ) :
    ∃ T : E →ₗᵢ[ℂ] Double E, T x = both a b ∧ T y = both c d := by
  obtain ⟨T,hu,hv⟩ := pair_isometry (injectFirst x) (injectFirst y) (both a b) (both c d)
    (by apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp; simpa using hx)
    (by apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp; simpa using hy)
    (by rw [LinearIsometry.inner_map_map, both_inner]; exact hi)
  exact ⟨T.comp injectFirst, hu, hv⟩

end Quantum
