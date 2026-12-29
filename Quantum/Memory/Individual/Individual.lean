import Quantum.Foundations.Gram

noncomputable section
open Real Set
open scoped InnerProductSpace
namespace Quantum.Individual

variable {I E F : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

structure Channel (I E F : Type) [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] where
  A : I → E →ₗ[ℂ] F
  total : ∀ x, ∑ i, ‖A i x‖^2 = ‖x‖^2

abbrev Q := Double ℂ

lemma extQ {x y : Q} (a : x.fst = y.fst) (b : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext a b)

def base : Q := both 1 0
def near (v : ℝ) : Q := both (v:ℂ) (↑(√(1-v^2)):ℂ)

lemma base_unit : ‖base‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [base]

lemma near_unit {v : ℝ} (hv : v ∈ Ico (0:ℝ) 1) : ‖near v‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  have l : 0 ≤ 1-v^2 := by nlinarith [hv.1,hv.2]
  simp [near,sq_abs,Real.sq_sqrt l]

lemma near_cross {v : ℝ} (hv : v ∈ Ico (0:ℝ) 1) : ‖⟪base,near v⟫_ℂ‖ = v := by
  simp [base,near,both,abs_of_nonneg hv.1]

theorem disjoint_of_angle {U V : Submodule ℂ F} {s : ℝ} (hs : s < 1) (h : Angle s U V) :
    Disjoint U V := by
  apply Submodule.disjoint_def.mpr
  intro x u v
  by_contra nx
  have e := h x u x v
  simp [inner_self_eq_norm_sq_to_K] at e
  linarith [mul_lt_mul_of_pos_right hs (sq_pos_of_pos (norm_pos_iff.mpr nx))]

end Quantum.Individual
