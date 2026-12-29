import Quantum.Memory.Sharing.SharingChannel

noncomputable section
open Finset Filter Topology
open scoped ComplexConjugate InnerProductSpace
namespace Quantum.Sharing

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def dot (W : I → J → ℂ) (x : I → ℂ) (y : J → ℂ) : ℂ := ∑ i, conj (x i) * applyM W y i

lemma flat_nn (x : I → ℂ) : 0 ≤ flat x := by
  apply sum_nonneg
  intro i _
  exact mul_nonneg zero_le_one (sq_nonneg _)

lemma contraction_sq {W : I → J → ℂ} {t : ℝ} (ht : 0 < t)
    (h : ∀ x y, 2*cross W x y ≤ t*(flat x + flat y)) (y : J → ℂ) :
    flat (applyM W y) ≤ t^2*flat y := by
  have b : Block (fun _ => t) (fun _ => t) W := by
    intro x y
    rw [energy_const,energy_const,← mul_add]
    exact h x y
  have e := b.weighted (fun i => ht) y
  rw [← sum_div,div_le_iff₀ ht,energy_const] at e
  simp only [flat,energy,one_mul] at *
  linarith only [e]

lemma dot_contract {W : I → J → ℂ} {t : ℝ} (ht : 0 < t)
    (h : ∀ x y, 2*cross W x y ≤ t*(flat x + flat y)) (x : I → ℂ) (y : J → ℂ) :
    ‖dot W x y‖ ≤ t*Real.sqrt (flat x)*Real.sqrt (flat y) := by
  have e : ‖dot W x y‖ ≤ ∑ i, ‖x i‖ * ‖applyM W y i‖ := by
    unfold dot
    simpa only [norm_mul,Complex.norm_conj] using norm_sum_le univ (fun i => conj (x i) * applyM W y i)
  refine e.trans ?_
  apply (sq_le_sq₀ (sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (show 0 ≤ t*Real.sqrt (flat x)*Real.sqrt (flat y) by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (flat_nn x),Real.sq_sqrt (flat_nn y)]
  have u := sum_mul_sq_le_sq_mul_sq univ (fun i => ‖x i‖) (fun i => ‖applyM W y i‖)
  refine u.trans ?_
  have v := mul_le_mul_of_nonneg_left (contraction_sq ht h y) (flat_nn x)
  simp only [flat,energy,one_mul] at *
  linarith only [v]

theorem dot_power {W : I → J → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ x y, 2*cross W x y ≤ t*(flat x + flat y)) (m : ℕ)
    (x : Word I m → ℂ) (y : Word J m → ℂ) :
    ‖dot (tensor W m) x y‖ ≤ t^m*Real.sqrt (flat x)*Real.sqrt (flat y) := by
  have u : ∀ r : ℝ, t < r → ‖dot (tensor W m) x y‖ ≤
      r^m*Real.sqrt (flat x)*Real.sqrt (flat y) := by
    intro r hr
    have p := ht.trans_lt hr
    refine dot_contract (pow_pos p m) (power_angle p ?_ m) x y
    intro l z
    exact (h l z).trans (mul_le_mul_of_nonneg_right hr.le (add_nonneg (flat_nn l) (flat_nn z)))
  have l : Tendsto (fun r : ℝ => r^m*Real.sqrt (flat x)*Real.sqrt (flat y))
      (𝓝[>] t) (𝓝 (t^m*Real.sqrt (flat x)*Real.sqrt (flat y))) :=
    ((continuous_id.pow m).mul_const _ |>.mul_const _).continuousWithinAt
  exact ge_of_tendsto l (eventually_mem_nhdsWithin.mono u)

def subOverlap {U V : Submodule ℂ E} (A : OrthonormalBasis I ℂ U)
    (B : OrthonormalBasis J ℂ V) (i : I) (j : J) : ℂ :=
  ⟪(A i : E),(B j : E)⟫_ℂ

lemma sub_cross {U V : Submodule ℂ E} (A : OrthonormalBasis I ℂ U)
    (B : OrthonormalBasis J ℂ V) (x : I → ℂ) (y : J → ℂ) :
    (⟪(synth A x).val,(synth B y).val⟫_ℂ).re = cross (subOverlap A B) x y := by
  rw [synth_sum,synth_sum,Submodule.coe_sum,Submodule.coe_sum,sum_inner]
  simp only [cross,applyM,subOverlap,Submodule.coe_smul_of_tower,inner_sum,inner_smul_left,
    inner_smul_right,Complex.re_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [mul_comm (y j),mul_assoc]

/-- Support angles multiply on tensor powers, including entangled vectors
and orthogonal subspaces. Coefficient arrays range over the entire products. -/
theorem support_power {U V : Submodule ℂ E} (A : OrthonormalBasis I ℂ U)
    (B : OrthonormalBasis J ℂ V) {t : ℝ} (ht : 0 ≤ t) (h : Angle t U V) (m : ℕ)
    (x : Word I m → ℂ) (y : Word J m → ℂ) :
    ‖dot (tensor (subOverlap A B) m) x y‖ ≤ t^m*Real.sqrt (flat x)*Real.sqrt (flat y) := by
  apply dot_power ht
  intro l r
  have a := (Complex.re_le_norm _).trans (h _ (synth A l).property _ (synth B r).property)
  rw [sub_cross,Submodule.norm_coe,Submodule.norm_coe] at a
  rw [← synth_norm A,← synth_norm B]
  linarith [mul_nonneg ht (sq_nonneg (‖synth A l‖-‖synth B r‖))]

theorem records {z : K → ℂ} {p q : K → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hp : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 ≤ q k)
    (h : ∀ k, ‖z k‖ ≤ t*Real.sqrt (p k)*Real.sqrt (q k)) :
    ‖∑ k, z k‖ ≤ t*Real.sqrt (∑ k, p k)*Real.sqrt (∑ k, q k) := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => h k).trans ?_)
  simp only [mul_assoc,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ ht
  apply (sq_le_sq₀ (sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  have e := sum_mul_sq_le_sq_mul_sq univ (fun k => Real.sqrt (p k)) (fun k => Real.sqrt (q k))
  simp only [Real.sq_sqrt (hp _),Real.sq_sqrt (hq _)] at e
  rw [mul_pow,Real.sq_sqrt (sum_nonneg fun k _ => hp k),Real.sq_sqrt (sum_nonneg fun k _ => hq k)]
  exact e

end Quantum.Sharing
