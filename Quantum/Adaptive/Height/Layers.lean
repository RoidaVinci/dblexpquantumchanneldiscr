import Quantum.Adaptive.Height.HeightUpper
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

noncomputable section
open Finset Set
namespace Quantum.Height

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

def tail (H : Submodule ℂ E) : E →ₗ[ℂ] E := LinearMap.id - H.starProjection.toLinearMap

lemma tail_mem (H : Submodule ℂ E) (x : E) : x - tail H x ∈ H := by
  change x - (x - H.starProjection x) ∈ H
  rw [sub_sub_cancel]
  exact H.starProjection_apply_mem x

lemma tail_zero {H : Submodule ℂ E} {x : E} (h : x ∈ H) : tail H x = 0 :=
  sub_eq_zero.mpr (Submodule.starProjection_eq_self_iff.mpr h).symm

/-- Only grades below `j` are needed to control the component outside layer `j`. -/
lemma layer_cost (A B : Space E F) {h j : ℕ} (hj : j ≤ h) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ x : E,
      t^j * ‖tail (level A B j) x‖^2 ≤ C*t*weight (grade (A := A) (B := B) (h := h)) left t x := by
  let a : Row A B h → E →ₗ[ℂ] F := fun i => if grade i < j then left i else 0
  have kill (x : E) (v : stack a x = 0) : tail (level A B j) x = 0 := by
    apply tail_zero
    apply basis_kernel x hj
    intro i hi
    have k : a i x = 0 := congrArg (fun u => u.ofLp i) v
    simpa only [a,if_pos hi] using k
  obtain ⟨C,p,q⟩ := factor_estimate _ _ kill
  refine ⟨C,p,fun t ht x => ?_⟩
  have b := mul_le_mul_of_nonneg_left (q x) (pow_nonneg ht.1 j)
  rw [stack_sq,mul_left_comm] at b
  refine b.trans ?_
  rw [mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ p.le
  unfold weight
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  by_cases e : grade i < j
  · simp only [a,if_pos e,← mul_assoc,← pow_succ']
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht.1 ht.2 e) (sq_nonneg _)
  · simp only [a,if_neg e,LinearMap.zero_apply,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,mul_zero]
    have p' := ht.1
    positivity

/-- A common family of weighted row estimates controls every layer through `h`. -/
theorem layers_weighted (A B : Space E F) (h : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ x : E, ∀ j ≤ h,
      t^j * ‖tail (level A B j) x‖^2 ≤ D*t*weight (grade (A := A) (B := B) (h := h)) left t x := by
  choose C p q using fun j : Fin (h+1) => layer_cost A B (Nat.le_of_lt_succ j.isLt)
  have a : 0 ≤ ∑ j, C j := sum_nonneg fun j _ => (p j).le
  refine ⟨1 + ∑ j, C j,by linarith,fun t ht x j hj => ?_⟩
  let u : Fin (h+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  have b : C u ≤ ∑ j, C j := single_le_sum (fun i _ => (p i).le) (mem_univ u)
  exact (q u t ht x).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith) ht.1) (weight_nn _ _ ht.1 _))

set_option maxHeartbeats 700000 in
/-- The squared distance between the probes controls all transverse masses,
without requiring that the last layer be zero. -/
theorem layer_distance (A B : Space E F) (h : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Fintype K] (x y : K → E) (δ : ℝ),
      δ ∈ Icc (0:ℝ) 1 → feasible A B δ x y → ∀ j ≤ h,
      δ^j * mass (tail (level A B j) ∘ x) ≤ C * mass (x-y) := by
  let I := Row A B h
  let a : I → E →ₗ[ℂ] F := left
  let b : I → E →ₗ[ℂ] F := right
  let g : I → ℕ := grade
  obtain ⟨C,cp,ce⟩ := weight_diff g a b triangular
  obtain ⟨D,dp,de⟩ := layers_weighted A B h
  obtain ⟨G,gp,ge⟩ := weight_upper g b
  let r := 4*C+1
  have rp : 1 ≤ r := by unfold r; linarith
  have rpos : 0 < r := by linarith
  refine ⟨r^h*(D*(4*G)),by positivity,?_⟩
  intro K ft x y δ hδ f j hj
  let t := δ/r
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hδ.1 rpos.le,(div_le_one rpos).mpr (hδ.2.trans rp)⟩
  have e : t*r = δ := div_mul_cancel₀ δ rpos.ne'
  have td : t ≤ δ := div_le_self hδ.1 rp
  have α := weighted_angle hδ.1 f g a b (fun i => (lifted i).property.1)
    (fun i => (lifted i).property.2.1) ht.1
  have loc (i : K) : 2*weight g (a-b) t (x i)+2*weight g b t (x i-y i) ≤
      δ/2*weight g a t (x i)+2*G*‖x i-y i‖^2 := by
    have v : 4*C*t ≤ δ := by unfold r at e; linarith [ht.1]
    linarith only [ce t ht (x i),ge t ht (x i-y i),
      mul_le_mul_of_nonneg_right v (weight_nn g a ht.1 (x i))]
  have m := α.trans (sum_le_sum (s := univ) fun i _ => loc i)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at m
  have upper : t*(∑ i, weight g a t (x i)) ≤ 4*G*mass (x-y) := by
    refine le_trans (mul_le_mul_of_nonneg_right td (sum_nonneg fun i _ => weight_nn g a ht.1 (x i))) ?_
    simp only [mass,Pi.sub_apply]
    linarith only [m]
  have lower := sum_le_sum (s := univ) fun i _ => de t ht (x i) j hj
  rw [← mul_sum,← mul_sum,mul_assoc D] at lower
  calc
    _ = r^j*(t^j * mass (tail (level A B j) ∘ x)) := by rw [← e,mul_pow]; ring
    _ ≤ r^h*(D*(4*G*mass (x-y))) := mul_le_mul (pow_le_pow_right₀ rp hj)
      (lower.trans (mul_le_mul_of_nonneg_left upper dp.le))
      (mul_nonneg (pow_nonneg ht.1 _) (mass_nn _)) (pow_nonneg rpos.le _)
    _ = _ := by ring

theorem tails (A B : Space E F) (d : ℕ) (M : ℝ) (p : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Fintype K] (x y : K → E) (δ : ℝ),
      δ ∈ Ioc (0:ℝ) 1 → feasible A B δ x y → mass (x-y) ≤ M*δ^(d+1) →
      ∀ j ≤ d+1, mass (tail (level A B j) ∘ x) ≤ C*δ^(d+1-j) := by
  obtain ⟨C,c,u⟩ := layer_distance A B (d+1)
  refine ⟨C*M,by positivity,?_⟩
  intro K ft x y δ hδ f a j hj
  apply le_of_mul_le_mul_left _ (pow_pos hδ.1 j)
  refine (u K x y δ (Ioc_subset_Icc_self hδ) f j hj).trans ?_
  refine (mul_le_mul_of_nonneg_left a c.le).trans_eq ?_
  rw [mul_left_comm (δ^j),← pow_add,Nat.add_sub_of_le hj]
  ring

end Quantum.Height
