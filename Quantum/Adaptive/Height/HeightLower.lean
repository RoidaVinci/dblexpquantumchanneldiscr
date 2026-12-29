import Quantum.Adaptive.Height.Weighted
import Quantum.Examples.FlagDetector.Test

noncomputable section
open Finset Set
open scoped InnerProductSpace
namespace Quantum.Height
variable {I K E F : Type} [Fintype I] [Fintype K] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def mass (x : K → E) := ∑ j, ‖x j‖^2

/-- Squared-norm version of the homogeneous support test. The two operators
can be independently scaled and rephased inside their complex subspaces. -/
def feasible (A B : Space E F) (δ : ℝ) (x y : K → E) :=
  ∀ a ∈ A, ∀ b ∈ B, δ*(mass (a ∘ x)+mass (b ∘ y)) ≤ mass (a ∘ x - b ∘ y)

lemma distance (a b : E →ₗ[ℂ] F) (x y : E) :
    ‖a x-b y‖^2 ≤ 2*‖(a-b) x‖^2+2*‖b (x-y)‖^2 := by
  have h := Qubit.norm_pair (a x-b y) (b x-b y)
  rw [sub_sub_sub_cancel_right] at h
  rw [map_sub]
  exact h

lemma weighted_angle {A B : Space E F} {δ : ℝ} (p : 0 ≤ δ) {x y : K → E} (h : feasible A B δ x y)
    (g : I → ℕ) (a b : I → E →ₗ[ℂ] F) (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ B)
    {t : ℝ} (ht : 0 ≤ t) :
    δ*(∑ j, weight g a t (x j)) ≤
    ∑ j, (2*weight g (a-b) t (x j)+2*weight g b t (x j-y j)) := by
  simp only [weight,mul_sum,← sum_add_distrib]
  rw [sum_comm,sum_comm (s := (univ : Finset K)) (t := (univ : Finset I))]
  apply sum_le_sum
  intro i _
  have e := h _ (ha i) _ (hb i)
  have l : δ*mass (a i ∘ x) ≤ mass (a i ∘ x - b i ∘ y) := by
    have b0 : 0 ≤ mass (b i ∘ y) := sum_nonneg fun _ _ => sq_nonneg _
    linarith [mul_nonneg p b0]
  have r := mul_le_mul_of_nonneg_left l (pow_nonneg ht (g i))
  simp only [mass,mul_sum,Function.comp_apply,Pi.sub_apply] at r
  simp only [mul_left_comm δ (t ^ g i)]
  refine r.trans (sum_le_sum fun j _ => ?_)
  have m := mul_le_mul_of_nonneg_left (distance (a i) (b i) (x j) (y j)) (pow_nonneg ht (g i))
  simp only [Pi.sub_apply]
  linarith only [m]

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

set_option maxHeartbeats 750000 in
theorem height_lower {A B : Space E F} {d : ℕ} (h : level A B (d+1) = ⊥) :
    ∃ M : ℝ, 0 < M ∧ ∀ (K : Type) [Fintype K] (x y : K → E) (δ : ℝ),
    δ ∈ Icc (0:ℝ) 1 → feasible A B δ x y → δ^(d+1)*mass x ≤ M*mass (x-y) := by
  let I := Row A B (d+1)
  let a : I → E →ₗ[ℂ] F := left
  let b : I → E →ₗ[ℂ] F := right
  let g : I → ℕ := grade
  obtain ⟨C,cp,ce⟩ := weight_diff g a b triangular
  obtain ⟨D,dp,de⟩ := weight_lower g a d (fun i => Nat.le_of_lt_succ i.1.isLt) (separate h)
  obtain ⟨G,gp,ge⟩ := weight_upper g b
  let r := 4*C+1
  have rp : 0 < r := by unfold r; positivity
  refine ⟨r^d*D*(4*G),by positivity,?_⟩
  intro K ft x y δ hδ f
  obtain ⟨p,q⟩ := hδ
  let t := δ/r
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg p rp.le,(div_le_one rp).mpr (by unfold r; linarith)⟩
  have e : t*r = δ := div_mul_cancel₀ δ rp.ne'
  have h₀ := weighted_angle p f g a b (fun i => (lifted i).property.1)
    (fun i => (lifted i).property.2.1) ht.1
  have loc (j : K) : 2*weight g (a-b) t (x j)+2*weight g b t (x j-y j) ≤
      δ/2*weight g a t (x j)+2*G*‖x j-y j‖^2 := by
    have v : 4*C*t ≤ δ := by unfold r at e; linarith [ht.1]
    linarith only [ce t ht (x j),ge t ht (x j-y j),
      mul_le_mul_of_nonneg_right v (weight_nn g a ht.1 (x j))]
  have m := h₀.trans (sum_le_sum (s := univ) fun j _ => loc j)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at m
  have low := sum_le_sum (s := univ) fun j _ => de t ht (x j)
  rw [← mul_sum,← mul_sum] at low
  have mid : δ*(∑ j, weight g a t (x j)) ≤ 4*G*mass (x-y) := by
    simp only [mass,Pi.sub_apply]
    linarith only [m]
  have l : δ*t^d*mass x ≤ D*(4*G*mass (x-y)) := by
    unfold mass
    unfold mass at mid
    linarith only [mul_le_mul_of_nonneg_left low p,mul_le_mul_of_nonneg_left mid dp.le]
  calc
    _ = r^d*(δ*t^d*mass x) := by rw [pow_succ,← e,mul_pow]; ring
    _ ≤ r^d*(D*(4*G*mass (x-y))) := mul_le_mul_of_nonneg_left l (pow_nonneg rp.le d)
    _ = _ := by ring

end Quantum.Height
