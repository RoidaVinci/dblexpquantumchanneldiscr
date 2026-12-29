import Quantum.Adaptive.Height.Height

noncomputable section
open Finset Set
namespace Quantum.Height
variable {I E F : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def stack (a : I → E →ₗ[ℂ] F) : E →ₗ[ℂ] PiLp 2 (fun _ : I => F) where
  toFun x := WithLp.toLp 2 (fun i => a i x)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

lemma stack_sq (a : I → E →ₗ[ℂ] F) (x : E) : ‖stack a x‖^2 = ∑ i, ‖a i x‖^2 :=
  PiLp.norm_sq_eq_of_L2 _ _

def weight (g : I → ℕ) (a : I → E →ₗ[ℂ] F) (t : ℝ) (x : E) :=
  ∑ i, t^(g i) * ‖a i x‖^2

lemma weight_nn (g : I → ℕ) (a : I → E →ₗ[ℂ] F) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    0 ≤ weight g a t x := sum_nonneg fun _ _ => by positivity

lemma weight_le (g : I → ℕ) (a : I → E →ₗ[ℂ] F) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (x : E) :
    weight g a t x ≤ ‖stack a x‖^2 := by
  rw [stack_sq]
  exact sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ ht.1 ht.2)

variable [FiniteDimensional ℂ F]

lemma earlier (g : I → ℕ) (a : I → E →ₗ[ℂ] F) (f : E →ₗ[ℂ] F) (l : ℕ)
    (kill : ∀ x, (∀ i, g i < l → a i x = 0) → f x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ x, t^l*‖f x‖^2 ≤ C*t*weight g a t x := by
  let b : I → E →ₗ[ℂ] F := fun i => if g i < l then a i else 0
  have h : ∀ x, stack b x = 0 → f x = 0 := by
    intro x hx
    apply kill
    intro i hi
    have e : b i x = 0 := congrArg (fun u => u.ofLp i) hx
    simpa [b,hi] using e
  obtain ⟨C,p,e⟩ := factor_estimate _ _ h
  refine ⟨C,p,fun t ht x => ?_⟩
  have u := mul_le_mul_of_nonneg_left (e x) (pow_nonneg ht.1 l)
  rw [stack_sq,mul_left_comm] at u
  refine u.trans ?_
  rw [mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ p.le
  unfold weight
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : g i < l
  · simp only [b,if_pos hi,← mul_assoc,← pow_succ']
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht.1 ht.2 hi) (sq_nonneg _)
  · simp only [b,if_neg hi,LinearMap.zero_apply,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,mul_zero]
    have p' := ht.1
    positivity

theorem weight_diff (g : I → ℕ) (a b : I → E →ₗ[ℂ] F)
    (tri : ∀ i x, (∀ j, g j < g i → a j x = 0) → a i x = b i x) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ x,
      weight g (a-b) t x ≤ C*t*weight g a t x := by
  choose c cp e using fun i => earlier g a (a i-b i) (g i)
    (fun x h => sub_eq_zero.mpr (tri i x h))
  have l : 0 ≤ ∑ i, c i := sum_nonneg fun i _ => (cp i).le
  refine ⟨(∑ i, c i)+1,by linarith,fun t ht x => ?_⟩
  have m := sum_le_sum (s := univ) fun i _ => e i t ht x
  rw [← sum_mul,← sum_mul] at m
  exact m.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) ht.1)
    (weight_nn g a ht.1 x))

theorem weight_lower (g : I → ℕ) (a : I → E →ₗ[ℂ] F) (d : ℕ) (hg : ∀ i, g i ≤ d)
    (inj : ∀ x, (∀ i, a i x = 0) → x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ x, t^d*‖x‖^2 ≤ C*weight g a t x := by
  have h : ∀ x, stack a x = 0 → LinearMap.id (R := ℂ) x = 0 := by
    intro x hx
    exact inj x fun i => congrArg (fun u => u.ofLp i) hx
  obtain ⟨C,p,e⟩ := factor_estimate _ _ h
  refine ⟨C,p,fun t ht x => ?_⟩
  have u := mul_le_mul_of_nonneg_left (e x) (pow_nonneg ht.1 d)
  rw [stack_sq,mul_left_comm,mul_sum] at u
  exact u.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht.1 ht.2 (hg i)) (sq_nonneg _)) p.le)

variable [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ F] in
theorem weight_upper (g : I → ℕ) (a : I → E →ₗ[ℂ] F) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ x, weight g a t x ≤ C*‖x‖^2 := by
  obtain ⟨C,p,e⟩ := factor_estimate (LinearMap.id (R := ℂ) (M := E)) (stack a)
    (fun x h => by rw [show x = 0 from h,map_zero])
  exact ⟨C,p,fun t ht x => (weight_le g a ht x).trans (e x)⟩

end Quantum.Height
