import Quantum.Adaptive.Exponential.ExponentialIdentity
import Quantum.Adaptive.Height.Weighted

noncomputable section
open Finset Set Quantum.Individual Quantum.Sharing Quantum.Height
open scoped InnerProductSpace
namespace Quantum.General

variable {E F I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def DistanceEstimate (D : ℝ) (p q : E → ℝ) : Prop := ∀ x y,
  ‖x‖^2 + ‖y‖^2 ≤ D*(‖x-y‖^2 + (p x + q y))

lemma distance_line {D : ℝ} (hd : 0 < D) {p q : E → ℝ} :
    DistanceEstimate D p q ↔ Qubit.Line (1-1/D) 1 p q := by
  have e (x y : E) : ‖x-y‖^2 = ‖x‖^2 - 2*(⟪x,y⟫_ℂ).re + ‖y‖^2 := @norm_sub_sq ℂ _ _ _ _ x y
  constructor
  · intro h x y
    have z := h x y
    rw [e] at z
    field_simp
    linarith only [z]
  · intro h x y
    have z := h x y
    field_simp at z
    rw [e]
    linarith only [z]

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  {A : Channel I E F} {B : Channel J E F}

lemma common_right {S T : Space E F} (i : Row S T 1) : left i ∈ T := by
  have e : left i = right i := by
    ext x
    apply triangular
    intro j h
    have u := i.1.isLt
    unfold grade at h
    omega
  rw [e]
  exact (lifted i).property.2.1

theorem common_lower {S T : Space E F} (e : level S T 1 = ⊥) :
    ∃ D : ℝ, 0 < D ∧ ∀ (K : Type) [Fintype K] (x : Ref K E),
      ‖x‖^2 ≤ D * ∑ i : Row S T 1, ‖amplify (left i) x‖^2 := by
  let a : Row S T 1 → E →ₗ[ℂ] F := left
  have k : ∀ x, stack a x = 0 → LinearMap.id (R := ℂ) x = 0 := by
    intro x hx
    exact separate e x fun i => congrArg (fun u => u.ofLp i) hx
  obtain ⟨D,d,h⟩ := factor_estimate (stack a) LinearMap.id k
  refine ⟨D,d,?_⟩
  intro K _ x
  have u := sum_le_sum (s := univ) (fun j => fun _ => h (x.ofLp j))
  simp only [LinearMap.id_apply,stack_sq,← mul_sum] at u
  rw [sum_comm (s := (univ : Finset K)) (t := (univ : Finset (Row S T 1)))] at u
  simp only [PiLp.norm_sq_eq_of_L2]
  exact u

def CommonStep (A : Channel I E F) (B : Channel J E F) (R : ℝ) :=
  ∀ (K : Type) [Fintype K] (p q : Ref K F → ℝ), Good p → Good q →
    ∀ D : ℝ, 0 < D → DistanceEstimate D p q → DistanceEstimate (D*R) (after A p) (after B q)

theorem common_step (e : level (space A) (space B) 1 = ⊥) :
    ∃ R : ℝ, 1 < R ∧ CommonStep A B R := by
  obtain ⟨c,hc,u⟩ := controlled A
  obtain ⟨d,hd,v⟩ := controlled B
  obtain ⟨L,l,w⟩ := common_lower e
  let Z := Row (space A) (space B) 1
  let z := fun i : Z => fee (c+d) (left i)
  have zn : 0 ≤ ∑ i, z i := sum_nonneg fun i _ => fee_nn (add_nonneg hc.le hd.le) _
  have hn := mul_nonneg l.le zn
  refine ⟨L * (∑ i, z i) + 2,by linarith,?_⟩
  intro K _ p q hp hq D hD g x y
  let r := ‖x-y‖^2 + (after A p x + after B q y)
  have nr : 0 ≤ r := add_nonneg (sq_nonneg _) (add_nonneg ((after_good A hp).nn x)
    ((after_good B hq).nn y))
  have au := u.weaken (show c ≤ c+d by linarith)
  have bv := v.weaken (show d ≤ c+d by linarith)
  have localBound (i : Z) : ‖amplify (left i) x‖^2 + ‖amplify (left i) y‖^2 ≤ D * (z i * r) := by
    have a : left i ∈ space A := (lifted i).property.1
    have b : left i ∈ space B := common_right i
    refine (g _ _).trans (mul_le_mul_of_nonneg_left ?_ hD.le)
    unfold r
    rw [← map_sub,mul_add,mul_add (z i) (after A p x)]
    exact add_le_add (fee_mass au a _) (add_le_add (fee_cost au a hp x) (fee_cost bv b hq y))
  have h := sum_le_sum (s := univ) fun i _ => localBound i
  rw [sum_add_distrib,← mul_sum,← sum_mul] at h
  have b := add_le_add (w K x) (w K y)
  rw [← mul_add] at b
  refine (b.trans (mul_le_mul_of_nonneg_left h l.le)).trans ?_
  change _ ≤ D * (L * (∑ i, z i) + 2) * r
  linarith only [mul_nonneg hD.le nr]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  {m n : ℕ} {ph : Bool} {f g : H → ℝ} {R : ℝ}

lemma slack_pos (d : 1 < R) (n : ℕ) : 0 < 1 - 1/(4*R^n) := by
  have rn := one_le_pow₀ d.le (n := n)
  exact sub_pos.mpr (div_lt_one (by linarith : 0 < 4*R^n) |>.mpr (by linarith))

theorem Tree.height_one_line (tree : Tree A B m H n ph f g) (hm : 0 < m)
    (d : 1 < R) (h : CommonStep A B R) : Qubit.Line (1-1/(4*R^n)) 1 f g := by
  have rp : 0 < R := by linarith
  induction tree with
  | stop T phase =>
    intro x y
    have z := Qubit.terminal_line T (show (0:ℝ) < 1/2 by norm_num) x y
    have w := sq_nonneg ‖x-y‖
    rw [@norm_sub_sq ℂ] at w
    change 0 ≤ ‖x‖^2 - 2*(⟪x,y⟫_ℂ).re + ‖y‖^2 at w
    rw [pow_zero]
    linarith only [z,w]
  | memory U V M cont ih => exact M.mean_line hm (slack_pos d _) zero_le_one ih
  | record T a b norm gram cont ih => exact instrument T a b norm gram ih
  | @device K _ n p q hp hq cont ih =>
    rw [pow_succ,← mul_assoc]
    exact (distance_line (by positivity)).mp
      (h K p q hp hq _ (by positivity) ((distance_line (by positivity)).mpr ih))

theorem height_one_risks (e : level (space A) (space B) 1 = ⊥) :
    ∃ R : ℝ, 1 < R ∧ ∀ (m : ℕ), 0 < m → ∀ n : ℕ,
      1/(4*R^n) ∈ lowerBounds (risks A B m n) := by
  obtain ⟨R,d,h⟩ := common_step e
  refine ⟨R,d,?_⟩
  rintro m hm n r ⟨H,_,_,_,f,g,x,tree,hx,rfl⟩
  have z := tree.height_one_line hm d h x x
  rw [show (⟪x,x⟫_ℂ).re = ‖x‖^2 from (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm,hx] at z
  linarith only [z]

theorem exponential_risks (e : LinearMap.id ∈ crossSpan (space A) (space B) ∨
    HasHeight (space A) (space B) 1) :
    ∃ R : ℝ, 1 < R ∧ ∀ (m : ℕ), 0 < m → ∀ n : ℕ,
      1/(4*R^n) ∈ lowerBounds (risks A B m n) := by
  rcases e with i|h
  · exact identity_risks i
  · exact height_one_risks h.1

end Quantum.General
