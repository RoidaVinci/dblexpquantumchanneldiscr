import Quantum.Adaptive.Exponential.ExponentialMemory

noncomputable section
open Finset Set Quantum.Individual Quantum.Sharing Quantum.Height
open scoped InnerProductSpace ComplexConjugate
namespace Quantum.General

variable {E F I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

lemma phase_line {p q : E → ℝ} {s C : ℝ} (hq : Good q)
    (h : Qubit.Line s C p q) (x y : E) :
    2*‖⟪x,y⟫_ℂ‖ ≤ s*(‖x‖^2+‖y‖^2)+C*(p x+q y) := by
  let w := ⟪x,y⟫_ℂ
  rcases (norm_nonneg w).eq_or_lt with n|n
  · have e : ⟪x,y⟫_ℂ = 0 := norm_eq_zero.mp n.symm
    simpa [e] using h x y
  let r := conj w / (‖w‖:ℂ)
  have nr : ‖r‖ = 1 := by simp [r,n.ne']
  have cw : r*w = (‖w‖:ℂ) := by
    unfold r
    rw [div_mul_eq_mul_div,Complex.conj_mul']
    field_simp
  have u := h x (r • y)
  rw [inner_smul_right,show r*⟪x,y⟫_ℂ = _ from cw,Complex.ofReal_re,norm_smul,
    hq.scale,nr,one_mul,one_pow,one_mul] at u
  exact u

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  {A : Channel I E F} {B : Channel J E F}

def fee (c : ℝ) (a : E →ₗ[ℂ] F) := c * Height.mass (a ∘ tags ⊤)

omit [FiniteDimensional ℂ F] in
lemma fee_nn {c : ℝ} (hc : 0 ≤ c) (a : E →ₗ[ℂ] F) : 0 ≤ fee c a :=
  mul_nonneg hc (mass_nn _)

omit [FiniteDimensional ℂ F] in
lemma fee_cost {c : ℝ} (u : Controlled A c) {a : E →ₗ[ℂ] F} (ha : a ∈ space A)
    {p : Ref K F → ℝ} (hp : Good p) (x : Ref K E) :
    p (amplify a x) ≤ fee c a * after A p x :=
  u K p hp x.ofLp a ha

lemma fee_mass {c : ℝ} (u : Controlled A c) {a : E →ₗ[ℂ] F} (ha : a ∈ space A)
    (x : Ref K E) : ‖amplify a x‖^2 ≤ fee c a * ‖x‖^2 := by
  have f : Form (fun z : Ref K F => ‖z‖^2) := Form.sq (LinearMap.id (R := ℂ))
  have q := fee_cost u ha (p := fun z => ‖z‖^2) ⟨f.effect (fun _ => le_rfl),f⟩ x
  rw [after,amplify_total] at q
  exact q

/-- An overlap functional in the cross span admits a uniform linear estimate
on every reference space and every pair of continuation effects. -/
def SpanEstimate (A : Channel I E F) (B : Channel J E F) (T : E →ₗ[ℂ] E) (D : ℝ) :=
  ∀ (K : Type) [Fintype K] (p q : Ref K F → ℝ), Good p → Good q →
    ∀ s C : ℝ, 0 ≤ s → 0 ≤ C → Qubit.Line s C p q → ∀ x y : Ref K E,
      2*‖decision x.ofLp y.ofLp T‖ ≤
        D*(s*(‖x‖^2+‖y‖^2) + C*(after A p x + after B q y))

lemma span_generator (a : space A) (b : space B) :
    ∃ D : ℝ, 0 ≤ D ∧ SpanEstimate A B ((LinearMap.adjoint a.val).comp b.val) D := by
  obtain ⟨c,hc,u⟩ := controlled A
  obtain ⟨d,hd,v⟩ := controlled B
  have ca := fee_nn hc.le a.val
  have db := fee_nn hd.le b.val
  refine ⟨fee c a.val + fee d b.val,add_nonneg ca db,?_⟩
  intro K _ p q hp hq s C hs hC h x y
  rw [decision_cross]
  refine (phase_line hq h (amplify a.val x) (amplify b.val y)).trans ?_
  have f := add_le_add (fee_mass u a.property x) (fee_mass v b.property y)
  have g := add_le_add (fee_cost u a.property hp x) (fee_cost v b.property hq y)
  rw [mul_add _ (s * _),mul_left_comm _ s,mul_left_comm _ C]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hs
    linarith only [f,mul_nonneg ca (sq_nonneg ‖y‖),mul_nonneg db (sq_nonneg ‖x‖)]
  · apply mul_le_mul_of_nonneg_left _ hC
    linarith only [g,mul_nonneg ca ((after_good B hq).nn y),mul_nonneg db ((after_good A hp).nn x)]

theorem span_estimate {T : E →ₗ[ℂ] E} (e : T ∈ crossSpan (space A) (space B)) :
    ∃ D : ℝ, 0 ≤ D ∧ SpanEstimate A B T D := by
  unfold crossSpan at e
  induction e using Submodule.span_induction with
  | mem T h =>
    obtain ⟨⟨a,b⟩,rfl⟩ := h
    exact span_generator a b
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    intro K _ p q hp hq s C hs hC z x y
    simp
  | add T U _ _ a b =>
    obtain ⟨D,d,h⟩ := a
    obtain ⟨L,l,k⟩ := b
    refine ⟨D+L,add_nonneg d l,?_⟩
    intro K _ p q hp hq s C hs hC z x y
    rw [map_add,add_mul]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (show (0:ℝ) ≤ 2 by norm_num)).trans ?_
    rw [mul_add]
    exact add_le_add (h K p q hp hq s C hs hC z x y) (k K p q hp hq s C hs hC z x y)
  | smul r T _ a =>
    obtain ⟨D,d,h⟩ := a
    refine ⟨‖r‖*D,mul_nonneg (norm_nonneg _) d,?_⟩
    intro K _ p q hp hq s C hs hC z x y
    rw [map_smul,norm_smul,mul_left_comm,mul_assoc ‖r‖ D]
    exact mul_le_mul_of_nonneg_left (h K p q hp hq s C hs hC z x y) (norm_nonneg _)

theorem identity_estimate (e : LinearMap.id ∈ crossSpan (space A) (space B)) :
    ∃ D : ℝ, 1 < D ∧ SpanEstimate A B LinearMap.id D := by
  obtain ⟨D,d,h⟩ := span_estimate e
  refine ⟨D+2,by linarith,?_⟩
  intro K _ p q hp hq s C hs hC z x y
  refine (h K p q hp hq s C hs hC z x y).trans ?_
  apply mul_le_mul_of_nonneg_right (by linarith)
  exact add_nonneg (mul_nonneg hs (by positivity))
    (mul_nonneg hC (add_nonneg ((after_good A hp).nn x) ((after_good B hq).nn y)))

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  {m n : ℕ} {ph : Bool} {f g : H → ℝ} {D : ℝ}

theorem Tree.identity_line (tree : Tree A B m H n ph f g) (hm : 0 < m)
    (d : 1 < D) (h : SpanEstimate A B LinearMap.id D) :
    ∀ t : ℝ, 0 < t → Qubit.Line t ((D^2)^n/t) f g := by
  have dp : 0 < D := by linarith
  induction tree with
  | stop T phase =>
    intro t ht
    rw [pow_zero]
    exact Qubit.terminal_line T ht
  | memory U V M cont ih =>
    intro t ht
    exact M.mean_line hm ht (by positivity) (ih t ht)
  | record T a b norm gram cont ih =>
    intro t ht
    exact instrument T a b norm gram (fun j => ih j t ht)
  | @device K _ n p q hp hq cont ih =>
    intro t ht x y
    have e := h K p q hp hq (t/D) ((D^2)^n/(t/D)) (by positivity) (by positivity)
      (ih (t/D) (by positivity)) x y
    change 2*‖⟪x,y⟫_ℂ‖ ≤ _ at e
    refine (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (show (0:ℝ) ≤ 2 by norm_num)).trans
      (e.trans (le_of_eq ?_))
    rw [pow_succ]
    field_simp
    ring

theorem identity_risks (e : LinearMap.id ∈ crossSpan (space A) (space B)) :
    ∃ R : ℝ, 1 < R ∧ ∀ (m : ℕ), 0 < m → ∀ n : ℕ,
      1/(4*R^n) ∈ lowerBounds (risks A B m n) := by
  obtain ⟨D,d,h⟩ := identity_estimate e
  have pos : 0 < D := by linarith
  refine ⟨D^2,by nlinarith,?_⟩
  rintro m hm n r ⟨H,_,_,_,f,g,x,tree,hx,rfl⟩
  have z := tree.identity_line hm d h (1/2) (by norm_num) x x
  rw [show (⟪x,x⟫_ℂ).re = ‖x‖^2 from (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm,hx] at z
  rw [div_le_iff₀ (by positivity)]
  linarith only [z]

end Quantum.General
