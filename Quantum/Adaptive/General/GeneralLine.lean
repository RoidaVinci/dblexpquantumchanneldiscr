import Quantum.Adaptive.General.General

noncomputable section
open Set Quantum.Individual Quantum.Height Quantum.Sharing
open scoped InnerProductSpace
namespace Quantum.General
variable {E F I J H : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  {A : Channel I E F} {B : Channel J E F} {C : ℝ} {m n : ℕ}

structure Schedule (A : Channel I E F) (B : Channel J E F) (m : ℕ) (C : ℝ) (t h : ℕ → ℝ) : Prop where
  threshold : ∀ i, t i ∈ Ioc (0:ℝ) 1
  positive : ∀ i, 0 < h i
  start : h 0 = 1/t 0
  update : ∀ i, step A B m (t i) ≤ t (i+1)
  cost : ∀ i, Height.overhead E C * (charge (t i) m * h i * m) / (t i)^m ≤ h (i+1)

variable {t h : ℕ → ℝ} {f g : H → ℝ} {ph : Bool}

theorem Tree.line (tree : Tree A B m H n ph f g) (D : Data A B C) (hm : 0 < m)
    (S : Schedule A B m C t h) :
    Qubit.Line (if ph then (t n)^m else t n)
      (if ph then charge (t n) m * h n * m else h n) f g := by
  induction tree with
  | stop T phase =>
    have u := (S.threshold 0).1
    rw [S.start]
    cases phase with
    | false => exact Qubit.terminal_line T u
    | true =>
      intro x y
      refine (Qubit.terminal_line T (pow_pos u m) x y).trans ?_
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (final_boundary hm u)
        (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  | memory U V Z _ ih =>
    exact Z.pull (S.threshold _).1 (S.threshold _).2 (S.positive _).le ih
  | record T a b norm gram _ ih => exact instrument T a b norm gram ih
  | @device K _ n p q hp hq _ ih =>
    have a := S.threshold n
    have b := S.positive n
    have c := charge_pos a.1 m
    have u : (t n)^m ∈ Ioc (0:ℝ) 1 := ⟨pow_pos a.1 _,pow_le_one₀ a.1.le a.2⟩
    have l := device_line D.exclude D.pos D.left D.right u
      (show 0 ≤ charge (t n) m * h n * m by positivity) hp hq ih
    intro x y
    refine (l x y).trans (add_le_add (mul_le_mul_of_nonneg_right (S.update n) (by positivity)) ?_)
    exact mul_le_mul_of_nonneg_right (S.cost n)
      (add_nonneg ((after_good A hp).nn _) ((after_good B hq).nn _))

theorem Tree.lower (tree : Tree A B m H n false f g) (D : Data A B C) (hm : 0 < m)
    (S : Schedule A B m C t h) {x : H} (hx : ‖x‖ = 1) :
    (1-t n)/h n ≤ (f x+g x)/2 := by
  have l := tree.line D hm S x x
  rw [inner_self_eq_norm_sq_to_K,hx] at l
  norm_num at l
  rw [div_le_iff₀ (S.positive n)]
  linarith

def costBase (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : ℝ) (m : ℕ) := Height.overhead E C * (1+2^m+4*m) * m

lemma base_pos (hc : 0 < C) (hm : 0 < m) : 0 < costBase E C m := by
  have p := Height.overhead_pos (E := E) hc
  unfold costBase; positivity

lemma step_cost (hc : 0 < C) (hm : 0 < m) {u v : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) (hv : 0 < v) :
    Height.overhead E C * (charge u m * v * m) / u^m ≤ costBase E C m * v / u^(2*m-1) := by
  have p := Height.overhead_pos (E := E) hc
  have a := hu.1
  have l : charge u m * u^(m-1) ≤ 1+2^m+4*m := by
    rw [charge,add_mul,div_mul_cancel₀ _ (by positivity)]
    exact add_le_add_left (mul_le_of_le_one_right (by positivity) (pow_le_one₀ a.le hu.2)) _
  rw [show 2*m-1 = m + (m-1) by omega,pow_add,div_mul_eq_div_div,le_div_iff₀ (by positivity)]
  unfold costBase
  rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right l (show 0 ≤ Height.overhead E C * v * m by positivity)]

theorem iterate_pos (D : Data A B C) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) (m n : ℕ) :
    (step A B m)^[n] s ∈ Ioc (0:ℝ) 1 := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have a := pow_pos ih.1 m
    have b := pow_le_one₀ ih.1.le ih.2 (n:=m)
    obtain ⟨κ,k,u⟩ := progress D.exclude
    exact ⟨(add_pos_of_pos_of_nonneg a (mul_nonneg k.le (sub_nonneg.mpr b))).trans_le
      (u _ ⟨a.le,b⟩),(gain_unit D.exclude ⟨a.le,b⟩).2⟩

theorem schedule (D : Data A B C) (hm : 0 < m) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) :
    Schedule A B m C (fun i => (step A B m)^[i] s) (fun i =>
      1/Adaptive.price (step A B m) (1/costBase E C m) (2*m-1) s i) := by
  have b := base_pos (E := E) D.pos hm
  have a := iterate_pos D hs m
  have v (i : ℕ) : 0 < Adaptive.price (step A B m) (1/costBase E C m) (2*m-1) s i := by
    induction i with
    | zero => exact hs.1
    | succ i ih =>
      have r := (a i).1
      rw [Adaptive.price]; positivity
  refine ⟨a,fun i => one_div_pos.mpr (v i),rfl,fun i => (Function.iterate_succ_apply' _ _ _).symm.le,
    fun i => ?_⟩
  refine (step_cost (E := E) D.pos hm (a i) (one_div_pos.mpr (v i))).trans_eq ?_
  rw [Adaptive.price]
  have r := (a i).1
  have w := v i
  field_simp

theorem risk_lower (D : Data A B C) (hm : 0 < m) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1)
    (n : ℕ) : Adaptive.price (step A B m) (1/costBase E C m) (2*m-1) s n *
    (1-(step A B m)^[n] s) ∈ lowerBounds (risks A B m n) := by
  rintro w ⟨H,_,_,_,a,b,x,tree,hx,rfl⟩
  have l := tree.lower D hm (schedule D hm hs) hx
  simpa only [one_div,div_inv_eq_mul,mul_comm] using l

end Quantum.General
