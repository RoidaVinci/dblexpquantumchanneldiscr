import Quantum.Memory.Sharing.Sharing

noncomputable section
open Finset Quantum.Sharing
namespace Quantum.FilterPower
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

def len (x : I → ℂ) := ‖(WithLp.toLp 2 x : EuclideanSpace ℂ I)‖

lemma len_nn (x : I → ℂ) : 0 ≤ len x := norm_nonneg _
lemma len_sq (x : I → ℂ) : len x ^ 2 = ∑ i, ‖x i‖^2 := PiLp.norm_sq_eq_of_L2 _ _
lemma len_add (x y : I → ℂ) : len (x+y) ≤ len x+len y := norm_add_le
  (WithLp.toLp 2 x : EuclideanSpace ℂ I) (WithLp.toLp 2 y : EuclideanSpace ℂ I)
lemma len_sub (x y z : I → ℂ) : len (x-z) ≤ len (x-y)+len (y-z) := by
  simpa using len_add (x-y) (y-z)

lemma rows (x : I × J → ℂ) : len x^2 = ∑ i, len (fun j => x (i,j))^2 := by
  simp only [len_sq,Fintype.sum_prod_type]
lemma cols (x : I × J → ℂ) : len x^2 = ∑ j, len (fun i => x (i,j))^2 := by
  simp only [len_sq,Fintype.sum_prod_type]
  rw [sum_comm]

def Rel (A B : I → J → ℂ) (c : ℝ) : Prop := ∀ x, len (applyM A x) ≤ c*len (applyM B x)

omit [Fintype I] [Fintype K] in
lemma kron_apply (A : I → J → ℂ) (C : K → L → ℂ) (x : J × L → ℂ) (i : I) (k : K) :
    applyM (kron A C) x (i,k) = applyM C (fun l => applyM A (fun j => x (j,l)) i) k := by
  unfold applyM
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [kron,mul_sum,mul_assoc,mul_left_comm]

omit [Fintype I] [Fintype K] in
lemma kron_apply' (A : I → J → ℂ) (C : K → L → ℂ) (x : J × L → ℂ) (i : I) (k : K) :
    applyM (kron A C) x (i,k) = applyM A (fun j => applyM C (fun l => x (j,l)) k) i := by
  unfold applyM
  rw [Fintype.sum_prod_type]
  simp only [kron,mul_sum,mul_assoc]

lemma Rel.right {A B : I → J → ℂ} {c : ℝ} (h : Rel A B c) (hc : 0 ≤ c) (C : K → L → ℂ) :
    Rel (kron C A) (kron C B) c := by
  intro x
  apply (sq_le_sq₀ (len_nn _) (mul_nonneg hc (len_nn _))).mp
  rw [rows,mul_pow,rows,mul_sum]
  apply sum_le_sum
  intro k _
  simp only [kron_apply,← mul_pow]
  exact pow_le_pow_left₀ (len_nn _) (h _) 2

lemma Rel.left {A B : I → J → ℂ} {c : ℝ} (h : Rel A B c) (hc : 0 ≤ c) (C : K → L → ℂ) :
    Rel (kron A C) (kron B C) c := by
  intro x
  apply (sq_le_sq₀ (len_nn _) (mul_nonneg hc (len_nn _))).mp
  rw [cols,mul_pow,cols,mul_sum]
  apply sum_le_sum
  intro k _
  simp only [kron_apply',← mul_pow]
  exact pow_le_pow_left₀ (len_nn _) (h _) 2

theorem Rel.product {A B : I → J → ℂ} {C D : K → L → ℂ} {a b : ℝ}
    (h : Rel A B a) (l : Rel C D b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Rel (kron A C) (kron B D) (a*b) := by
  intro x
  rw [mul_assoc]
  exact (h.left ha C x).trans (mul_le_mul_of_nonneg_left (l.right hb B x) ha)

theorem Rel.tensor {A B : I → J → ℂ} {c : ℝ} (h : Rel A B c) (hc : 0 ≤ c) (n : ℕ) :
    Rel (Sharing.tensor A n) (Sharing.tensor B n) (c^n) := by
  induction n with
  | zero => intro x; simp [Sharing.tensor]
  | succ n ih =>
    rw [pow_succ']
    exact h.product ih hc (pow_nonneg hc _)

omit [Fintype I] in
lemma map_sub (A B : I → J → ℂ) (x : J → ℂ) :
    applyM (A-B) x = applyM A x - applyM B x := by
  funext i
  simp [applyM,sub_mul,sum_sub_distrib]

lemma Rel.inflate {A B : I → J → ℂ} {c : ℝ} (h : Rel (A-B) B c) : Rel A B (1+c) := by
  intro x
  have t := h x
  rw [map_sub] at t
  have p := len_add (applyM A x - applyM B x) (applyM B x)
  rw [sub_add_cancel] at p
  linarith

omit [Fintype I] [Fintype J] [Fintype K] [Fintype L] in
lemma right_diff (A : I → J → ℂ) (C D : K → L → ℂ) :
    kron A (C-D) = kron A C - kron A D := by ext; simp [kron,mul_sub]
omit [Fintype I] [Fintype J] [Fintype K] [Fintype L] in
lemma left_diff (A B : I → J → ℂ) (C : K → L → ℂ) :
    kron (A-B) C = kron A C - kron B C := by ext; simp [kron,sub_mul]

/-- The input is an unrestricted complex array. No product-state hypothesis. -/
theorem telescoping {A B : I → J → ℂ} {c : ℝ} (h : Rel (A-B) B c) (hc : 0 ≤ c) (n : ℕ) :
    Rel (tensor A n - tensor B n) (tensor B n) ((1+c)^n-1) := by
  induction n with
  | zero =>
    intro x
    rw [map_sub]
    simp [tensor,len]
  | succ n ih =>
    have l := h.inflate.product ih (by positivity) (sub_nonneg.mpr (one_le_pow₀ (by linarith)))
    have r := h.left hc (tensor B n)
    rw [right_diff] at l
    rw [left_diff] at r
    rw [pow_succ']
    change Rel (kron A (tensor A n) - kron B (tensor B n)) (kron B (tensor B n)) _
    intro x
    rw [map_sub]
    have l' := l x
    have r' := r x
    rw [map_sub] at l' r'
    refine le_trans (len_sub _ (applyM (kron A (tensor B n)) x) _) ?_
    linarith only [l',r']

lemma small_error {c : ℝ} (hc : 0 ≤ c) (n : ℕ) (h : n*c ≤ 1/4) : (1+c)^n-1 ≤ 1/2 := by
  have l : 1 + (n:ℝ)*(-c/(1+c)) ≤ (1+(-c/(1+c)))^n :=
    one_add_mul_le_pow (by rw [le_div_iff₀ (by positivity)]; linarith) _
  rw [show 1+(-c/(1+c)) = (1+c)⁻¹ by field_simp; ring,inv_pow] at l
  have b : 3/4 ≤ (1+c)⁻¹^n := by
    rw [inv_pow]
    refine le_trans ?_ l
    field_simp
    linarith
  rw [inv_pow,le_inv_comm₀ (by positivity) (by positivity)] at b
  linarith

end Quantum.FilterPower
