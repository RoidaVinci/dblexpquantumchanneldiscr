import Quantum.Adaptive.General.General

noncomputable section
open Finset Quantum.Qubit
open scoped InnerProductSpace
namespace Quantum.Sharing

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

lemma energy_mix (m : ℕ) (a b : I → ℝ) (x : I → ℂ) :
    energy a x + (m:ℝ) * energy b x = energy (fun i => a i + (m:ℝ) * b i) x := by
  simp only [energy,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype I] in
lemma mean_split (t C : ℝ) (a : I → ℝ) (m : ℕ) (i : I × Word I m) :
    (t + C*a i.1)*1 + (m:ℝ)*(1*(t + C/(m:ℝ)*total a 0 m i.2)) =
      (↑(m+1) : ℝ)*(t + C/(↑(m+1) : ℝ)*total a 0 (m+1) i) := by
  cases m with
  | zero => simp [total]
  | succ n =>
    simp only [total]
    push_cast
    field_simp
    ring

lemma mean_weight (t C : ℝ) (a : I → ℝ) (n : ℕ) (x : Word I (n+1) → ℂ) :
    energy (fun i : I × Word I n => (t + C*a i.1)*1) x +
      (n:ℝ)*energy (fun i : I × Word I n => 1*(t + C/(n:ℝ)*total a 0 n i.2)) x =
      (↑(n+1) : ℝ) * energy (fun i => t + C/(↑(n+1) : ℝ)*total a 0 (n+1) i) x := by
  erw [energy_mix,energy,energy,mul_sum]
  apply sum_congr rfl
  intro i _
  erw [mean_split, mul_assoc]

/-- Average the same bound over all receivers. Correlations among receivers
do not change the resulting estimate on the mean marginal cost. -/
theorem mean_tensor {a : I → ℝ} {b : J → ℝ} {W : I → J → ℂ} {t C : ℝ}
    (u : UnitBlock W) (ht : 0 < t) (hc : 0 ≤ C)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (h : Block (fun i => t + C*a i) (fun j => t + C*b j) W)
    (m : ℕ) (hm : 0 < m) :
    Block (fun i => t + C/(m:ℝ)*total a 0 m i) (fun j => t + C/(m:ℝ)*total b 0 m j)
      (tensor W m) := by
  induction m with
  | zero => contradiction
  | succ n ih =>
    intro x y
    have head := h.kron (fun i => add_pos_of_pos_of_nonneg ht (mul_nonneg hc (ha i)))
      (fun _ => zero_le_one) (fun _ => u.tensor n) x y
    have tail : (n:ℝ)*(2*cross (tensor W (n+1)) x y) ≤
        (n:ℝ)*(energy (fun i : I × Word I n => 1*(t + C/(n:ℝ)*total a 0 n i.2)) x +
          energy (fun j : J × Word J n => 1*(t + C/(n:ℝ)*total b 0 n j.2)) y) := by
      by_cases hn : n = 0
      · simp [hn]
      exact mul_le_mul_of_nonneg_left (Block.kron u (fun _ => zero_lt_one)
        (fun j => add_nonneg ht.le (mul_nonneg (div_nonneg hc (by positivity)) (total_nn hb n j)))
        (fun _ => ih (Nat.pos_of_ne_zero hn)) x y) (by positivity)
    apply le_of_mul_le_mul_left _ (show 0 < (↑(n+1) : ℝ) by positivity)
    have z := add_le_add head tail
    rw [mul_add (n:ℝ),add_add_add_comm,mean_weight,mean_weight] at z
    change 2*cross (tensor W (n+1)) x y + (n:ℝ)*(2*cross (tensor W (n+1)) x y) ≤ _ at z
    push_cast at z ⊢
    linarith only [z]

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem Extension.mean_line {p q : E → ℝ} {A : Diagonal I p} {B : Diagonal J q}
    {m : ℕ} {f g : F → ℝ} (D : Extension K A B m f g) (hm : 0 < m)
    {t C : ℝ} (ht : 0 < t) (hc : 0 ≤ C) (h : Line t C p q) : Line t C f g := by
  have e : Block (fun i => t + C*A.cost i) (fun j => t + C*B.cost j)
      (overlap A.basis B.basis) := by
    intro x y
    have localBound := h (synth A.basis x) (synth B.basis y)
    rw [synth_norm,synth_norm,synth_cross,A.spec,B.spec] at localBound
    rw [energy_affine,energy_affine]
    linarith only [localBound]
  have u := mean_tensor (overlap_unit A.basis B.basis) ht hc A.nn B.nn e m hm
  intro x y
  have z := sum_le_sum (s := univ) fun k _ => u (D.left x k) (D.right y k)
  simp only [energy_affine,sum_add_distrib,← mul_sum,D.gram,D.norm₀,D.norm₁,
    D.marginal₀,D.marginal₁,← mul_assoc,div_mul_cancel₀ C (show (m:ℝ) ≠ 0 by positivity)] at z
  linarith only [z]

end Quantum.Sharing
