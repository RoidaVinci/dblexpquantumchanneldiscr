import Quantum.Adaptive.Geometry.LogRegularBounds

noncomputable section
open Real Set
namespace Quantum.Adaptive.Drift

variable {g : ℝ → ℝ} {h : ℕ} {B κ s t C k : ℝ} (D : Drift g h B κ)
include D

lemma loss_gain_upper (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1)
    (a : g s ≤ g t) : loss (g t) - loss (g s) ≤ (g t-g s)*B / (1-t)^h := by
  have p : 0 < B := by linarith [D.base]
  have q := sub_pos.mpr ht.2
  refine (loss_difference (D.step_mem hs).2 (D.step_mem ht).2).2.trans ?_
  rw [← div_div_eq_mul_div]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr a) (div_pos (pow_pos q _) p) (D.deficit _ ht).1

lemma loss_far (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) (a : 2*(1-t) ≤ 1-s) :
    loss (g t) - loss (g s) ≤ ((h:ℝ)+4*log B)*(loss t-loss s) := by
  have r : 1/2 ≤ loss t - loss s := by
    refine le_trans ?_ (loss_difference hs.2 ht.2).1
    rw [le_div_iff₀ (sub_pos.mpr hs.2)]
    linarith
  have b := mul_le_mul_of_nonneg_left r (log_nonneg D.base)
  linarith only [b,(abs_le.mp (D.log_step hs)).1,(abs_le.mp (D.log_step ht)).2]

lemma loss_near (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) (a : g s ≤ g t)
    (st : s ≤ t) (r : 1-s ≤ 2*(1-t)) (hc : 0 < C)
    (q : g t - g s ≤ C*(t-s)*(1-t)^(h-1)) :
    loss (g t)-loss (g s) ≤ 2*C*B*(loss t-loss s) := by
  have p : 0 < B := by linarith [D.base]
  have z := sub_pos.mpr ht.2
  have v := sub_pos.mpr hs.2
  have w : (t-s)/(1-t) ≤ 2*(loss t-loss s) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (loss_difference hs.2 ht.2).1 (by norm_num))
    rw [← mul_div_assoc,div_le_div_iff₀ z v]
    linarith only [mul_le_mul_of_nonneg_left r (sub_nonneg.mpr st)]
  have pow : (1-t)^h = (1-t)^(h-1)*(1-t) := by
    rw [← pow_succ,Nat.sub_add_cancel D.height.le]
  calc
    _ ≤ (g t-g s)*B / (1-t)^h := D.loss_gain_upper hs ht a
    _ ≤ C*(t-s)*(1-t)^(h-1)*B / (1-t)^h := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right q p.le) (by positivity)
    _ = C*B*((t-s)/(1-t)) := by rw [pow]; field_simp
    _ ≤ C*B*(2*(loss t-loss s)) := mul_le_mul_of_nonneg_left w (by positivity)
    _ = _ := by ring

lemma loss_middle (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) (a : g s ≤ g t)
    (st : s ≤ t) (hk : 0 < k) (kt : k ≤ t) (b : 1/8 ≤ 1-t)
    (q : (g t - g s)*t ≤ t-s) :
    loss (g t)-loss (g s) ≤ B*8^h/k*(loss t-loss s) := by
  have p : 0 < B := by linarith [D.base]
  have c := sub_nonneg.mpr a
  have v : g t-g s ≤ (loss t-loss s)/k := by
    rw [le_div_iff₀ hk]
    exact (mul_le_mul_of_nonneg_left kt c).trans (q.trans (loss_lower hs ht.2 st))
  calc
    _ ≤ (g t-g s)*B / (1-t)^h := D.loss_gain_upper hs ht a
    _ ≤ (loss t-loss s)/k*B / (1/8)^h := div_le_div₀
      ((mul_nonneg c p.le).trans (mul_le_mul_of_nonneg_right v p.le))
      (mul_le_mul_of_nonneg_right v p.le) (by positivity) (pow_le_pow_left₀ (by norm_num) b _)
    _ = _ := by rw [div_pow,one_pow]; field_simp

end Quantum.Adaptive.Drift
