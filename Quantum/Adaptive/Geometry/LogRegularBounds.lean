import Quantum.Adaptive.Geometry.Endpoint
import Quantum.Memory.Cutoff.CutoffRate
import Quantum.Adaptive.Rates.CrossoverStability

noncomputable section
open Real Set
namespace Quantum.Adaptive

variable {s t : ℝ}

lemma loss_difference (hs : s < 1) (ht : t < 1) :
    (t-s)/(1-s) ≤ loss t - loss s ∧ loss t - loss s ≤ (t-s)/(1-t) := by
  have a := sub_pos.mpr hs
  have b := sub_pos.mpr ht
  have q : 0 < (1-s)/(1-t) := div_pos a b
  have e : loss t - loss s = log ((1-s)/(1-t)) := by
    rw [loss,loss,Real.log_div a.ne' b.ne']
    ring
  rw [e]
  constructor
  · refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos q)
    rw [inv_div]
    field_simp
    linarith
  · refine (Real.log_le_sub_one_of_pos q).trans ?_
    field_simp
    linarith

lemma loss_mono (hs : s < 1) (ht : t < 1) (a : s ≤ t) : loss s ≤ loss t :=
  sub_nonneg.mp ((div_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr hs.le)).trans
    (loss_difference hs ht).1)

lemma loss_lower (hs : s ∈ Ico (0:ℝ) 1) (ht : t < 1) (a : s ≤ t) :
    t-s ≤ loss t-loss s := by
  refine le_trans ?_ (loss_difference hs.2 ht).1
  rw [le_div_iff₀ (sub_pos.mpr hs.2)]
  exact mul_le_of_le_one_right (sub_nonneg.mpr a) (by linarith [hs.1])

lemma ratio_power (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) (a : s ≤ t) (m : ℕ) :
    (1-s^m)*(1-t) ≤ (1-t^m)*(1-s) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.1 a m)
      (mul_nonneg (sub_nonneg.mpr hs.2.le) (sub_nonneg.mpr ht.2.le))
    rw [pow_succ,pow_succ]
    linarith only [e,ih]

theorem loss_power (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) {m : ℕ} (hm : 0 < m) :
    |loss (s^m) - loss (t^m)| ≤ |loss s - loss t| := by
  have step (x y : ℝ) (hx : x ∈ Ico (0:ℝ) 1) (hy : y ∈ Ico (0:ℝ) 1) (a : x ≤ y) :
      |loss (y^m) - loss (x^m)| ≤ |loss y - loss x| := by
    have p := (Cutoff.pow_co hm hx).2
    have q := (Cutoff.pow_co hm hy).2
    rw [abs_of_nonneg (sub_nonneg.mpr (loss_mono p q (pow_le_pow_left₀ hx.1 a m))),
      abs_of_nonneg (sub_nonneg.mpr (loss_mono hx.2 hy.2 a))]
    have b := (div_le_div_iff₀ (sub_pos.mpr q) (sub_pos.mpr hy.2)).mpr
      ((ratio_power hx hy a m).trans_eq (mul_comm _ _))
    have e := Real.log_le_log (div_pos (sub_pos.mpr p) (sub_pos.mpr q)) b
    rw [Real.log_div (sub_pos.mpr p).ne' (sub_pos.mpr q).ne',
      Real.log_div (sub_pos.mpr hx.2).ne' (sub_pos.mpr hy.2).ne'] at e
    unfold loss
    linarith only [e]
  rcases le_total t s with a | a
  · exact step t s ht hs a
  · rw [abs_sub_comm,abs_sub_comm (loss s)]
    exact step s t hs ht a

end Quantum.Adaptive
