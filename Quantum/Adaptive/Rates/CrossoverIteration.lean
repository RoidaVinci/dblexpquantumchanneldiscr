import Quantum.Adaptive.Rates.CrossoverRate
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open Real Filter Topology Set
namespace Quantum.Adaptive

def loss (s : ℝ) := -log (1-s)

/-- Hypotheses on the scalar update alone. The power comparison is uniform on the
whole interval, as in the certificate for the coefficient in Appendix A.3. -/
structure Drift (g : ℝ → ℝ) (h : ℕ) (B κ : ℝ) : Prop where
  height : 1 < h
  base : 1 ≤ B
  gain : 0 < κ
  progress : ∀ s ∈ Ico (0:ℝ) 1, s + κ*(1-s) ≤ g s
  deficit : ∀ s ∈ Ico (0:ℝ) 1, (1-s)^h/B ≤ 1-g s ∧ 1-g s ≤ (1-s)^h*B

variable {g : ℝ → ℝ} {h : ℕ} {B κ : ℝ}

namespace Drift
variable (D : Drift g h B κ)
include D

lemma step_mem {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) : g s ∈ Ico (0:ℝ) 1 := by
  have pos : 0 < B := by linarith [D.base]
  have p := sub_pos.mpr hs.2
  exact ⟨by linarith [hs.1,D.progress s hs,mul_pos D.gain p],
    sub_pos.mp ((div_pos (pow_pos p _) pos).trans_le (D.deficit s hs).1)⟩

lemma iter_mem {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) (n : ℕ) : g^[n] s ∈ Ico (0:ℝ) 1 := by
  induction n with
  | zero => exact hs
  | succ n ih => rw [Function.iterate_succ_apply']; exact D.step_mem ih

lemma bottom {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) : κ ≤ g s := by
  have k : κ < 1 := by
    have y := D.progress 0 (by simp)
    linarith [(D.step_mem (by simp : (0:ℝ) ∈ Ico 0 1)).2]
  nlinarith [D.progress s hs,hs.1]

lemma log_step {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) :
    |loss (g s) - (h:ℝ)*loss s| ≤ log B := by
  have pos : 0 < B := by linarith [D.base]
  have p := sub_pos.mpr hs.2
  have q := sub_pos.mpr (D.step_mem hs).2
  have a := Real.log_le_log (div_pos (pow_pos p _) pos) (D.deficit s hs).1
  have b := Real.log_le_log q (D.deficit s hs).2
  rw [Real.log_div (by positivity) pos.ne',Real.log_pow] at a
  rw [Real.log_mul (by positivity) pos.ne',Real.log_pow] at b
  unfold loss
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma escape : Tendsto (fun n : ℕ => loss (g^[n] 0)) atTop atTop := by
  have k : κ < 1 := by
    have y := D.progress 0 (by simp)
    linarith [(D.step_mem (by simp : (0:ℝ) ∈ Ico 0 1)).2]
  have u : ∀ n : ℕ, 1-g^[n] 0 ≤ (1-κ)^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',pow_succ]
      apply le_trans _ (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr k.le))
      linarith [D.progress _ (D.iter_mem (by simp : (0:ℝ) ∈ Ico 0 1) n)]
  have t : Tendsto (fun n : ℕ => 1-g^[n] 0) atTop (𝓝[>] (0:ℝ)) := by
    have p (n) := sub_pos.mpr (D.iter_mem (by simp : (0:ℝ) ∈ Ico 0 1) n).2
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall p⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr k.le) (by linarith [D.gain]))
      (fun n => (p n).le) u
  exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp t)

theorem coefficient : ∃ L : ℝ, 0 < L ∧
    Tendsto (fun n : ℕ => loss (g^[n] 0) / (h:ℝ)^n) atTop (𝓝 L) ∧
    ∀ n : ℕ, |loss (g^[n] 0) / (h:ℝ)^n - L| ≤ log B / (((h:ℝ)-1) * (h:ℝ)^n) := by
  have hh : 1 < (h:ℝ) := by exact_mod_cast D.height
  obtain ⟨L,hl,t,u⟩ := geometric_positive hh (Real.log_nonneg D.base)
    (fun n => by rw [Function.iterate_succ_apply']; exact D.log_step (D.iter_mem (by simp) n))
    D.escape
  refine ⟨L,hl,t,fun n => ?_⟩
  have hp : 0 < (h:ℝ)^n := pow_pos (by linarith) _
  rw [show loss (g^[n] 0) / (h:ℝ)^n - L = (loss (g^[n] 0) - L*(h:ℝ)^n) / (h:ℝ)^n
      by field_simp,abs_div,abs_of_pos hp,← div_div]
  exact div_le_div_of_nonneg_right (u n) hp.le

end Drift
end Quantum.Adaptive
