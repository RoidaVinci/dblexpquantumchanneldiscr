import Quantum.Adaptive.Rates.CrossoverIteration

noncomputable section
open Real Set
namespace Quantum.Adaptive

/-- Local Hölder control at zero and Lipschitz control in log deficit after the first call. -/
structure Regularity (g : ℝ → ℝ) (κ A K ν δ : ℝ) : Prop where
  radius : δ ∈ Ioo (0:ℝ) 1
  constant : 0 ≤ A
  exponent : 0 < ν
  multiplier : 1 ≤ K
  first : ∀ s ∈ Ioc (0:ℝ) δ, |loss (g s) - loss (g 0)| ≤ A * s ^ ν
  later : ∀ s ∈ Ico κ 1, ∀ t ∈ Ico κ 1,
    |loss (g s) - loss (g t)| ≤ K * |loss s - loss t|

def seed (δ C : ℝ) (n : ℕ) := δ * exp (-C * n)

variable {g : ℝ → ℝ} {h : ℕ} {B κ A K ν δ C : ℝ}

lemma seed_mem (hδ : δ ∈ Ioo (0:ℝ) 1) (hC : 0 ≤ C) (n : ℕ) :
    seed δ C n ∈ Ioc (0:ℝ) δ := by
  unfold seed
  have a := hδ.1
  exact ⟨by positivity,mul_le_of_le_one_right a.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))⟩

namespace Regularity
variable (R : Regularity g κ A K ν δ)
include R

theorem choose : ∃ C : ℝ, 0 < C ∧ log K < C*ν := by
  have t := R.exponent
  have u := Real.log_nonneg R.multiplier
  refine ⟨(log K+1)/ν, by positivity, ?_⟩
  rw [div_mul_cancel₀ _ t.ne']
  linarith

theorem amplify (D : Drift g h B κ) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) δ) (n : ℕ) :
    |loss (g^[n+1] s) - loss (g^[n+1] 0)| ≤ K^n * (A * s ^ ν) := by
  have hs' : s ∈ Ico (0:ℝ) 1 := ⟨hs.1.le,hs.2.trans_lt R.radius.2⟩
  have hk : 0 ≤ K := by linarith [R.multiplier]
  induction n with
  | zero => simpa using R.first s hs
  | succ n ih =>
    have p {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : g^[n+1] t ∈ Ico κ 1 := by
      refine ⟨?_,(D.iter_mem ht _).2⟩
      rw [Function.iterate_succ_apply']
      exact D.bottom (D.iter_mem ht n)
    rw [Function.iterate_succ_apply' g (n+1) s,Function.iterate_succ_apply' g (n+1) 0,
      pow_succ',mul_assoc]
    exact (R.later _ (p hs') _ (p (by simp))).trans (mul_le_mul_of_nonneg_left ih hk)

theorem stability (D : Drift g h B κ) (hC : 0 ≤ C) (decay : log K ≤ C*ν) (n : ℕ) :
    |loss (g^[n] (seed δ C n)) - loss (g^[n] 0)| ≤ A + |loss δ| := by
  have a := R.constant
  have k : 0 < K := by linarith [R.multiplier]
  have v := R.exponent
  cases n with
  | zero => simpa [loss,seed] using a
  | succ n =>
    have s := seed_mem R.radius hC (n+1)
    refine (R.amplify D s n).trans (le_trans ?_ (le_add_of_nonneg_right (abs_nonneg (loss δ))))
    have b : seed δ C (n+1) ≤ exp (-C * ((n+1:ℕ):ℝ)) :=
      mul_le_of_le_one_left (Real.exp_pos _).le R.radius.2.le
    have c := Real.rpow_le_rpow s.1.le b v.le
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c a) (pow_nonneg k.le n)).trans ?_
    rw [← Real.exp_mul,mul_left_comm]
    apply mul_le_of_le_one_right a
    rw [← Real.exp_log k,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_one_iff]
    push_cast
    linarith [mul_le_mul_of_nonneg_left decay (Nat.cast_nonneg (α:=ℝ) n),mul_nonneg hC v.le]

end Regularity
end Quantum.Adaptive
