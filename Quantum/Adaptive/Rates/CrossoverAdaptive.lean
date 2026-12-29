import Quantum.Adaptive.Rates.CrossoverSlope

noncomputable section
open Real Set Filter Topology
namespace Quantum.Adaptive

variable {g : ℝ → ℝ} {h m : ℕ} {B κ k A K ν δ : ℝ} {p : ℕ → ℝ}

/-- General scalar conclusion for a backward overlap update, given the normalized-sum
strategy and the propagated line bound for each terminal seed. -/
theorem sharp_rate (D : Drift g h B κ) (R : Regularity g κ A K ν δ) (hk : 0 < k)
    (lo : ∀ n : ℕ, ∀ s ∈ Ioo (0:ℝ) 1, price g k m s n * (1-g^[n] s) ≤ p n)
    (hi : ∀ n : ℕ, p n ≤ (1-g^[n] 0)/2) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun n : ℕ => loss (g^[n] 0) / (h:ℝ)^n) atTop (𝓝 L) ∧
      Rate p h L := by
  obtain ⟨C,hC,decay⟩ := R.choose
  obtain ⟨J,hJ,e⟩ := slope_cost D hk R.radius hC.le m
  have a := R.constant
  have c : 0 ≤ A + |loss δ| := by positivity
  have hh : 1 < (h:ℝ) := by exact_mod_cast D.height
  refine rate_from_bounds (x:=fun n : ℕ => loss (g^[n] 0)) hh (Real.log_nonneg D.base)
    (fun n => by rw [Function.iterate_succ_apply']; exact D.log_step (D.iter_mem (by simp) n))
    D.escape (C:=J+(A+|loss δ|)) (by positivity) ?_ ?_
  · intro n
    have s := seed_mem R.radius hC.le n
    have u : seed δ C n ∈ Ioo (0:ℝ) 1 := ⟨s.1,s.2.trans_lt R.radius.2⟩
    have y := (abs_le.mp (R.stability D hC.le decay.le n)).2
    have v := sub_pos.mpr (D.iter_mem ⟨u.1.le,u.2⟩ n).2
    apply le_trans _ (lo n _ u)
    apply le_trans _ (mul_le_mul_of_nonneg_right (e n) v.le)
    rw [← Real.exp_log v,← Real.exp_add,Real.exp_le_exp]
    unfold loss at *
    linarith [mul_nonneg c (Nat.cast_nonneg (α:=ℝ) n)]
  · intro n
    have v := sub_pos.mpr (D.iter_mem (by simp : (0:ℝ) ∈ Ico 0 1) n).2
    rw [loss,neg_neg,Real.exp_log v]
    linarith [hi n]

/-- The same scalar overlap update fixes the same coefficient for every admissible
set of measurement weights, even when their slope constants differ. -/
theorem common_coefficient (D : Drift g h B κ) (R : Regularity g κ A K ν δ) :
    ∃ L : ℝ, 0 < L ∧ (∀ n : ℕ, |loss (g^[n] 0) / (h:ℝ)^n - L| ≤
      log B / (((h:ℝ)-1) * (h:ℝ)^n)) ∧
      ∀ (p : ℕ → ℝ) (k : ℝ) (m : ℕ), 0 < k →
      (∀ n : ℕ, ∀ s ∈ Ioo (0:ℝ) 1, price g k m s n * (1-g^[n] s) ≤ p n) →
      (∀ n : ℕ, p n ≤ (1-g^[n] 0)/2) → Rate p h L := by
  obtain ⟨L,hL,t,u⟩ := D.coefficient
  refine ⟨L,hL,u,?_⟩
  intro p k m hk lo hi
  obtain ⟨L',_,t',r⟩ := sharp_rate D R hk lo hi
  rwa [tendsto_nhds_unique t' t] at r

end Quantum.Adaptive
