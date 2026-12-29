import Quantum.Adaptive.Physical.PhysicalRate

/-! # The finite-budget comparison in Eq. (10) -/

noncomputable section
open Real Set Filter Topology Quantum.Height Quantum.Cutoff
open Quantum.Individual (Channel)
namespace Quantum.Physical

variable {E F I J : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {A : Channel I E F} {B : Channel J E F} {d : ℕ}

/-- The normalized sum gives the upper bound for each n. For the converse,
the two logarithms have the same leading coefficient. The iteration has
bounded remainder and the decision error has a linear remainder. -/
theorem sandwich (e : LinearMap.id ∉ crossSpan (space A) (space B))
    (h : HasHeight (space A) (space B) (d+1)) (hd : 1 < d+1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      exp (-C * (n+1 : ℝ)) * (1 - (General.curve A B)^[n] 0) ≤ 2 * optimum A B 1 n ∧
      2 * optimum A B 1 n ≤ 1 - (General.curve A B)^[n] 0 := by
  have step : General.step A B 1 = General.curve A B := by
    funext x
    simp [General.step, update]
  have fast : ((1:ℕ):ℝ) < cutoff (General.curve A B) :=
    by simpa using (finite_curve e h hd).one_lt_cutoff
  obtain ⟨L,_,lim,rate,_⟩ := sharp_rate e h hd Nat.one_pos fast
  rw [step] at lim
  obtain ⟨M,κ,D⟩ := drift h hd e
  obtain ⟨L',_,lim',bound⟩ := D.coefficient
  have same : L = L' := tendsto_nhds_unique lim lim'
  subst L'
  obtain ⟨pos,K,hK,cost⟩ := rate
  let a := ((d+1:ℕ):ℝ)
  have ha : 1 < a := by unfold a; exact_mod_cast hd
  have gap : 0 ≤ log M / (a - 1) :=
    div_nonneg (Real.log_nonneg D.base) (by linarith)
  refine ⟨K + log M / (a - 1), add_nonneg hK gap, fun n => ⟨?_, ?_⟩⟩
  · have hp : 0 < a ^ n := pow_pos (by linarith) _
    have b : |Adaptive.loss ((General.curve A B)^[n] 0) / a^n - L| ≤
        log M / ((a-1) * a^n) := bound n
    rw [← div_div, show Adaptive.loss ((General.curve A B)^[n] 0) / a^n - L =
      (Adaptive.loss ((General.curve A B)^[n] 0) - L * a^n) / a^n by field_simp,
      abs_div, abs_of_pos hp, div_le_div_iff_of_pos_right hp] at b
    have v : 0 < 1 - (General.curve A B)^[n] 0 :=
      sub_pos.mpr (D.iter_mem (by simp : (0:ℝ) ∈ Ico 0 1) n).2
    have upper_log : -log (optimum A B 1 n) - L * a^n ≤ K * (n+1 : ℝ) :=
      (abs_le.mp (cost n)).2
    have lower_log := (abs_le.mp b).1
    unfold Adaptive.loss at lower_log
    apply le_trans _ (show optimum A B 1 n ≤ 2 * optimum A B 1 n by linarith [pos n])
    rw [← Real.exp_log v, ← Real.exp_add, ← Real.le_log_iff_exp_le (pos n)]
    linarith only [upper_log, lower_log, mul_nonneg gap (Nat.cast_nonneg (α := ℝ) n)]
  · obtain ⟨p,hp,b⟩ := upper e Nat.one_pos n
    rw [step] at b
    have hi : optimum A B 1 n ≤ p := csInf_le ⟨0,bounded A B 1 n⟩ hp
    linarith only [hi, b]

end Quantum.Physical
