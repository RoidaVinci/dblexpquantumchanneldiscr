import Quantum.Foundations.Common

noncomputable section
open Filter Topology
namespace Quantum

/-- The normalized iterates have nested enclosures. No regularity of the update is needed. -/
theorem geometric_enclosure {x : ℕ → ℝ} {h M : ℝ} (hh : 1 < h) (hM : 0 ≤ M)
    (step : ∀ n, |x (n+1) - h * x n| ≤ M) :
    ∃ L : ℝ, Tendsto (fun n => x n / h^n) atTop (𝓝 L) ∧
      ∀ n, |x n - L * h^n| ≤ M / (h-1) := by
  have hp : 0 < h := by linarith
  let B := M / (h-1)
  have hb : 0 ≤ B := div_nonneg hM (by linarith)
  have hB : B * (h-1) = M := div_mul_cancel₀ _ (by linarith)
  let a (n : ℕ) := (x n - B) / h^n
  let b (n : ℕ) := (x n + B) / h^n
  have ha : Monotone a := by
    apply monotone_nat_of_le_succ
    intro n
    dsimp [a]
    rw [pow_succ, ← div_div, le_div_iff₀ hp, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [(abs_le.mp (step n)).1]
  have hd : Antitone b := by
    apply antitone_nat_of_succ_le
    intro n
    dsimp [b]
    rw [pow_succ, ← div_div, div_le_iff₀ hp, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [(abs_le.mp (step n)).2]
  have ab (n m : ℕ) : a n ≤ b m := by
    refine (ha (le_max_left n m)).trans (le_trans ?_ (hd (le_max_right n m)))
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  let L := ⨆ n, a n
  have bd : BddAbove (Set.range a) := ⟨b 0, by rintro _ ⟨n,rfl⟩; exact ab n 0⟩
  have est (n : ℕ) : |x n - L * h^n| ≤ B := by
    have l : a n ≤ L := le_ciSup bd n
    have u : L ≤ b n := ciSup_le (fun m => ab m n)
    have d : 0 < h^n := by positivity
    exact abs_le.mpr ⟨by linarith [(le_div_iff₀ d).mp u], by linarith [(div_le_iff₀ d).mp l]⟩
  refine ⟨L, ?_, est⟩
  have ta : Tendsto a atTop (𝓝 L) := tendsto_atTop_ciSup ha bd
  have tb : Tendsto (fun n : ℕ => B / h^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hh)
  have te := ta.add tb
  rw [add_zero] at te
  apply te.congr
  intro n
  change (x n - B)/h^n + B/h^n = _
  rw [← add_div, sub_add_cancel]

theorem geometric_positive {x : ℕ → ℝ} {h M : ℝ} (hh : 1 < h) (hM : 0 ≤ M)
    (step : ∀ n, |x (n+1) - h * x n| ≤ M) (escape : Tendsto x atTop atTop) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun n => x n / h^n) atTop (𝓝 L) ∧
      ∀ n, |x n - L * h^n| ≤ M / (h-1) := by
  obtain ⟨L,t,e⟩ := geometric_enclosure hh hM step
  refine ⟨L, ?_, t, e⟩
  obtain ⟨n,hn⟩ := (escape.eventually (eventually_gt_atTop (M / (h-1)))).exists
  have hp : 0 < h := by linarith
  by_contra! hL
  linarith [mul_nonpos_of_nonpos_of_nonneg hL (pow_nonneg hp.le n), (abs_le.mp (e n)).2]

/-- An exponential loss in the testing converse costs only a linear log remainder. -/
theorem rate_from_bounds {p x : ℕ → ℝ} {h M C : ℝ} (hh : 1 < h) (hM : 0 ≤ M)
    (step : ∀ n, |x (n+1) - h * x n| ≤ M) (escape : Tendsto x atTop atTop)
    (hC : 0 ≤ C) (lo : ∀ n, Real.exp (-x n - C * (n+1 : ℝ)) ≤ p n)
    (hi : ∀ n, p n ≤ Real.exp (-x n)) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun n => x n / h^n) atTop (𝓝 L) ∧ Rate p h L := by
  obtain ⟨L,hL,t,e⟩ := geometric_positive hh hM step escape
  have pp (n) := (Real.exp_pos _).trans_le (lo n)
  have b : 0 ≤ M / (h-1) := div_nonneg hM (by linarith)
  refine ⟨L,hL,t,pp,C + M / (h-1),by positivity, fun n => ?_⟩
  have l := (Real.le_log_iff_exp_le (pp n)).mpr (lo n)
  have u := (Real.log_le_iff_le_exp (pp n)).mpr (hi n)
  have d := abs_le.mp (e n)
  have bn := mul_nonneg b (Nat.cast_nonneg (α := ℝ) n)
  have cn := mul_nonneg hC (Nat.cast_nonneg (α := ℝ) n)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Quantum
