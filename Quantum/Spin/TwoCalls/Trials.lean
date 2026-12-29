import Quantum.Experiments.Trials.TrialsProbability

/-! # Independent trials and the decision threshold -/

noncomputable section
open Set Quantum.Trials
namespace Quantum.Spin

lemma upper {n k a b c d D : ℕ} (hk : k ≤ n) (h : 0 < a+b) (hd : 0 < d)
    (hD : a+b = D) (num : numerator n k a b * d < c * D^n) :
    pass n k ((a:ℝ)/(a+b:ℕ)) < (c:ℝ)/d := by
  have y : 0 < ((a+b:ℕ):ℝ) := by exact_mod_cast h
  rw [pass_ratio hk a b h,div_lt_div_iff₀ (by positivity) (by positivity)]
  subst D
  exact_mod_cast num

lemma lower {n k a b c d D : ℕ} (hk : k ≤ n) (h : 0 < a+b) (hd : 0 < d)
    (hD : a+b = D) (num : c * D^n < numerator n k a b * d) :
    (c:ℝ)/d < pass n k ((a:ℝ)/(a+b:ℕ)) := by
  have y : 0 < ((a+b:ℕ):ℝ) := by exact_mod_cast h
  rw [pass_ratio hk a b h,div_lt_div_iff₀ (by positivity) (by positivity)]
  subst D
  exact_mod_cast num


set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

theorem falsePass : numerator 14000 880 359 4641 * 62500 < 5000^14000 := by
  decide +kernel

theorem truePass : 2494 * 12500^14000 < numerator 14000 880 716 11784 * 2500 := by
  decide +kernel

/-- Appendix B.6. The comparison and protected designs use the same acceptance rule. -/
theorem trials {p q : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (bad : 0.0718 ≤ p) (good : q ≤ 0.05728) :
    pass 14000 880 p < 0.000016 ∧ 0.9976 < pass 14000 880 q := by
  have a := upper (n:=14000) (k:=880) (a:=359) (b:=4641) (c:=1) (d:=62500)
    (D:=5000) (by decide) (by decide) (by decide) (by decide) (by simpa only [one_mul] using falsePass)
  have b := lower (n:=14000) (k:=880) (a:=716) (b:=11784) (c:=2494) (d:=2500)
    (D:=12500) (by decide) (by decide) (by decide) (by decide) truePass
  constructor
  · refine lt_of_le_of_lt (pass_anti _ _ (by norm_num) hp.2 bad) ?_
    convert a using 1 <;> norm_num
    rfl
  · refine lt_of_lt_of_le ?_ (pass_anti _ _ hq.1 (by norm_num) good)
    convert b using 1 <;> norm_num
    rfl

end Quantum.Spin
