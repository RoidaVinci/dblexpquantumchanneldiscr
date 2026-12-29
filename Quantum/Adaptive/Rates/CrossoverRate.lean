import Quantum.Foundations.Rate
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
open Real Filter Topology
namespace Quantum.Rate

variable {p : ℕ → ℝ} {h L : ℝ}

/-- The linear remainder vanishes on the scale of the leading term. -/
theorem normalized (g : Rate p h L) (hh : 1 < h) :
    Tendsto (fun n : ℕ => -log (p n) / h^n) atTop (𝓝 L) := by
  obtain ⟨_,C,_,u⟩ := g
  have hp : 0 < h := by linarith
  have t : Tendsto (fun n : ℕ => C * ((n+1:ℝ) / h^n)) atTop (𝓝 0) := by
    have a := tendsto_pow_const_div_const_pow_of_one_lt 1 hh
    have b := tendsto_pow_const_div_const_pow_of_one_lt 0 hh
    simpa [add_div] using (a.add b).const_mul C
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [t.eventually (gt_mem_nhds he)] with n hn
  have d : 0 < h^n := by positivity
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ hn
  rw [show -log (p n) / h^n - L = (-log (p n) - L*h^n) / h^n by field_simp,
    abs_div, abs_of_pos d, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (u n) d.le

theorem escape (g : Rate p h L) (hh : 1 < h) (hL : 0 < L) :
    Tendsto (fun n : ℕ => -log (p n)) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt hh).num hL (g.normalized hh)

theorem log_rate (g : Rate p h L) (hh : 1 < h) (hL : 0 < L) :
    Tendsto (fun n : ℕ => log (-log (p n)) / n) atTop (𝓝 (log h)) := by
  have hp : 0 < h := by linarith
  have a := ((g.normalized hh).log hL.ne').div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  have t := a.add (tendsto_const_nhds (x:=log h))
  rw [zero_add] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0,
    (g.escape hh hL).eventually (eventually_gt_atTop 0)] with n hn q
  rw [Real.log_div q.ne' (by positivity), Real.log_pow]
  field_simp
  ring

theorem infinite_exponent (g : Rate p h L) (hh : 1 < h) (hL : 0 < L) :
    Tendsto (fun n : ℕ => -log (p n) / n) atTop atTop := by
  have hp : 0 < h := by linarith
  have t : Tendsto (fun n : ℕ => (n:ℝ) / h^n) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 hh
  apply tendsto_atTop.2
  intro b
  have a : Tendsto (fun n : ℕ => b * ((n:ℝ) / h^n)) atTop (𝓝 0) := by
    simpa using t.const_mul b
  have z := (a.sub (g.normalized hh)).eventually (gt_mem_nhds (show 0 - L < 0 by linarith))
  filter_upwards [eventually_gt_atTop 0, z] with n hn w
  have u : b * ((n:ℝ) / h^n) < -log (p n) / h^n := sub_neg.mp w
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right (by positivity)] at u
  exact (le_div_iff₀ (by positivity)).mpr u.le

end Quantum.Rate
