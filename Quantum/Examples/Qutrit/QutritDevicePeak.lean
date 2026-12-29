import Quantum.Examples.Qutrit.Qutrit

noncomputable section
open Set
namespace Quantum.QutritDevice

/-- Coordinatewise dual bounds for an alternative proof of the curve in Appendix B.2. -/
theorem dual_certificate {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    let d := (1-s)^2/2
    let u := (3-s)/2
    let v := (1-s)/2
    d ≤ (u-v)/2 - s*((u+v)/2) ∧ d ≤ v-s*v ∧ d ≤ u-s*u ∧
    (u-v)/2 + s*((u+v)/2) ≤ 2-d ∧ v+s*v ≤ 2-d ∧ u+s*u ≤ 2-d := by
  obtain ⟨l,r⟩ := hs
  dsimp only
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

def peak (t : ℝ) := (1-t)*(1+t)^2*(1+t^2)^2
def cubic (t : ℝ) := 1+t+t^2-7*t^3

lemma root_location : ∃ a ∈ Ioo (0.671:ℝ) 0.673, cubic a = 0 := by
  have h : Continuous cubic := by unfold cubic; fun_prop
  exact intermediate_value_Ioo' (by norm_num : (0.671:ℝ) ≤ 0.673) h.continuousOn
    (show 0 ∈ Ioo (cubic 0.673) (cubic 0.671) by norm_num [cubic])

variable {a : ℝ}

lemma unique_positive (ha : a ∈ Ioo (0.671:ℝ) 0.673) (h : cubic a = 0)
    {t : ℝ} (ht : 0 < t) (f : cubic t = 0) : t = a := by
  have p : 0 < 7*a^2-a-1 := by nlinarith [ha.1,ha.2]
  have q : 0 < 7*a-1 := by linarith [ha.1]
  have z : (a-t)*(7*t^2+(7*a-1)*t+(7*a^2-a-1)) = 0 := by
    rw [show (a-t)*(7*t^2+(7*a-1)*t+(7*a^2-a-1)) = cubic t - cubic a by unfold cubic; ring,
      f,h,sub_zero]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (by positivity))).symm

/-- The linear term at the root vanishes. Every remaining coefficient of the
quotient by `(a-t)^2` is positive throughout the isolating interval. -/
lemma strict_peak (ha : a ∈ Ioo (0.671:ℝ) 0.673) (h : cubic a = 0)
    {t : ℝ} (ht : 0 ≤ t) (ne : t ≠ a) : peak t < peak a := by
  have p : 0 < a := by linarith [ha.1]
  have q : 0 < 2*a-1 := by linarith [ha.1]
  have r : 0 < 3*a^2-1 := by nlinarith [ha.1]
  have s : 0 < 4*a^2+5*a^3-2 := by
    linarith [pow_le_pow_left₀ (by norm_num) ha.1.le 2,pow_le_pow_left₀ (by norm_num) ha.1.le 3]
  have u : 0 < (a-t)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ne.symm)
  apply sub_pos.mp
  rw [show peak a - peak t = (a-t)*(1+a)*(1+a^2)*cubic a +
    (a-t)^2*(t^5+(2*a+1)*t^4+(3*a^2+2*a+1)*t^3+(4*a^3+3*a^2+2*a+1)*t^2+
      (5*a^4+4*a^3+3*a^2+(2*a-1))*t + (6*a^5+(4*a^2+5*a^3-2)*a+(3*a^2-1))) by
        unfold peak cubic; ring,h,mul_zero,zero_add]
  positivity

theorem peak_certificate : ∃ a ∈ Ioo (0.671:ℝ) 0.673, cubic a = 0 ∧
    (∀ t > 0, cubic t = 0 → t = a) ∧ (∀ t ≥ 0, t ≠ a → peak t < peak a) ∧
    peak a ≤ 0.329*1.673^2*(1+0.673^2)^2 ∧ 0.329*1.673^2*(1+0.673^2)^2 < (2:ℝ) := by
  obtain ⟨a,ha,h⟩ := root_location
  refine ⟨a,ha,h,fun _ => unique_positive ha h,fun _ => strict_peak ha h,?_,by norm_num⟩
  have p : 0 < a := by linarith [ha.1]
  have q : 0 < 1-a := by linarith [ha.2]
  have r : 1-a ≤ 0.329 := by linarith [ha.1]
  have s : 1+a ≤ 1.673 := by linarith [ha.2]
  have t := ha.2.le
  unfold peak
  gcongr

theorem five_certificate : (1-(3/4:ℝ)^5)^2 > 2*(1-3/4) := by norm_num

theorem four_certificate {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : t < Qutrit.gain (t^4) := by
  obtain ⟨a,_,_,_,h,r,s⟩ := peak_certificate
  have k : peak t < 2 := by
    by_cases e : t = a
    · exact e.symm ▸ r.trans_lt s
    · exact (h t ht.1 e).trans (r.trans_lt s)
  unfold Qutrit.gain
  unfold peak at k
  linarith only [mul_lt_mul_of_pos_left k (sub_pos.mpr ht.2)]

end Quantum.QutritDevice
